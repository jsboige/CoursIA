//! Vérification et rejeu d'une trace.
//!
//! Deux contrôles distincts, qui ne répondent pas à la même question :
//!
//! - [`verify_trace`] reprend le contrat de `verify_trace` en Python
//!   (`Sudoku/scripts/inference_trace.py`) : chaque effet est confronté à la
//!   solution unique. Un effet compatible est accepté, même sur une case
//!   préremplie ou avec une valeur hors 1-9 dans une élimination.
//! - [`replay_trace`] est strict : il rejoue les effets depuis la grille de
//!   départ et refuse tout ce qui n'est pas possible dans l'état courant.
//!
//! La première garantit qu'aucun effet ne contredit la solution, la seconde que
//! la trace est bien un déroulement. Aucune des deux ne prouve que la règle
//! nommée est celle qui a joué.

use std::fmt;

use dlx::choose::{mrv_chooser, no_tiebreak, prefer_any};
use dlx::x::make_problem;
use dlx::{OptOrder, Solver, Uint};

use crate::{peers, Effect, State, Step};

/// Une trace : la grille de départ, les pas et l'état final revendiqué.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    pub puzzle: String,
    pub steps: Vec<Step>,
    /// La grille est pleine.
    pub solved: bool,
    /// Plus aucune règle ne s'applique et la grille n'est pas pleine.
    pub stalled: bool,
}

impl Trace {
    /// Résout par inférence pure et enregistre l'état final.
    pub fn solve(puzzle: &str) -> Result<Self, &'static str> {
        let mut state = State::parse(puzzle)?;
        let steps = state.solve();
        let solved = state.grid.iter().flatten().all(|&v| v != 0);
        let stalled = !solved && state.next_step().is_none();
        Ok(Self {
            puzzle: puzzle.to_string(),
            steps,
            solved,
            stalled,
        })
    }
}

/// Nombre de solutions d'une grille, compté jusqu'à deux.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Oracle {
    Unique([[u8; 9]; 9]),
    NoSolution,
    MultipleSolutions,
}

/// Compte les solutions par couverture exacte (`dlx`), en s'arrêtant à la
/// deuxième. C'est le seul endroit du crate qui cherche.
pub fn solve_oracle(puzzle: &str) -> Result<Oracle, &'static str> {
    let state = State::parse(puzzle)?;
    let mut options: Vec<Vec<Uint>> = Vec::new();
    let mut choices: Vec<(usize, usize, u8)> = Vec::new();
    for r in 0..9 {
        for c in 0..9 {
            for v in 1..=9u8 {
                let given = state.grid[r][c];
                if given != 0 && given != v {
                    continue;
                }
                let digit = usize::from(v) - 1;
                let block = 3 * (r / 3) + c / 3;
                // Quatre contraintes : case, ligne, colonne, bloc.
                options.push(
                    [
                        9 * r + c,
                        81 + 9 * r + digit,
                        162 + 9 * c + digit,
                        243 + 9 * block + digit,
                    ]
                    .iter()
                    .map(|&item| item as Uint)
                    .collect(),
                );
                choices.push((r, c, v));
            }
        }
    }

    let mut problem = make_problem(324, 0, &options, OptOrder::Seq);
    let mut solver = Solver::new(&mut problem);
    let mut chooser = mrv_chooser(prefer_any(), no_tiebreak());
    if !solver.next_solution(&mut chooser) {
        return Ok(Oracle::NoSolution);
    }
    let mut grid = [[0u8; 9]; 9];
    for &option in solver.fmt_solution() {
        let (r, c, v) = choices[option as usize];
        grid[r][c] = v;
    }
    if solver.next_solution(&mut chooser) {
        return Ok(Oracle::MultipleSolutions);
    }
    Ok(Oracle::Unique(grid))
}

/// Verdict d'un pas.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepVerdict {
    pub index: usize,
    pub rule: &'static str,
    pub ok: bool,
    pub reason: String,
}

/// Verdict d'une trace entière.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceVerdict {
    pub puzzle: String,
    pub accepted: bool,
    pub n_steps: usize,
    pub step_verdicts: Vec<StepVerdict>,
    pub oracle: Oracle,
    pub reason: String,
}

impl TraceVerdict {
    /// Nombre de pas refusés.
    pub fn n_bad(&self) -> usize {
        self.step_verdicts.iter().filter(|v| !v.ok).count()
    }
}

fn solution_at(solution: &[[u8; 9]; 9], r: usize, c: usize) -> Option<u8> {
    solution.get(r).and_then(|row| row.get(c)).copied()
}

fn judge_step(step: &Step, solution: &[[u8; 9]; 9]) -> Result<(), String> {
    for &(r, c, v) in &step.placements {
        if solution_at(solution, r, c) != Some(v) {
            return Err(format!("placement ({r},{c})={v} contredit la solution"));
        }
    }
    for &(r, c, v) in &step.eliminations {
        match solution_at(solution, r, c) {
            None => return Err(format!("elimination hors bornes : ({r},{c})={v}")),
            Some(expected) if expected == v => {
                return Err(format!(
                    "elimination du candidat {v} en ({r},{c}) alors que la solution l'y place"
                ));
            }
            Some(_) => {}
        }
    }
    Ok(())
}

/// Confronte chaque effet de la trace à la solution unique.
///
/// Une grille sans solution ou à plusieurs solutions est refusée : la
/// comparaison n'aurait pas de référence.
pub fn verify_trace(trace: &Trace) -> Result<TraceVerdict, &'static str> {
    let oracle = solve_oracle(&trace.puzzle)?;
    let mut verdict = TraceVerdict {
        puzzle: trace.puzzle.clone(),
        accepted: false,
        n_steps: trace.steps.len(),
        step_verdicts: Vec::new(),
        oracle,
        reason: String::new(),
    };
    let solution = match oracle {
        Oracle::Unique(solution) => solution,
        Oracle::NoSolution => {
            verdict.reason = "aucune solution (puzzle insatisfiable)".to_string();
            return Ok(verdict);
        }
        Oracle::MultipleSolutions => {
            verdict.reason =
                "solution non unique : la verification par solution unique ne s'applique pas"
                    .to_string();
            return Ok(verdict);
        }
    };
    for step in &trace.steps {
        let outcome = judge_step(step, &solution);
        verdict.step_verdicts.push(StepVerdict {
            index: step.index,
            rule: step.rule,
            ok: outcome.is_ok(),
            reason: outcome.err().unwrap_or_default(),
        });
    }
    verdict.accepted = verdict.n_bad() == 0;
    if !verdict.accepted {
        verdict.reason = "etapes invalides detectees".to_string();
    }
    Ok(verdict)
}

/// Premier refus d'un rejeu strict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayError {
    /// Rang du pas fautif ; `None` quand le refus porte sur la trace entière.
    pub step: Option<usize>,
    pub reason: String,
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.step {
            Some(step) => write!(f, "etape {step} : {}", self.reason),
            None => f.write_str(&self.reason),
        }
    }
}

impl std::error::Error for ReplayError {}

fn in_domain((r, c, v): Effect) -> bool {
    r < 9 && c < 9 && (1..=9).contains(&v)
}

fn grid_string(grid: &[[u8; 9]; 9]) -> String {
    grid.iter()
        .flatten()
        .map(|v| char::from(b'0' + *v))
        .collect()
}

/// Une grille pleine où aucune valeur ne se répète chez les pairs.
fn is_complete_and_valid(grid: &[[u8; 9]; 9]) -> bool {
    (0..81).all(|i| {
        let (r, c) = (i / 9, i % 9);
        (1..=9).contains(&grid[r][c])
            && (0..81).all(|j| {
                let (pr, pc) = (j / 9, j % 9);
                !peers(r, c, pr, pc) || grid[pr][pc] != grid[r][c]
            })
    })
}

/// Applique les effets déclarés d'un pas, en refusant tout effet impossible.
fn apply_step(state: &mut State, step: &Step) -> Result<(), String> {
    // Éliminations déjà faites par la propagation d'un placement du même pas.
    let mut implied: Vec<Effect> = Vec::new();
    for &(r, c, v) in &step.placements {
        if !in_domain((r, c, v)) {
            return Err(format!("placement hors bornes : ({r},{c})={v}"));
        }
        if state.grid[r][c] != 0 {
            return Err(format!("placement sur une case deja remplie : ({r},{c})"));
        }
        if state.candidates[r][c] & (1 << v) == 0 {
            return Err(format!(
                "placement de {v} en ({r},{c}) alors que {v} n'y est pas candidat"
            ));
        }
        implied.extend(state.place(r, c, v, step.rule, String::new()).eliminations);
    }
    for &(r, c, v) in &step.eliminations {
        if !in_domain((r, c, v)) {
            return Err(format!("elimination hors bornes : ({r},{c})={v}"));
        }
        if implied.contains(&(r, c, v)) {
            continue;
        }
        if state.grid[r][c] != 0 {
            return Err(format!("elimination en ({r},{c}) sur une case remplie"));
        }
        if state.candidates[r][c] & (1 << v) == 0 {
            return Err(format!(
                "elimination de {v} en ({r},{c}) alors que {v} n'y est pas candidat"
            ));
        }
        state.candidates[r][c] &= !(1 << v);
    }
    let obtained = grid_string(&state.grid);
    if step.grid_after != obtained {
        return Err(format!(
            "grid_after declare ({}) differe de l'etat obtenu ({obtained})",
            step.grid_after
        ));
    }
    Ok(())
}

/// Rejoue la trace pas à pas depuis la grille de départ.
///
/// Contrôle les rangs, le domaine 1-9, la case vide avant un placement, le
/// candidat présent avant une élimination, `grid_after` et les deux statuts
/// terminaux. Rend l'état final quand tout est possible.
pub fn replay_trace(trace: &Trace) -> Result<State, ReplayError> {
    let whole = |reason: &str| ReplayError {
        step: None,
        reason: reason.to_string(),
    };
    let mut state = State::parse(&trace.puzzle).map_err(whole)?;
    for (rank, step) in trace.steps.iter().enumerate() {
        let at = |reason: String| ReplayError {
            step: Some(rank),
            reason,
        };
        if step.index != rank {
            return Err(at(format!("rang declare {} au lieu de {rank}", step.index)));
        }
        apply_step(&mut state, step).map_err(at)?;
    }
    if trace.solved && !is_complete_and_valid(&state.grid) {
        return Err(whole(
            "revendication solved : la grille finale n'est pas pleine et valide",
        ));
    }
    if trace.stalled {
        if state.grid.iter().flatten().all(|&v| v != 0) {
            return Err(whole(
                "revendication stalled : la grille finale est complete",
            ));
        }
        if let Some(step) = state.clone().next_step() {
            return Err(whole(&format!(
                "revendication stalled : la regle '{}' tire encore sur l'etat final",
                step.rule
            )));
        }
    }
    Ok(state)
}
