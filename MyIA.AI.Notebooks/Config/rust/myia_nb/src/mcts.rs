//! Monte Carlo Tree Search partage : trait de jeu a somme nulle, noeud UCB1,
//! boucle a quatre phases (selection, expansion, simulation, retropropagation)
//! et politique de rollout.
//!
//! Sous evcxr, la seule unite de code partageable entre carnets est une crate :
//! chaque cellule compile seule, un carnet n'est pas un module importable. Ce
//! module porte donc l'algorithme une seule fois, pour que les carnets Rust qui
//! l'utilisent ne recopient pas la meme boucle.
//!
//! Le module reste generique : aucun jeu de cours n'y est ecrit en dur. Chaque
//! carnet fournit son jeu (Tic-Tac-Toe, Nim, Connect Four...) en implementant
//! [`JeuSommeNulle`], et le carnet qui expose la lecture du resultat le fait dans
//! ses propres cellules.
//!
//! # Vocabulaire
//!
//! Les noms de l'API sont ceux du jumeau Python du carnet Search-07 (la classe
//! `JeuSommeNulle`, le noeud `MctsNode`, la classe `MCTS`) : la crate fait ainsi
//! miroir de l'implementation de reference, comme `skforest` fait miroir de
//! scikit-learn et `pyrandom` du module `random` de CPython. Les carnets Rust
//! qui consomment la crate n'ont donc rien a renommer.
//!
//! # Exemple
//!
//! ```ignore
//! use myia_nb::mcts::{JeuSommeNulle, Mcts};
//!
//! let mut mcts = Mcts::nouveau(&jeu, 1.41);
//! let (action, valeur) = mcts.recherche(&mut alea, &jeu.etat_initial(), 1000);
//! ```
//!
//! # Convention de signe : negamax a reference fixe
//!
//! Le gain de chaque simulation est rapporte au joueur de la RACINE de la
//! recherche, quel qu'il soit (MAX ou MIN). Chaque noeud stocke la valeur du
//! point de vue du joueur qui joue A CE NOEUD : meme signe si ce joueur est
//! celui de la racine, signe oppose sinon. Les compteurs sont donc toujours
//! lisibles depuis la racine, et la valeur rendue par [`Mcts::recherche`] se lit
//! du meme point de vue que celle du jumeau Python du carnet.
//!
//! La selection UCB1 est, elle, un negamax : le parent (l'adversaire du joueur
//! qui joue a ce noeud) maximise l'oppose de l'exploitation. Oublier ce signe
//! ferait que MAX selectionne les coups les meilleurs pour MIN.

use crate::pyrandom::PyRandom;

/// Les deux camps d'un jeu a somme nulle : MAX maximise l'utilite, MIN la minimise.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Joueur {
    /// Le camp qui maximise l'utilite.
    Max,
    /// Le camp qui minimise l'utilite.
    Min,
}

impl std::fmt::Display for Joueur {
    /// Meme ecriture que dans le carnet Python : `MAX` ou `MIN`.
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.pad(match self {
            Joueur::Max => "MAX",
            Joueur::Min => "MIN",
        })
    }
}

/// Interface d'un jeu a somme nulle a information parfaite.
///
/// `Etat` et `Action` sont des types associes : chaque jeu choisit les siens,
/// et l'algorithme est ecrit une seule fois pour tous.
pub trait JeuSommeNulle {
    /// Type de l'etat d'une position.
    type Etat: Clone + Eq + std::hash::Hash + std::fmt::Debug;
    /// Type d'un coup legal.
    type Action: Copy + PartialEq + std::fmt::Debug;

    /// L'etat de depart de la partie.
    fn etat_initial(&self) -> Self::Etat;

    /// Le camp qui joue a cette position.
    fn joueur(&self, etat: &Self::Etat) -> Joueur;

    /// Les coups legaux a cette position.
    fn actions(&self, etat: &Self::Etat) -> Vec<Self::Action>;

    /// L'etat obtenu en jouant un coup.
    fn resultat(&self, etat: &Self::Etat, action: Self::Action) -> Self::Etat;

    /// La partie est-elle finie (victoire, defaite ou grille pleine) ?
    fn est_terminal(&self, etat: &Self::Etat) -> bool;

    /// L'utilite de la position pour un camp : `1.0` s'il gagne, `-1.0` s'il
    /// perd, `0.0` sur une nulle.
    fn utilite(&self, etat: &Self::Etat, joueur: Joueur) -> f64;

    /// Rendu texte d'une position, pour l'affichage pedagogique.
    ///
    /// Le defaut montre l'etat par son `Debug` : un jeu qui veut une grille
    /// lisible redefinit la methode dans son `impl JeuSommeNulle`.
    fn afficher(&self, etat: &Self::Etat) -> String {
        format!("{:?}", etat)
    }
}

/// Noeud de l'arbre MCTS.
///
/// L'arbre entier vit dans un `Vec` (une arene) : un parent est un indice, un
/// enfant aussi. Un enfant qui possederait son parent et un parent qui
/// possederait ses enfants feraient deux proprietaires pour une meme valeur ;
/// l'indice regle la question sans copie ni comptage. Les methodes du noeud
/// recoivent l'arene en parametre pour lire leur parent et leurs enfants.
///
/// `E` est le type d'un etat du jeu, `A` celui d'une action.
#[derive(Clone, Debug)]
pub struct NoeudMcts<E, A> {
    /// L'etat du jeu a ce noeud.
    pub etat: E,
    /// L'indice du parent dans l'arene (`None` a la racine).
    pub parent: Option<usize>,
    /// L'action qui a mene a cet etat (`None` a la racine).
    pub action: Option<A>,
    /// Les enfants, dans l'ordre d'expansion : (action, indice du noeud).
    pub enfants: Vec<(A, usize)>,
    /// Le nombre de visites de ce noeud.
    pub visites: u32,
    /// La valeur cumulee, du point de vue du joueur qui joue A CE NOEUD.
    pub victoires: f64,
    /// Les actions pas encore expanduees, etablies a la premiere expansion.
    actions_non_explorees: Option<Vec<A>>,
}

impl<E, A> NoeudMcts<E, A> {
    /// Un noeud racine (`parent` et `action` a `None`) ou un noeud d'enfant.
    pub fn nouveau(etat: E, parent: Option<usize>, action: Option<A>) -> Self {
        NoeudMcts {
            etat,
            parent,
            action,
            enfants: Vec::new(),
            visites: 0,
            victoires: 0.0,
            actions_non_explorees: None,
        }
    }

    /// Le score UCB1 en negamax.
    ///
    /// `victoires` est stockee du point de vue du joueur QUI JOUE A CE NOEUD. Le
    /// parent, qui choisit parmi ses enfants, est l'ADVERSAIRE de ce joueur :
    /// il maximise donc l'oppose de l'exploitation. Un noeud jamais visite vaut
    /// `INFINITY` : il est choisi en premier, une fois.
    pub fn ucb1(&self, arene: &[Self], c: f64) -> f64 {
        self.ucb1_avec(arene, c, Convention::NegamaxRacine)
    }

    /// Le score UCB1 dans la convention demandee.
    ///
    /// La convention change le signe de l'exploitation, parce qu'elle change ce
    /// que le noeud compte : en negamax, le noeud compte la valeur de son
    /// propre camp et le parent (son adversaire) prend l oppose ; en victoires
    /// par joueur, le noeud compte deja les victoires du camp qui vient de
    /// jouer vers ce noeud -- le meme camp que celui du parent -- et la
    /// proportion se lit telle quelle : le parent maximise ainsi les
    /// victoires qu'il a lui-meme obtenues.
    pub fn ucb1_avec(&self, arene: &[Self], c: f64, convention: Convention) -> f64 {
        if self.visites == 0 {
            return f64::INFINITY;
        }
        let visites_parent = self.parent.map_or(self.visites, |p| arene[p].visites);
        let exploitation = self.victoires / self.visites as f64;
        let exploration = c * ((visites_parent as f64).ln() / self.visites as f64).sqrt();
        match convention {
            // negamax : le parent (adversaire) veut minimiser notre gain
            Convention::NegamaxRacine => -exploitation + exploration,
            Convention::VictoiresParJoueur => exploitation + exploration,
        }
    }

    /// L'enfant de meilleur score UCB1.
    ///
    /// A score egal, le premier venu dans l'ordre d'insertion est retenu, comme
    /// le `max` d'une liste Python.
    pub fn meilleur_enfant_ucb1(&self, arene: &[Self], c: f64) -> usize {
        self.meilleur_enfant_ucb1_avec(arene, c, Convention::NegamaxRacine)
    }

    /// L'enfant de meilleur score UCB1 dans la convention demandee.
    pub fn meilleur_enfant_ucb1_avec(&self, arene: &[Self], c: f64, convention: Convention) -> usize {
        let mut meilleur = self.enfants[0].1;
        for &(_, enfant) in &self.enfants[1..] {
            if arene[enfant].ucb1_avec(arene, c, convention) > arene[meilleur].ucb1_avec(arene, c, convention) {
                meilleur = enfant;
            }
        }
        meilleur
    }

    /// L'enfant le plus visite (le coup final).
    pub fn meilleur_enfant_visites(&self, arene: &[Self]) -> usize {
        let mut meilleur = self.enfants[0].1;
        for &(_, enfant) in &self.enfants[1..] {
            if arene[enfant].visites > arene[meilleur].visites {
                meilleur = enfant;
            }
        }
        meilleur
    }

    /// Etablit la liste des actions a expanduer si elle ne l'est pas encore.
    pub fn init_actions_non_explorees<J>(&mut self, jeu: &J)
    where
        J: JeuSommeNulle<Etat = E, Action = A> + ?Sized,
    {
        if self.actions_non_explorees.is_none() {
            self.actions_non_explorees = Some(jeu.actions(&self.etat));
        }
    }

    /// Retire et rend la prochaine action a expanduer (`None` s'il n'en reste).
    pub fn prochaine_action(&mut self) -> Option<A> {
        self.actions_non_explorees
            .as_mut()
            .and_then(|actions| actions.pop())
    }

    /// Les actions qui n'ont pas encore ete expanduees.
    ///
    /// La liste est vide tant qu'elle n'a pas ete etablie : elle l'est a la
    /// premiere expansion, par `init_actions_non_explorees`.
    pub fn actions_restantes(&self) -> &[A] {
        self.actions_non_explorees.as_deref().unwrap_or(&[])
    }

    /// Retire l'action indiquee de la liste des actions non explorees.
    ///
    /// Rend l'action retiree, `None` si elle n'y etait pas. Comme la
    /// `list.remove` de Python, la PREMIERE occurrence est retiree.
    pub fn retirer_action(&mut self, action: &A) -> Option<A>
    where
        A: PartialEq,
    {
        let actions = self.actions_non_explorees.as_mut()?;
        let index = actions.iter().position(|a| a == action)?;
        Some(actions.remove(index))
    }

    /// Toutes les actions ont-elles ete expanduees ?
    ///
    /// La liste des actions est etablie au premier appel ; elle est ensuite
    /// consommee par l'expansion, qui en retire un coup a la fois.
    pub fn est_fully_expanded<J>(&mut self, jeu: &J) -> bool
    where
        J: JeuSommeNulle<Etat = E, Action = A> + ?Sized,
    {
        self.init_actions_non_explorees(jeu);
        self.actions_non_explorees
            .as_ref()
            .map_or(true, |actions| actions.is_empty())
    }
}

/// La convention de comptage des gains d'une simulation.
///
/// Les carnets Rust de la serie Search n'utilisent pas tous la meme
/// convention, parce que leurs jumeaux Python n'en utilisent pas la meme :
/// chacun est la reference de son carnet, et un carnet Rust qui ne reprend
/// pas la convention de son jumeau affiche des chiffres differents. La crate
/// porte donc les deux, et le carnet choisit.
///
/// | Convention | Ce que le noeud compte | Ce que la selection maximise |
/// |---|---|---|
/// | [`Convention::NegamaxRacine`] | la valeur du camp qui joue A ce noeud | l oppose de cette valeur (le parent est l adversaire) |
/// | [`Convention::VictoiresParJoueur`] | les victoires du camp qui vient de jouer vers ce noeud (le camp du parent) | cette proportion |
///
/// La difference se voit surtout sur une nulle : en negamax, une nulle vaut
/// `0.0` et les deux camps se neutralisent ; en victoires par joueur, une
/// nulle vaut un demi-point pour chacun des deux camps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Convention {
    /// Negamax a reference racine : le gain de chaque simulation est rapporte
    /// au joueur de la racine, et la selection prend l oppose de l exploitation.
    /// C'est la convention du carnet Search-07.
    NegamaxRacine,
    /// Compte de victoires : chaque noeud compte les victoires du camp qui
    /// vient de jouer VERS ce noeud -- c'est-a-dire le joueur dont le coup a
    /// mene a ce noeud, qui est le camp du parent -- une nulle valant un
    /// demi-point pour chacun des deux camps. C'est la convention du carnet
    /// App-12 (Puissance 4) et celle de son jumeau Python, dont le noeud
    /// porte `player` = « le joueur qui vient de jouer pour atteindre ce
    /// noeud ».
    VictoiresParJoueur,
}

/// La politique d'expansion : le coup que l arbre retient a chaque
/// expansion.
///
/// Comme la politique de rollout, elle recoit les actions restantes et le
/// generateur ; elle rend l action a expandre.
pub trait PolitiqueExpansion<A> {
    /// L'action a expandre parmi celles qui restent, `None` s'il n'en reste
    /// aucune.
    fn choisir_expansion(&self, actions: &[A], alea: &mut PyRandom) -> Option<A>;
}

/// L'expansion deterministe : la DERNIERE action de la liste.
///
/// C'est le comportement par defaut du moteur : le carnet Search-07 compte
/// ses actions dans l'ordre inverse de `jeu.actions` et n'y tire aucun
/// hasard.
pub struct ExpansionDeterministe;

impl<A: Copy> PolitiqueExpansion<A> for ExpansionDeterministe {
    fn choisir_expansion(&self, actions: &[A], _alea: &mut PyRandom) -> Option<A> {
        actions.last().copied()
    }
}

/// L'expansion aleatoire : une action tiree au hasard parmi celles qui
/// restent.
///
/// Elle consomme exactement un tirage du generateur par expansion, comme le
/// `random.choice` de CPython que le carnet App-12 utilise pour choisir son
/// coup non explore. Le carnet Rust peut ainsi rejouer le meme flux de
/// tirages que son jumeau Python.
pub struct ExpansionAleatoire;

impl<A: Copy> PolitiqueExpansion<A> for ExpansionAleatoire {
    fn choisir_expansion(&self, actions: &[A], alea: &mut PyRandom) -> Option<A> {
        if actions.is_empty() {
            return None;
        }
        let index = alea.randbelow(actions.len() as u64) as usize;
        Some(actions[index])
    }
}

/// La politique de rollout : le coup joue pendant la simulation.
///
/// La politique recoit les coups legaux de la position et le generateur ; elle
/// rend le coup a jouer. Le generateur est passe explicitement (le carnet
/// decide de la graine et du flux), comme le jeu lui-meme.
pub trait PolitiqueRollout<A> {
    /// Le coup a jouer parmi les coups legaux.
    fn choisir(&self, coups: &[A], alea: &mut PyRandom) -> A;
}

/// La politique uniforme : un coup legal tire au hasard.
///
/// Elle consomme exactement un tirage du generateur par pas de simulation, ce
/// qui permet de rejouer la meme suite de tirages qu'un `random.choice` de
/// CPython.
pub struct RolloutUniforme;

impl<A: Copy> PolitiqueRollout<A> for RolloutUniforme {
    fn choisir(&self, coups: &[A], alea: &mut PyRandom) -> A {
        coups[alea.randbelow(coups.len() as u64) as usize]
    }
}

/// Les compteurs d'une recherche.
///
/// L'affichage reprend la forme du dictionnaire du jumeau Python, pour que les
/// deux cotes se comparent ligne a ligne :
/// `{'selections': 1000, 'expansions': 1000, 'simulations': 1000, 'backprops': 1000}`.
#[derive(Clone, Copy, Debug)]
pub struct Stats {
    /// Le nombre de descentes dans l'arbre (selection).
    pub selections: u32,
    /// Le nombre de noeuds ajoutes (expansion).
    pub expansions: u32,
    /// Le nombre de parties simulees (simulation).
    pub simulations: u32,
    /// Le nombre de remontees de resultat (retropropagation).
    pub backprops: u32,
}

impl std::fmt::Display for Stats {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(
            f,
            "{{'selections': {}, 'expansions': {}, 'simulations': {}, 'backprops': {}}}",
            self.selections, self.expansions, self.simulations, self.backprops
        )
    }
}

/// Le moteur MCTS, ecrit une seule fois pour tout jeu qui implemente
/// [`JeuSommeNulle`].
///
/// La recherche EMPRUNTE le jeu (`&J`) et le generateur (`&mut PyRandom`), que
/// les cellules se passent explicitement. A chaque recherche correspond un
/// nouvel arbre (`arene`).
pub struct Mcts<
    'a,
    J: JeuSommeNulle + ?Sized,
    P: PolitiqueRollout<J::Action> = RolloutUniforme,
    E: PolitiqueExpansion<J::Action> = ExpansionDeterministe,
> {
    jeu: &'a J,
    c: f64,
    convention: Convention,
    politique: P,
    expansion: E,
    /// L'arbre de la recherche courante.
    pub arene: Vec<NoeudMcts<J::Etat, J::Action>>,
    /// Les compteurs de la recherche courante.
    pub stats: Stats,
}

impl<'a, J: JeuSommeNulle + ?Sized> Mcts<'a, J, RolloutUniforme, ExpansionDeterministe> {
    /// Une recherche dont le rollout est uniforme.
    ///
    /// `c` est le parametre d'exploration (l'optimum theorique vaut `sqrt(2)`).
    pub fn nouveau(jeu: &'a J, c: f64) -> Self {
        Mcts::avec_politique(jeu, c, RolloutUniforme)
    }
}

impl<'a, J: JeuSommeNulle + ?Sized, P: PolitiqueRollout<J::Action>> Mcts<'a, J, P, ExpansionDeterministe> {
    /// Une recherche dont la politique de rollout est choisie par l'appelant.
    ///
    /// La convention de comptage est le negamax a reference racine et
    /// l'expansion est deterministe : ce sont les choix du carnet Search-07.
    pub fn avec_politique(jeu: &'a J, c: f64, politique: P) -> Self {
        Mcts::complet(
            jeu,
            c,
            Convention::NegamaxRacine,
            politique,
            ExpansionDeterministe,
        )
    }
}

impl<'a, J: JeuSommeNulle + ?Sized, P: PolitiqueRollout<J::Action>, E: PolitiqueExpansion<J::Action>>
    Mcts<'a, J, P, E>
{
    /// Une recherche entierement configuree.
    ///
    /// Le carnet choisit la convention de comptage (celle de son jumeau
    /// Python), la politique de rollout et la politique d'expansion. Les
    /// raccourcis `nouveau` et `avec_politique` correspondent au negamax a
    /// reference racine avec expansion deterministe.
    pub fn complet(
        jeu: &'a J,
        c: f64,
        convention: Convention,
        politique: P,
        expansion: E,
    ) -> Self {
        Mcts {
            jeu,
            c,
            convention,
            politique,
            expansion,
            arene: Vec::new(),
            stats: Stats {
                selections: 0,
                expansions: 0,
                simulations: 0,
                backprops: 0,
            },
        }
    }

    /// La convention de comptage en usage.
    pub fn convention(&self) -> Convention {
        self.convention
    }

    /// La politique de rollout en usage.
    pub fn politique(&self) -> &P {
        &self.politique
    }

    /// La politique d'expansion en usage.
    pub fn politique_expansion(&self) -> &E {
        &self.expansion
    }

    /// Execute MCTS depuis l'etat donne.
    ///
    /// Rend (meilleure_action, valeur estimee) ; la valeur est lue du point de
    /// vue du joueur a la RACINE de la recherche. Une recherche sans enfant
    /// (budget nul, ou position terminale) rend `(None, 0.0)`.
    pub fn recherche(
        &mut self,
        alea: &mut PyRandom,
        etat: &J::Etat,
        iterations: u32,
    ) -> (Option<J::Action>, f64) {
        let (action, valeur, _) = self.recherche_avec_visites(alea, etat, iterations);
        (action, valeur)
    }

    /// La meme recherche, qui rend aussi le nombre de visites du coup retenu.
    pub fn recherche_avec_visites(
        &mut self,
        alea: &mut PyRandom,
        etat: &J::Etat,
        iterations: u32,
    ) -> (Option<J::Action>, f64, u32) {
        self.arene = vec![NoeudMcts::nouveau(etat.clone(), None, None)];
        // Convention negamax a reference fixe : le gain de chaque rollout est
        // rapporte au joueur de la RACINE, quel qu'il soit (MAX ou MIN). Le
        // signe des statistiques remontees et la lecture de la valeur retouree
        // en decoulent -- et ne dependent plus de qui joue a la racine.
        let joueur_racine = self.jeu.joueur(etat);

        for _ in 0..iterations {
            let noeud = self.selection(alea, 0);
            let etat_final = self.simulation(alea, noeud);
            self.backpropagation(noeud, &etat_final, joueur_racine);
        }

        if self.arene[0].enfants.is_empty() {
            return (None, 0.0, 0);
        }
        // L'enfant retenu est un noeud de l'adversaire de la racine : ses
        // victoires sont stockees du point de vue de SON joueur. On rend
        // l'oppose pour lire la valeur du point de vue de la racine.
        let meilleur = self.arene[0].meilleur_enfant_visites(&self.arene);
        let n = &self.arene[meilleur];
        let valeur = if n.visites > 0 {
            match self.convention {
                Convention::NegamaxRacine => -n.victoires / n.visites as f64,
                Convention::VictoiresParJoueur => n.victoires / n.visites as f64,
            }
        } else {
            0.0
        };
        (n.action, valeur, n.visites)
    }

    /// Descend dans l'arbre jusqu'a trouver un noeud a explorer.
    fn selection(&mut self, alea: &mut PyRandom, mut noeud: usize) -> usize {
        self.stats.selections += 1;

        while !self.jeu.est_terminal(&self.arene[noeud].etat) {
            if !self.arene[noeud].est_fully_expanded(self.jeu) {
                return self.expansion(alea, noeud);
            }
            noeud = self.arene[noeud].meilleur_enfant_ucb1_avec(&self.arene, self.c, self.convention);
        }
        noeud
    }

    /// Ajoute un nouvel enfant a l'arbre.
    ///
    /// L'action expandue est choisie par la politique d'expansion : la
    /// DERNIERE de la liste par defaut (l'ordre inverse de `jeu.actions`, la
    /// case 8 avant la case 0 au Morpion), ou une action tiree au hasard si le
    /// carnet le demande.
    fn expansion(&mut self, alea: &mut PyRandom, noeud: usize) -> usize {
        self.stats.expansions += 1;

        self.arene[noeud].init_actions_non_explorees(self.jeu);
        let action = {
            let actions = self.arene[noeud].actions_restantes();
            self.expansion.choisir_expansion(actions, alea)
        };
        let Some(action) = action else {
            return noeud; // liste vide : plus rien a expandre
        };
        let Some(action) = self.arene[noeud].retirer_action(&action) else {
            return noeud;
        };
        let nouvel_etat = self.jeu.resultat(&self.arene[noeud].etat, action);
        let enfant = self.arene.len();
        self.arene
            .push(NoeudMcts::nouveau(nouvel_etat, Some(noeud), Some(action)));
        self.arene[noeud].enfants.push((action, enfant));
        enfant
    }

    /// Simule une partie aleatoire depuis le noeud.
    ///
    /// Rend l'ETAT FINAL de la simulation : la convention de comptage decide
    /// ensuite ce qu'elle en fait (valeur du point de vue de la racine, ou
    /// victoires du camp qui vient de jouer).
    fn simulation(&mut self, alea: &mut PyRandom, noeud: usize) -> J::Etat {
        self.stats.simulations += 1;

        let mut etat = self.arene[noeud].etat.clone();
        while !self.jeu.est_terminal(&etat) {
            let actions = self.jeu.actions(&etat);
            let action = self.politique.choisir(&actions, alea);
            etat = self.jeu.resultat(&etat, action);
        }
        etat
    }

    /// Remonte le resultat dans l'arbre.
    ///
    /// En negamax a reference racine, le resultat est vu du point de vue du
    /// joueur de la racine ; a chaque noeud on stocke la valeur du point de vue
    /// du joueur qui joue A CE NOEUD : meme signe si ce joueur est celui de la
    /// racine, oppose sinon.
    ///
    /// En victoires par joueur, chaque noeud compte les victoires du camp qui
    /// vient de jouer vers ce noeud -- c'est-a-dire du camp adverse de celui
    /// qui joue a ce noeud, qui est le camp du parent -- et une nulle vaut un
    /// demi-point pour chacun des deux camps.
    fn backpropagation(&mut self, mut noeud: usize, etat_final: &J::Etat, joueur_racine: Joueur) {
        self.stats.backprops += 1;

        let resultat_racine = self.jeu.utilite(etat_final, joueur_racine);

        loop {
            let camp = self.jeu.joueur(&self.arene[noeud].etat);
            let gain = match self.convention {
                Convention::NegamaxRacine => {
                    if camp == joueur_racine {
                        resultat_racine
                    } else {
                        -resultat_racine
                    }
                }
                Convention::VictoiresParJoueur => {
                    let utilite = self.jeu.utilite(etat_final, camp);
                    if utilite > 0.0 {
                        // Le camp qui joue ici a gagne : l'autre a perdu.
                        0.0
                    } else if utilite < 0.0 {
                        // Le camp qui joue ici a perdu : l'autre a gagne.
                        1.0
                    } else {
                        // Nulle : un demi-point pour chacun.
                        0.5
                    }
                }
            };
            let n = &mut self.arene[noeud];
            n.visites += 1;
            n.victoires += gain;
            match n.parent {
                Some(parent) => noeud = parent,
                None => break,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Un Tic-Tac-Toe minimal, pour les tests de la crate.
    ///
    /// L'etat est la grille aplat (9 cases) et le symbole au trait ; l'action
    /// est l'indice de la case jouee.
    type Grille = ([u8; 9], u8);

    const LIGNES: [[usize; 3]; 8] = [
        [0, 1, 2],
        [3, 4, 5],
        [6, 7, 8],
        [0, 3, 6],
        [1, 4, 7],
        [2, 5, 8],
        [0, 4, 8],
        [2, 4, 6],
    ];

    struct TicTacToe;

    impl TicTacToe {
        fn vainqueur(&self, grille: &[u8; 9]) -> Option<u8> {
            for ligne in LIGNES {
                if grille[ligne[0]] != b' '
                    && grille[ligne[0]] == grille[ligne[1]]
                    && grille[ligne[1]] == grille[ligne[2]]
                {
                    return Some(grille[ligne[0]]);
                }
            }
            None
        }
    }

    impl JeuSommeNulle for TicTacToe {
        type Etat = Grille;
        type Action = usize;

        fn etat_initial(&self) -> Grille {
            ([b' '; 9], b'X')
        }

        fn joueur(&self, etat: &Grille) -> Joueur {
            if etat.1 == b'X' {
                Joueur::Max
            } else {
                Joueur::Min
            }
        }

        fn actions(&self, etat: &Grille) -> Vec<usize> {
            (0..9).filter(|&i| etat.0[i] == b' ').collect()
        }

        fn resultat(&self, etat: &Grille, action: usize) -> Grille {
            let (mut grille, joueur) = (etat.0, etat.1);
            grille[action] = joueur;
            (grille, if joueur == b'X' { b'O' } else { b'X' })
        }

        fn est_terminal(&self, etat: &Grille) -> bool {
            self.vainqueur(&etat.0).is_some() || !etat.0.contains(&b' ')
        }

        fn utilite(&self, etat: &Grille, joueur: Joueur) -> f64 {
            match self.vainqueur(&etat.0) {
                Some(symbole) => {
                    let gagnant = if symbole == b'X' { Joueur::Max } else { Joueur::Min };
                    if gagnant == joueur {
                        1.0
                    } else {
                        -1.0
                    }
                }
                None => 0.0,
            }
        }
    }

    /// Un etat ou X menace de gagner en jouant la case 8 (diagonale 0-4-8).
    fn etat_max_menace() -> Grille {
        ([b'X', b'O', b' ', b' ', b'X', b'O', b' ', b' ', b' '], b'X')
    }

    /// Un etat ou X a une double menace (cases 3 et 8) : O est perdu.
    fn etat_min_perdu() -> Grille {
        ([b'X', b'O', b' ', b' ', b'X', b'O', b'X', b' ', b' '], b'O')
    }

    #[test]
    fn les_compteurs_valent_le_budget_d_iterations() {
        let jeu = TicTacToe;
        let mut alea = PyRandom::new(42);
        let mut mcts = Mcts::nouveau(&jeu, 1.41);
        let _ = mcts.recherche(&mut alea, &jeu.etat_initial(), 250);
        assert_eq!(mcts.stats.selections, 250);
        assert_eq!(mcts.stats.expansions, 250);
        assert_eq!(mcts.stats.simulations, 250);
        assert_eq!(mcts.stats.backprops, 250);
    }

    #[test]
    fn les_compteurs_s_affichent_comme_le_dictionnaire_python() {
        let stats = Stats {
            selections: 1000,
            expansions: 1000,
            simulations: 1000,
            backprops: 1000,
        };
        assert_eq!(
            stats.to_string(),
            "{'selections': 1000, 'expansions': 1000, 'simulations': 1000, 'backprops': 1000}"
        );
    }

    #[test]
    fn le_coup_rendu_est_legal() {
        let jeu = TicTacToe;
        let mut alea = PyRandom::new(7);
        let mut mcts = Mcts::nouveau(&jeu, 1.41);
        let (action, valeur) = mcts.recherche(&mut alea, &jeu.etat_initial(), 500);
        let action = action.expect("une action doit etre rendue");
        assert!(jeu.actions(&jeu.etat_initial()).contains(&action));
        assert!((-1.0..=1.0).contains(&valeur), "valeur hors bornes : {valeur}");
    }

    #[test]
    fn la_meme_graine_donne_la_meme_decision() {
        let jeu = TicTacToe;
        let mut alea_a = PyRandom::new(42);
        let mut alea_b = PyRandom::new(42);
        let mut mcts_a = Mcts::nouveau(&jeu, 1.41);
        let mut mcts_b = Mcts::nouveau(&jeu, 1.41);
        let etat = jeu.etat_initial();
        let (action_a, valeur_a) = mcts_a.recherche(&mut alea_a, &etat, 800);
        let (action_b, valeur_b) = mcts_b.recherche(&mut alea_b, &etat, 800);
        assert_eq!(action_a, action_b);
        assert_eq!(valeur_a, valeur_b);
    }

    #[test]
    fn la_valeur_se_lit_du_point_de_vue_du_joueur_a_la_racine() {
        // X joue et gagne en une case (la diagonale 0-4-8) : la valeur rendue
        // doit etre positive, lue du point de vue du joueur a la racine.
        let jeu = TicTacToe;
        let mut alea = PyRandom::new(11);
        let mut mcts = Mcts::nouveau(&jeu, 1.41);
        let (action, valeur) = mcts.recherche(&mut alea, &etat_max_menace(), 300);
        assert_eq!(action, Some(8), "le coup gagnant n'a pas ete trouve");
        assert!(valeur > 0.0, "valeur negative pour une position gagnante : {valeur}");
    }

    #[test]
    fn min_a_la_racine_voit_une_valeur_negative_quand_max_gagne() {
        // Cette fois c'est O (MIN) qui joue, et X a une double menace (cases 3
        // et 8) : O est perdu. La valeur reste lue du point de vue du joueur a
        // la racine, donc negative.
        let jeu = TicTacToe;
        let mut alea = PyRandom::new(11);
        let mut mcts = Mcts::nouveau(&jeu, 1.41);
        let (_, valeur) = mcts.recherche(&mut alea, &etat_min_perdu(), 300);
        assert!(
            valeur < 0.0,
            "valeur positive pour une position perdante : {valeur}"
        );
    }

    #[test]
    fn un_budget_nul_ne_rend_aucune_action() {
        let jeu = TicTacToe;
        let mut alea = PyRandom::new(3);
        let mut mcts = Mcts::nouveau(&jeu, 1.41);
        let (action, valeur, visites) = mcts.recherche_avec_visites(&mut alea, &jeu.etat_initial(), 0);
        assert_eq!(action, None);
        assert_eq!(valeur, 0.0);
        assert_eq!(visites, 0);
    }

    #[test]
    fn ucb1_vaut_l_infini_pour_un_noeud_jamais_visite() {
        let jeu = TicTacToe;
        let racine = NoeudMcts::nouveau(jeu.etat_initial(), None, None);
        let enfant = NoeudMcts::nouveau(jeu.etat_initial(), Some(0), Some(4));
        let arene = vec![racine, enfant];
        assert_eq!(arene[1].ucb1(&arene, 1.41), f64::INFINITY);
    }

    #[test]
    fn ucb1_suit_la_formule_ucb1_en_negamax() {
        let jeu = TicTacToe;
        let mut racine = NoeudMcts::nouveau(jeu.etat_initial(), None, None);
        racine.visites = 16;
        let mut enfant = NoeudMcts::nouveau(jeu.etat_initial(), Some(0), Some(4));
        enfant.visites = 4;
        enfant.victoires = 2.0;
        let arene = vec![racine, enfant];
        // Le parent a 16 visites : exploitation 0.5, exploration c * sqrt(ln(16)/4).
        let attendu = -0.5 + 1.41 * ((16f64).ln() / 4.0).sqrt();
        assert!((arene[1].ucb1(&arene, 1.41) - attendu).abs() < 1e-12);
    }

    #[test]
    fn le_noeud_retenu_est_le_plus_visite() {
        let jeu = TicTacToe;
        let racine = NoeudMcts::nouveau(jeu.etat_initial(), None, None);
        let mut a = NoeudMcts::nouveau(jeu.etat_initial(), Some(0), Some(0));
        a.visites = 3;
        let mut b = NoeudMcts::nouveau(jeu.etat_initial(), Some(0), Some(1));
        b.visites = 9;
        let arene = vec![racine, a, b];
        let mut noeud = NoeudMcts::nouveau(jeu.etat_initial(), None, None);
        noeud.enfants = vec![(0, 1), (1, 2)];
        assert_eq!(noeud.meilleur_enfant_visites(&arene), 2);
    }

    #[test]
    fn la_politique_uniforme_consomme_un_tirage_par_coup() {
        let jeu = TicTacToe;
        let coups = jeu.actions(&jeu.etat_initial());
        let mut alea = PyRandom::new(5);
        let mut reference = PyRandom::new(5);
        let choisi = RolloutUniforme.choisir(&coups, &mut alea);
        // Le meme generateur, tire dans le meme ordre, rend le meme coup.
        let attendu = reference.randbelow(coups.len() as u64) as usize;
        assert_eq!(choisi, coups[attendu]);
    }

    #[test]
    fn joueur_s_affiche_comme_dans_le_carnet_python() {
        assert_eq!(format!("{}", Joueur::Max), "MAX");
        assert_eq!(format!("{}", Joueur::Min), "MIN");
    }

    #[test]
    fn afficher_par_defaut_montre_l_etat_en_debug() {
        let jeu = TicTacToe;
        let etat = jeu.etat_initial();
        assert_eq!(jeu.afficher(&etat), format!("{:?}", etat));
    }

    #[test]
    fn un_jeu_peut_redefinir_afficher() {
        struct JeuAffiche(TicTacToe);
        impl JeuSommeNulle for JeuAffiche {
            type Etat = Grille;
            type Action = usize;
            fn etat_initial(&self) -> Grille { self.0.etat_initial() }
            fn joueur(&self, etat: &Grille) -> Joueur { self.0.joueur(etat) }
            fn actions(&self, etat: &Grille) -> Vec<usize> { self.0.actions(etat) }
            fn resultat(&self, etat: &Grille, action: usize) -> Grille { self.0.resultat(etat, action) }
            fn est_terminal(&self, etat: &Grille) -> bool { self.0.est_terminal(etat) }
            fn utilite(&self, etat: &Grille, joueur: Joueur) -> f64 { self.0.utilite(etat, joueur) }
            fn afficher(&self, _etat: &Grille) -> String { "grille".to_string() }
        }
        let jeu = JeuAffiche(TicTacToe);
        assert_eq!(jeu.afficher(&jeu.etat_initial()), "grille");
    }

    #[test]
    fn l_expansion_deterministe_renvoie_la_derniere_action() {
        let actions = [0usize, 1, 2, 3];
        let mut alea = PyRandom::new(9);
        assert_eq!(ExpansionDeterministe.choisir_expansion(&actions, &mut alea), Some(3));
    }

    #[test]
    fn l_expansion_aleatoire_consomme_un_tirage_par_expansion() {
        // Meme generateur, meme ordre de tirage : meme action. C'est ce qui
        // permet a un carnet Rust de rejouer le flux de son jumeau Python.
        let actions = [0usize, 1, 2, 3, 4];
        let mut alea = PyRandom::new(5);
        let mut reference = PyRandom::new(5);
        let choisi = ExpansionAleatoire.choisir_expansion(&actions, &mut alea);
        let attendu = actions[reference.randbelow(actions.len() as u64) as usize];
        assert_eq!(choisi, Some(attendu));
    }

    #[test]
    fn l_expansion_aleatoire_ne_tire_pas_quand_la_liste_est_vide() {
        let mut alea = PyRandom::new(5);
        let vide: [usize; 0] = [];
        assert_eq!(ExpansionAleatoire.choisir_expansion(&vide, &mut alea), None);
    }

    #[test]
    fn retirer_action_enleve_la_premiere_occurrence() {
        let jeu = TicTacToe;
        let mut noeud = NoeudMcts::nouveau(jeu.etat_initial(), None, None);
        noeud.init_actions_non_explorees(&jeu);
        assert_eq!(noeud.actions_restantes().len(), 9);
        assert_eq!(noeud.retirer_action(&4), Some(4));
        assert!(!noeud.actions_restantes().contains(&4));
        assert_eq!(noeud.actions_restantes().len(), 8);
        // Une action absente ne retire rien.
        assert_eq!(noeud.retirer_action(&4), None);
        assert_eq!(noeud.actions_restantes().len(), 8);
    }

    #[test]
    fn ucb1_en_victoires_par_joueur_prend_l_exploitation_telle_quelle() {
        let jeu = TicTacToe;
        let mut racine = NoeudMcts::nouveau(jeu.etat_initial(), None, None);
        racine.visites = 16;
        let mut enfant = NoeudMcts::nouveau(jeu.etat_initial(), Some(0), Some(4));
        enfant.visites = 4;
        enfant.victoires = 2.0;
        let arene = vec![racine, enfant];
        // Meme exploration qu'en negamax, mais l'exploitation n'est pas opposee :
        // le noeud compte deja les victoires du camp du parent.
        let attendu = 0.5 + 1.41 * ((16f64).ln() / 4.0).sqrt();
        let obtenu = arene[1].ucb1_avec(&arene, 1.41, Convention::VictoiresParJoueur);
        assert!((obtenu - attendu).abs() < 1e-12);
    }

    /// Un jeu ou toute partie se termine sur une nulle : aucun camp ne gagne.
    struct JeuNul;

    impl JeuSommeNulle for JeuNul {
        type Etat = ();
        type Action = usize;

        fn etat_initial(&self) {}
        fn joueur(&self, _etat: &()) -> Joueur {
            Joueur::Max
        }
        fn actions(&self, _etat: &()) -> Vec<usize> {
            vec![0]
        }
        fn resultat(&self, _etat: &(), _action: usize) {}
        fn est_terminal(&self, _etat: &()) -> bool {
            true
        }
        fn utilite(&self, _etat: &(), _joueur: Joueur) -> f64 {
            0.0
        }
    }

    #[test]
    fn la_nulle_vaut_un_demi_point_en_victoires_par_joueur() {
        // Temoin : sur une nulle, le negamax n'ajoute rien, la convention
        // « victoires par joueur » ajoute un demi-point -- comme le fait le
        // carnet de Puissance 4.
        let jeu = JeuNul;
        let mut alea = PyRandom::new(1);
        let mut negamax = Mcts::nouveau(&jeu, 1.41);
        negamax.recherche(&mut alea, &(), 10);
        let total_negamax: f64 = negamax.arene.iter().map(|n| n.victoires).sum();
        assert_eq!(total_negamax, 0.0);

        let mut alea = PyRandom::new(1);
        let mut par_joueur = Mcts::complet(
            &jeu,
            1.41,
            Convention::VictoiresParJoueur,
            RolloutUniforme,
            ExpansionAleatoire,
        );
        par_joueur.recherche(&mut alea, &(), 10);
        let total: f64 = par_joueur.arene.iter().map(|n| n.victoires).sum();
        // Dix simulations, chacune demi-point pour le noeud de la racine.
        assert_eq!(total, 5.0);
    }

    /// Un jeu sans nulle possible : une seule case, que MAX remplit et gagne.
    struct JeuUneCase;

    impl JeuSommeNulle for JeuUneCase {
        type Etat = u8;
        type Action = usize;

        fn etat_initial(&self) -> u8 {
            0
        }
        fn joueur(&self, etat: &u8) -> Joueur {
            if *etat == 0 {
                Joueur::Max
            } else {
                Joueur::Min
            }
        }
        fn actions(&self, etat: &u8) -> Vec<usize> {
            if *etat == 0 {
                vec![0]
            } else {
                Vec::new()
            }
        }
        fn resultat(&self, _etat: &u8, _action: usize) -> u8 {
            1
        }
        fn est_terminal(&self, etat: &u8) -> bool {
            *etat == 1
        }
        fn utilite(&self, etat: &u8, joueur: Joueur) -> f64 {
            if *etat == 0 {
                return 0.0;
            }
            if joueur == Joueur::Max {
                1.0
            } else {
                -1.0
            }
        }
    }

    #[test]
    fn les_conventions_lisent_la_meme_valeur_sur_un_jeu_sans_nulle() {
        // Sur un jeu sans nulle possible, les deux conventions ne different que
        // par le signe de l'exploitation et par la maniere de lire la valeur :
        // elles choisissent le meme coup et rendent la meme valeur.
        let jeu = JeuUneCase;
        let mut alea = PyRandom::new(42);
        let mut negamax = Mcts::nouveau(&jeu, 1.41);
        let (action_a, valeur_a) = negamax.recherche(&mut alea, &jeu.etat_initial(), 50);
        let mut alea = PyRandom::new(42);
        let mut par_joueur = Mcts::complet(
            &jeu,
            1.41,
            Convention::VictoiresParJoueur,
            RolloutUniforme,
            ExpansionDeterministe,
        );
        let (action_b, valeur_b) = par_joueur.recherche(&mut alea, &jeu.etat_initial(), 50);
        assert_eq!(action_a, action_b);
        assert_eq!(action_a, Some(0));
        assert_eq!(valeur_a, 1.0);
        assert_eq!(valeur_b, 1.0);
    }
}
