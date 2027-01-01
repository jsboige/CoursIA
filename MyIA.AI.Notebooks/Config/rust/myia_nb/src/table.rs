//! Tables en HTML pour les carnets Rust.
//!
//! Un carnet Rust affichait ses tableaux en colonnes de largeur fixe, comme
//! le `print(df.to_string())` de pandas : chaque carnet recopiait ce
//! formateur, et les carnets C# ou Python de la meme serie n'avaient pas la
//! meme mise en page. La table se rend maintenant en HTML -- un vrai tableau
//! dans Jupyter -- et la conformite compare les nombres, pas la mise en page.
//!
//! L'affichage passe par le protocole d'evcxr : `affiche_table` imprime le
//! bloc `EVCXR_BEGIN_CONTENT text/html ... EVCXR_END_CONTENT`, que le noyau
//! rend comme une sortie `text/html`. `html_table` rend la meme table en
//! `String`, sans rien imprimer.

/// Remplace les caracteres qui auraient un sens en HTML par leur entite.
fn echappe(texte: &str) -> String {
    let mut sortie = String::with_capacity(texte.len());
    for c in texte.chars() {
        match c {
            '&' => sortie.push_str("&amp;"),
            '<' => sortie.push_str("&lt;"),
            '>' => sortie.push_str("&gt;"),
            '"' => sortie.push_str("&quot;"),
            autre => sortie.push(autre),
        }
    }
    sortie
}

/// Dit si la colonne `j` est numerique : toutes ses cellules s'ecrivent comme
/// un nombre.
///
/// Une colonne sans aucune ligne n'est pas declaree numerique : rien ne
/// permettrait de le dire.
fn colonne_numerique(lignes: &[Vec<String>], j: usize) -> bool {
    !lignes.is_empty()
        && lignes
            .iter()
            .all(|ligne| ligne.get(j).map(|v| v.parse::<f64>().is_ok()).unwrap_or(false))
}

/// Attribut d'alignement d'une colonne : les colonnes numeriques (entete
/// compris) vont a droite, les autres a gauche.
fn alignement(numerique: bool) -> &'static str {
    if numerique {
        " style=\"text-align:right\""
    } else {
        ""
    }
}

/// Rend une table en HTML : une ligne d'entetes (`<th>`), une ligne de
/// cellules (`<td>`) par ligne de `lignes`, colonnes numeriques alignees a
/// droite.
///
/// Une colonne est numerique quand toutes ses cellules s'ecrivent comme un
/// nombre (`f64`). Une ligne plus courte que les entetes est completee par
/// des cellules vides. Le texte des entetes et des cellules est echappe.
pub fn html_table(entetes: &[&str], lignes: &[Vec<String>]) -> String {
    let numeriques: Vec<bool> = (0..entetes.len())
        .map(|j| colonne_numerique(lignes, j))
        .collect();
    let mut sortie = String::from("<table>\n<thead>\n<tr>");
    for (j, entete) in entetes.iter().enumerate() {
        sortie.push_str(&format!(
            "<th{}>{}</th>",
            alignement(numeriques[j]),
            echappe(entete)
        ));
    }
    sortie.push_str("</tr>\n</thead>\n<tbody>\n");
    for ligne in lignes {
        sortie.push_str("<tr>");
        for j in 0..entetes.len() {
            let valeur = ligne.get(j).map(String::as_str).unwrap_or("");
            sortie.push_str(&format!(
                "<td{}>{}</td>",
                alignement(numeriques[j]),
                echappe(valeur)
            ));
        }
        sortie.push_str("</tr>\n");
    }
    sortie.push_str("</tbody>\n</table>");
    sortie
}

/// Enveloppe un document HTML pour le noyau evcxr.
///
/// Le noyau lit ce bloc sur la sortie standard et l'emet comme une sortie
/// `text/html` de la cellule.
pub fn evcxr_html(html: &str) -> String {
    format!("EVCXR_BEGIN_CONTENT text/html\n{}\nEVCXR_END_CONTENT", html)
}

/// Affiche une table en HTML dans un carnet Rust (sortie `text/html`).
pub fn affiche_table(entetes: &[&str], lignes: &[Vec<String>]) {
    println!("{}", evcxr_html(&html_table(entetes, lignes)));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lignes(valeurs: &[&[&str]]) -> Vec<Vec<String>> {
        valeurs
            .iter()
            .map(|ligne| ligne.iter().map(|v| v.to_string()).collect())
            .collect()
    }

    #[test]
    fn table_porte_entetes_lignes_et_alignement() {
        let html = html_table(
            &["module", "theoremes"],
            &lignes(&[&["Counting", "4"], &["Duality", "1"]]),
        );
        assert_eq!(
            html,
            "<table>\n<thead>\n<tr><th>module</th><th style=\"text-align:right\">theoremes</th></tr>\n</thead>\n<tbody>\n<tr><td>Counting</td><td style=\"text-align:right\">4</td></tr>\n<tr><td>Duality</td><td style=\"text-align:right\">1</td></tr>\n</tbody>\n</table>"
        );
    }

    #[test]
    fn colonne_mixte_reste_a_gauche() {
        let html = html_table(
            &["nom", "valeur"],
            &lignes(&[&["a", "1"], &["b", "n/d"]]),
        );
        assert!(!html.contains("text-align:right"));
        assert!(html.contains("<td>n/d</td>"));
    }

    #[test]
    fn colonne_numerique_a_droite_meme_avec_decimales_et_negatifs() {
        let html = html_table(
            &["x", "y"],
            &lignes(&[&["0.6", "-0.5"], &["0.50", "3"]]),
        );
        assert!(html.contains("<th style=\"text-align:right\">x</th>"));
        assert!(html.contains("<td style=\"text-align:right\">-0.5</td>"));
        assert!(html.contains("<td style=\"text-align:right\">0.50</td>"));
        assert!(html.contains("<td style=\"text-align:right\">0.6</td>"));
    }

    #[test]
    fn une_colonne_sans_ligne_n_est_pas_numerique() {
        let html = html_table(&["a", "b"], &[]);
        assert_eq!(
            html,
            "<table>\n<thead>\n<tr><th>a</th><th>b</th></tr>\n</thead>\n<tbody>\n</tbody>\n</table>"
        );
    }

    #[test]
    fn ligne_courte_est_completee_et_cellules_echappees() {
        let html = html_table(&["a", "b"], &lignes(&[&["<x & \"y\">"]]));
        assert!(html.contains("<td>&lt;x &amp; &quot;y&quot;&gt;</td><td></td>"));
    }

    #[test]
    fn enveloppe_evcxr_porte_le_bloc_html() {
        let bloc = evcxr_html("<table></table>");
        assert_eq!(
            bloc,
            "EVCXR_BEGIN_CONTENT text/html\n<table></table>\nEVCXR_END_CONTENT"
        );
    }
}
