/// Modele objet de Sui sur un exemple de jeton non fongible.
module sc21_sui::my_nft;

use std::string::String;
use sui::url::Url;

/// Objet possede et transferable publiquement :
/// `key` lui donne une identite (`UID`), `store` autorise tout porteur a le transferer.
public struct NFT has key, store {
    id: UID,
    name: String,
    description: String,
    url: Url,
}

/// Capacite d'administration : possedee (`key`) mais sans `store`.
/// Elle ne peut partir que par un transfert prive, decide par ce module.
public struct AdminCap has key {
    id: UID,
}

/// A la publication, la capacite d'administration part a l'editeur du module.
fun init(ctx: &mut TxContext) {
    transfer::transfer(AdminCap { id: object::new(ctx) }, ctx.sender());
}

/// Frapper un NFT : l'appelant doit presenter `AdminCap`, qu'il detient.
public fun mint(
    _: &AdminCap,
    name: String,
    description: String,
    url: Url,
    recipient: address,
    ctx: &mut TxContext,
) {
    let nft = NFT {
        id: object::new(ctx),
        name,
        description,
        url,
    };
    transfer::public_transfer(nft, recipient);
}

/// Transferer un NFT : porteur quelconque, grace a `store`.
public fun transfer(nft: NFT, recipient: address) {
    transfer::public_transfer(nft, recipient);
}

/// Lire le nom sans consommer l'objet.
public fun name(nft: &NFT): String {
    nft.name
}

/// Detruire un NFT : la regle du langage impose de detruire explicitement son `UID`.
public fun burn(nft: NFT) {
    let NFT { id, name: _, description: _, url: _ } = nft;
    object::delete(id);
}

/// Point d'entree reserve aux tests, meme raison que dans `my_coin`.
#[test_only]
public fun init_for_testing(ctx: &mut TxContext) {
    init(ctx);
}
