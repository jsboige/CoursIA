/// Monnaie d'exemple du carnet SC-21 : creation, emission et destruction d'un `Coin<MY_COIN>`.
module sc21_sui::my_coin;

use sui::coin::{Self, Coin, TreasuryCap};
use sui::coin_registry;

/// One-Time Witness : le nom est celui du module en majuscules, et il n'a que `drop`.
/// Un module ne peut declarer qu'un seul type de cette forme, et la fonction `init`
/// qui le recoit ne s'execute qu'a la publication : le type prouve l'unicite de la monnaie.
public struct MY_COIN has drop {}

/// A la publication : creation de la monnaie, finalisation de son enregistrement,
/// puis envoi de la `TreasuryCap` a l'editeur du module.
fun init(witness: MY_COIN, ctx: &mut TxContext) {
    let (initializer, treasury_cap) = coin_registry::new_currency_with_otw(
        witness,
        9,
        b"MYC".to_string(),
        b"My Coin".to_string(),
        b"Monnaie d'exemple du carnet SC-21".to_string(),
        b"".to_string(),
        ctx,
    );
    coin_registry::finalize_and_delete_metadata_cap(initializer, ctx);
    transfer::public_transfer(treasury_cap, ctx.sender());
}

/// Emettre `amount` unites au profit de `recipient`.
/// Presenter la `TreasuryCap` est la seule autorisation : le type fait le controle d'acces.
public fun mint(cap: &mut TreasuryCap<MY_COIN>, amount: u64, recipient: address, ctx: &mut TxContext) {
    let coin = coin::mint(cap, amount, ctx);
    transfer::public_transfer(coin, recipient);
}

/// Detruire `coin` et rendre sa valeur. La meme `TreasuryCap` tient le compte des unites.
public fun burn(cap: &mut TreasuryCap<MY_COIN>, coin: Coin<MY_COIN>): u64 {
    coin::burn(cap, coin)
}

/// Point d'entree reserve aux tests : `init` est prive et ne s'execute qu'a la
/// publication d'un paquet reel, donc inatteignable depuis le module de tests.
#[test_only]
public fun init_for_testing(ctx: &mut TxContext) {
    init(MY_COIN {}, ctx);
}
