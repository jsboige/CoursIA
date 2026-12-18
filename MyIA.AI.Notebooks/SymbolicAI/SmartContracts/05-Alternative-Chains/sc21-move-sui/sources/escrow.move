/// Séquestre (escrow) : le paiement reste bloqué dans un objet partagé jusqu'à ce que
/// l'acheteur déclaré confirme, ou que le vendeur annule.
module sc21_sui::escrow;

use sui::balance::Balance;
use sui::coin::Coin;
use sui::sui::SUI;

/// Seul l'acheteur déclaré peut conclure ; seul le vendeur peut annuler.
const ENotBuyer: u64 = 0;
const ENotSeller: u64 = 1;

/// Objet partagé : `key` donne l'identité ; `store` permet le stockage dans d'autres valeurs.
/// Partagé, il ne dépend plus de qui le possède : n'importe qui peut le passer
/// en argument, et l'assertion sur l'expéditeur fait alors le contrôle d'accès.
/// Le champ est un `Balance<SUI>` : un `Coin<SUI>` y serait signalé par le linter
/// `coin_field`, parce qu'un `Coin` traîne un `UID` inutile quand il est rangé.
public struct Escrow has key, store {
    id: UID,
    seller: address,
    buyer: address,
    amount: u64,
    payment: Balance<SUI>,
}

/// Ouvrir un séquestre avec un paiement fourni par l'appelant, puis le partager.
/// Les adresses du vendeur et de l'acheteur sont choisies par l'appelant : cette
/// fonction ne vérifie ni leur identité ni un accord préalable entre les parties.
public fun create(seller: address, buyer: address, payment: Coin<SUI>, ctx: &mut TxContext) {
    let escrow = Escrow {
        id: object::new(ctx),
        seller,
        buyer,
        amount: payment.value(),
        payment: payment.into_balance(),
    };
    transfer::share_object(escrow);
}

/// Conclure : l'appelant doit être l'acheteur déclaré, le paiement part au vendeur.
public fun complete(escrow: Escrow, ctx: &mut TxContext) {
    let Escrow { id, seller, buyer, amount: _, payment } = escrow;
    assert!(ctx.sender() == buyer, ENotBuyer);
    transfer::public_transfer(payment.into_coin(ctx), seller);
    id.delete();
}

/// Annuler : l'appelant doit être le vendeur, le paiement lui revient.
public fun cancel(escrow: Escrow, ctx: &mut TxContext) {
    let Escrow { id, seller, buyer: _, amount: _, payment } = escrow;
    assert!(ctx.sender() == seller, ENotSeller);
    transfer::public_transfer(payment.into_coin(ctx), seller);
    id.delete();
}

/// Montant bloqué, lisible sans effet de bord.
public fun amount(escrow: &Escrow): u64 {
    escrow.amount
}
