/// Tests unitaires du paquet, joués par `sui move test`.
///
/// Chaque test fait avancer un `test_scenario` : une suite de transactions dont on
/// choisit l'expéditeur. Les objets produits par une transaction rejoignent l'inventaire
/// de leur propriétaire (ou l'inventaire global pour les objets partagés) au passage
/// à la transaction suivante.
#[test_only]
module sc21_sui::sc21_sui_tests;

use sc21_sui::escrow::{Self, Escrow};
use sc21_sui::my_coin::{Self, MY_COIN};
use sc21_sui::my_nft::{Self, AdminCap, NFT};
use sui::coin::{Self, Coin, TreasuryCap};
use sui::sui::SUI;
use sui::test_scenario;
use sui::url;

/// Erreur des assertions internes des tests (valeur inattendue).
const EUnexpected: u64 = 0;

const DEPLOYER: address = @0xA;
const BUYER: address = @0xB;
const SELLER: address = @0xC;

#[test]
fun coin_supply_follows_the_treasury_cap() {
    let mut scenario = test_scenario::begin(DEPLOYER);
    {
        // Transaction 1 : publication du module, `init` s'execute pour l'editeur.
        my_coin::init_for_testing(test_scenario::ctx(&mut scenario));
    };
    // Transaction 2 : l'editeur emet 1 000 MY_COIN pour lui-meme.
    scenario.next_tx(DEPLOYER);
    {
        let mut cap = scenario.take_from_sender<TreasuryCap<MY_COIN>>();
        my_coin::mint(&mut cap, 1_000, DEPLOYER, test_scenario::ctx(&mut scenario));
        assert!(coin::total_supply(&cap) == 1_000, EUnexpected);
        scenario.return_to_sender(cap);
    };
    // Transaction 3 : il detruit 250 MY_COIN ; l'offre suit.
    scenario.next_tx(DEPLOYER);
    {
        let mut cap = scenario.take_from_sender<TreasuryCap<MY_COIN>>();
        let mut coin = scenario.take_from_sender<Coin<MY_COIN>>();
        assert!(coin.value() == 1_000, EUnexpected);
        // On detache 250 unites du coin, on les detruit, on rend le reste.
        let part = coin.split(250, test_scenario::ctx(&mut scenario));
        assert!(my_coin::burn(&mut cap, part) == 250, EUnexpected);
        assert!(coin::total_supply(&cap) == 750, EUnexpected);
        assert!(coin.value() == 750, EUnexpected);
        scenario.return_to_sender(coin);
        scenario.return_to_sender(cap);
    };
    // Transaction 4 : un tiers ne possede ni la `TreasuryCap` ni un `Coin<MY_COIN>`.
    scenario.next_tx(BUYER);
    {
        assert!(!scenario.has_most_recent_for_sender<TreasuryCap<MY_COIN>>(), EUnexpected);
        assert!(!scenario.has_most_recent_for_sender<Coin<MY_COIN>>(), EUnexpected);
    };
    scenario.end();
}

#[test]
fun nft_lifecycle_mint_transfer_burn() {
    let mut scenario = test_scenario::begin(DEPLOYER);
    {
        my_nft::init_for_testing(test_scenario::ctx(&mut scenario));
    };
    // Transaction 2 : l'editeur frappe un NFT et se l'envoie.
    scenario.next_tx(DEPLOYER);
    {
        let cap = scenario.take_from_sender<AdminCap>();
        my_nft::mint(
            &cap,
            b"CoursIA #1".to_string(),
            b"Jeton d'exemple du carnet SC-21".to_string(),
            url::new_unsafe_from_bytes(b"https://example.com/coursia/1.png"),
            DEPLOYER,
            test_scenario::ctx(&mut scenario),
        );
        scenario.return_to_sender(cap);
    };
    // Transaction 3 : l'editeur le transfer a l'acheteur (`store` le permet).
    scenario.next_tx(DEPLOYER);
    {
        let nft = scenario.take_from_sender<NFT>();
        my_nft::transfer(nft, BUYER);
    };
    // Transaction 4 : l'acheteur lit le nom, puis detruit le NFT.
    scenario.next_tx(BUYER);
    {
        let nft = scenario.take_from_sender<NFT>();
        assert!(my_nft::name(&nft) == b"CoursIA #1".to_string(), EUnexpected);
        my_nft::burn(nft);
        assert!(!scenario.has_most_recent_for_sender<NFT>(), EUnexpected);
    };
    scenario.end();
}

#[test]
fun escrow_pays_the_seller_when_the_buyer_completes() {
    let mut scenario = test_scenario::begin(SELLER);
    {
        // Transaction 1 : le vendeur bloque 10 000 MIST dans un sequestre partage.
        let ctx = test_scenario::ctx(&mut scenario);
        let payment = coin::mint_for_testing<SUI>(10_000, ctx);
        escrow::create(SELLER, BUYER, payment, ctx);
    };
    // Transaction 2 : l'acheteur conclut ; le vendeur recoit exactement le montant bloque.
    scenario.next_tx(BUYER);
    {
        let escrow = scenario.take_shared<Escrow>();
        assert!(escrow::amount(&escrow) == 10_000, EUnexpected);
        escrow::complete(escrow, test_scenario::ctx(&mut scenario));
    };
    scenario.next_tx(SELLER);
    {
        let coin = scenario.take_from_sender<Coin<SUI>>();
        assert!(coin::value(&coin) == 10_000, EUnexpected);
        scenario.return_to_sender(coin);
    };
    scenario.end();
}

#[test]
fun escrow_cancel_returns_the_payment_to_the_seller() {
    let mut scenario = test_scenario::begin(SELLER);
    {
        let ctx = test_scenario::ctx(&mut scenario);
        let payment = coin::mint_for_testing<SUI>(10_000, ctx);
        escrow::create(SELLER, BUYER, payment, ctx);
    };
    scenario.next_tx(SELLER);
    {
        let escrow = scenario.take_shared<Escrow>();
        escrow::cancel(escrow, test_scenario::ctx(&mut scenario));
    };
    scenario.next_tx(SELLER);
    {
        let coin = scenario.take_from_sender<Coin<SUI>>();
        assert!(coin::value(&coin) == 10_000, EUnexpected);
        scenario.return_to_sender(coin);
    };
    scenario.end();
}

/// Témoin négatif : un tiers qui n'est ni l'acheteur ni le vendeur ne peut pas conclure.
#[test, expected_failure(abort_code = ::sc21_sui::escrow::ENotBuyer)]
fun escrow_refuses_a_third_party() {
    let mut scenario = test_scenario::begin(SELLER);
    {
        let ctx = test_scenario::ctx(&mut scenario);
        let payment = coin::mint_for_testing<SUI>(10_000, ctx);
        escrow::create(SELLER, BUYER, payment, ctx);
    };
    scenario.next_tx(@0xD);
    {
        let escrow = scenario.take_shared<Escrow>();
        escrow::complete(escrow, test_scenario::ctx(&mut scenario));
    };
    scenario.end();
}
