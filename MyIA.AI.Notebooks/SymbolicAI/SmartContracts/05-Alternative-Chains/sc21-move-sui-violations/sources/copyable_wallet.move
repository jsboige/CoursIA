/// Violation : un portefeuille copiable dupliquerait les pieces qu'il contient.
module sc21_sui_violations::copyable_wallet;

use sui::coin::Coin;
use sui::sui::SUI;

public struct Wallet has copy {
    coin: Coin<SUI>,
}
