/// Violation : un objet recu et jamais consomme, ni transferni ni detruit.
module sc21_sui_violations::leaked_object;

public struct Badge has key {
    id: UID,
}

public fun forget(badge: Badge) {}
