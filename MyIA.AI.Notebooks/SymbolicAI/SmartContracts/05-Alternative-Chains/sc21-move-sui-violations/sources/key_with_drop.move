/// Violation : un objet ne peut pas avoir `drop`, sinon son UID se perdrait.
module sc21_sui_violations::key_with_drop;

public struct Badge has key, drop {
    id: UID,
}
