/// Violation : transfer public d'un objet qui n'a pas `store`.
module sc21_sui_violations::public_transfer_without_store;

public struct Badge has key {
    id: UID,
}

public fun send(badge: Badge, recipient: address) {
    transfer::public_transfer(badge, recipient);
}
