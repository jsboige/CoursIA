/// Violation : une boite transferable publiquement qui emporterait une capacite non transferable.
module sc21_sui_violations::storable_cap_box;

public struct AdminCap has key {
    id: UID,
}

public struct CapBox has store {
    cap: AdminCap,
}
