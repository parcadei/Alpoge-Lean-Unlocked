module
public import P.LocalRepresentationCondition_M94832

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1

theorem weierstrass_bound_of_local_estimates (h_loc_23654 : weierstrass_extension_condition) (h_loc_1568 : weierstrass_descent_condition_1)
    (h_loc_1386 : elliptic_coordinate_condition) : j_height_and_discriminant_order_condition :=
  fun F _ _ W p hΔ hp h_le_7115 hN =>
    ⟨h_loc_1568 F (jInv_1 W) p hp (h_loc_23654 F W p hΔ hp h_le_7115 hN), h_loc_1386 F W p hΔ hp h_le_7115 hN⟩

end w_arith.Variants_1.is_surjective_mod_prime
