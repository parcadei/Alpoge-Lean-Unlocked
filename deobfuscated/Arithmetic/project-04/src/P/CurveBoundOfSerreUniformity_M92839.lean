module
public import P.FinitePlaceOrderMulOfNeZero_M81056
public import P.ScalarGaloisActionOnTorsion_M30311
public import P.LocalModelAtPrimeOfIntegralJ_M61059
public import P.PrimeLeRamificationBound_M91116
public import P.PrincipalNatIdealNorm_M73806

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem curve_bound_of_serre_uniformity (h_loc_17789 : torsion_basis_product_formula) : prime_bound_of_scalar_torsion_action := by
  intro F _ _ W p v hΔ hp h_loc_17970 hj aev_102
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with five_le_prime_1 | five_le_prime_1
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := aev_102
  obtain ⟨ρ, hρ, hsum⟩ := scalar_torsion_action_uniform_bound h_loc_17789 W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, h_loc_24651, eL, h_loc_9714, is_unit_of_matrix_base_change, hme_113, hsL⟩ :=
    scalar_galois_action_on_torsion F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have h_loc_15828 : h_loc_24651 ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, h_loc_9714, hu, AlgHom.commutes]
  have h_loc_14869 : ∀ c, algebraMap F L (ρ c) = torsion_point_invariant (W.baseChange L) p (eL (projective_representative_1 p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← is_unit_of_matrix_base_change, weierstrass_reduction_condition_holds_5 F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    local_model_at_prime_of_integral_j W hΔ p five_le_prime_1 v h_loc_17970 hj h_loc_24651 h_loc_15828 eL hme_113 hsL ρ h_loc_14869 (hsum v)
  have h_loc_19667 := prime_le_ramification_bound hD
  have h_loc_11950 := (finite_place_order_prime_bounds v hp h_loc_17970).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end Corollaries_1
