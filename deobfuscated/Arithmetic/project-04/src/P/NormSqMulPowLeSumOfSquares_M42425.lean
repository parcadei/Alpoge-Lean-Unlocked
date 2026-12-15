import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
import P.CoordinateDerivativeOfSimpleRoot_M41350
set_option autoImplicit false
open MvPolynomial E291425 FieldCoordinates_2
noncomputable section

namespace IntegralPolynomialRelations_3.K
namespace number_field_valuation_product_condition_1
variable {g : ℕ} {c : base_field}
theorem normalized_weights_of_eigenvector (h : PolynomialMethods.is_dependent_over_set g c) : NormalizedWeightCoordinates (g + 2) c :=
  NumberFieldExtensions_1.normalized_coordinates_of_size_bounds (h.imp fun _ a => ⟨a.1, a.2.1, fun i => by have := a.2.2.1 i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, a.2.2.2⟩)
theorem dependent_of_injective_map (h : NormalizedWeightCoordinates g c) : PolynomialMethods.is_dependent_over_set (U 1 g) c := by
  obtain ⟨p, a, b, l, e⟩ := NumberFieldExtensions_1.annihilator_iff_exists_polynomial.1 h
  have u : 2 ^ g ≤ U 1 g := ((PolynomialMethods.estimate_le_of_index_le.exists_adjoin_generator_smul_sq le_rfl).trans (ack_le_ack (by omega) le_rfl : ack 4 g ≤ ack 6 g)).trans (polynomial_method_bound (k := 1) (zero_iterate_apply g).ge)
  refine ⟨p, a, b.trans (le_upper_bound 1 g), fun i => ?_, e⟩
  have : (p.coeff i).natAbs ≤ NumberFieldExtensions_1.exists_quartic_decomposition p := by
    by_cases m : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (l.trans u)
theorem norm_sq_mul_pow_le_sum_of_squares (g : ℕ) : ack 4 (g + 18) + 2 ≤ U 2 g := by
  have := ack_strictMono_right 4 (show g + 18 < g + 19 by omega)
  have := ack_strictMono_right 4 (show g + 19 < g + 20 by omega)
  have : ack 4 (g + 20) ≤ U 2 g := (ack_le_ack (by omega) (le_trans (by omega) (add_le_succ_growth 0 g)) : ack 4 (g + 20) ≤ ack 6 (U 1 g)).trans
    (polynomial_method_bound (k := 1) (c := 1) le_rfl)
  omega
end number_field_valuation_product_condition_1
open number_field_valuation_product_condition_1
theorem valuation_product_formula_2 : number_field_valuation_product_condition_1 := fun K σ _ _ _ _ _ g _ _ => by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  have b := add_le_succ_growth 0 g
  have u : U 1 (g + 1) ≤ U 2 g := period_block_projection (b := 0 + 1) (by omega)
  refine ⟨PolynomialMethods.estimate_le_of_index_le.automorphic_norm_of_valuation (T := automorphic_norm_identity_1 K) (fun _ => PolynomialMethods.estimate_le_of_index_le.anticommutation_partner_unique) fun _ _ => PolynomialMethods.estimate_le_of_index_le.core_equality,
    PolynomialMethods.estimate_le_of_index_le.automorphic_norm_of_valuation (T := automorphic_norm_identity K) (fun w : {O : ValuationSubring K // O ≠ ⊤} => PolynomialMethods.NormalizedMultiplicativeWeight.partial_derivative_relations (v := w.1.valuation))
      fun w w' : {O : ValuationSubring K // O ≠ ⊤} => PolynomialMethods.NormalizedMultiplicativeWeight.exists_quartic_duplication_matrix (PolynomialMethods.NormalizedMultiplicativeWeight.mul_le_small_rpow w.2) (PolynomialMethods.NormalizedMultiplicativeWeight.mul_le_small_rpow w'.2),
    fun _ => PolynomialMethods.estimate_le_of_index_le.automorphic_norm_of_local_units (T := automorphic_norm_identity_1 K) (fun _ => PolynomialMethods.estimate_le_of_index_le.anticommutation_partner_unique) (fun _ _ => PolynomialMethods.estimate_le_of_index_le.core_equality) fun _ => one_of_field_equality, fun c h => ?_,
    fun c h => dependent_map.2 (dependent_of_injective_map h), fun S => ⟨fun h _ z _ z' e => h z z' fun P p => ?_, fun h z z' e => h () z () z' fun P Q p q => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := coordinate_derivative_of_simple_root (k := base_field) h
    exact ⟨c, normalized_weights_of_eigenvector (dependent_map.1 h), rfl⟩
  · have t : ∀ P : MvPolynomial σ base_field, ZeroFreePolydisc (g + 1) P → PolynomialMethods.ZeroFreePolydisc (U 2 g) (map (algebraMap base_field K) (rename (co K σ).symm P)) := fun P p =>
      have p := p.exists_polynomial_lift_with_support (by omega) (co K σ).symm.injective
      zero_free_polydisc_of_coeff_dependent.2 ⟨p.1.trans ((le_upper_bound 1 _).trans u), fun m => PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 (dependent_of_injective_map (p.2 m)) u⟩
    have : PolynomialMethods.ev z _ = PolynomialMethods.ev z _ ↔ PolynomialMethods.ev z' _ = PolynomialMethods.ev z' _ := e _ _ (t P (p.mono g.le_succ)) (t 0 (lattice_sum_last_coordinate (by omega)))
    rw [eval_frobenius_scaling, eval_frobenius_scaling, eval_frobenius_scaling, eval_frobenius_scaling] at this
    simpa [rename_rename] using this
  · have s := zero_free_polydisc_sub p q
    obtain ⟨D, d⟩ := bounded_generated_family_transfer (k := base_field) s
    rw [← d, zero_free_polydisc_of_coeff_dependent] at s
    have := norm_sq_mul_pow_le_sum_of_squares g
    have := e _ (ZeroFreePolydisc.exists_polynomial_lift_with_support (P := D) ⟨s.1.trans (by omega), fun m => (normalized_weights_of_eigenvector (s.2 m)).mono this⟩ (by omega) (co K σ).injective)
    rw [← eval_frobenius_scaling, ← eval_frobenius_scaling, d, PolynomialMethods.ev, PolynomialMethods.ev, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
    exact this
end IntegralPolynomialRelations_3.K
