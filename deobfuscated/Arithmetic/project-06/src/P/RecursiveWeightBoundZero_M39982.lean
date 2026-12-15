module

public import P.WeightedSupportSingle_M82057
import P.ExistsRescaledParameterBounds_M35835

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

namespace EquivariantPrimeFamily
open Classical in
def recursive_weight_bound (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) : lattice_automorphism_subgroup (Ω.Sub Unit) :=
  if h : t = 0 then 1 else unit_action_hom ((X.padic_value_prime_zpow a).tor p D (Units.mk0 t h))⁻¹ * X.a (update_index_pair a u) *
    unit_action_hom ((X.padic_value_prime_zpow a).tor p D (Units.mk0 t h))
theorem recursive_weight_bound_zero (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) : X.recursive_weight_bound a u D 0 = 1 := dite_eq_left rfl
private theorem torus_action_conjugation (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    X.recursive_weight_bound a u D t = unit_action_hom ((X.padic_value_prime_zpow a).tor p D t)⁻¹ * X.a (update_index_pair a u) * unit_action_hom ((X.padic_value_prime_zpow a).tor p D t) := by
  rw [recursive_weight_bound, dite_eq_right t.ne_zero, Units.mk0_val]
theorem recursive_weight_zero (a D : ℕ) (t : padic_matrix_set_transform p) : X.recursive_weight_bound a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.recursive_weight_bound_zero a 0 D
  · rw [torus_action_conjugation, update_index_pair_identity, map_one, mul_one, map_inv, inv_mul_cancel]
theorem recursive_weight_add (a : ℕ) (u u' : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) :
    X.recursive_weight_bound a (u + u') D t = X.recursive_weight_bound a u D t * X.recursive_weight_bound a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [recursive_weight_bound_zero, mul_one]
  · simp only [torus_action_conjugation, update_index_pair_add, map_mul, map_inv unit_action_hom]
    group
theorem torus_recursive_weight_mul (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (r : (padic_matrix_set_transform p)ˣ) (t : padic_matrix_set_transform p) :
    unit_action_hom ((X.padic_value_prime_zpow a).tor p D r)⁻¹ * X.recursive_weight_bound a u D t * unit_action_hom ((X.padic_value_prime_zpow a).tor p D r) = X.recursive_weight_bound a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, recursive_weight_bound_zero, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [torus_action_conjugation, map_mul, map_inv unit_action_hom]
    group
private theorem torsion_update_identity (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N)
    (hN : finsupp_integer_weight_compatibility (Finsupp.single a 1) N) :
    X.recursive_weight_bound a u D t • X.ζ N = unit_action_hom ((X.padic_value_prime_zpow a).tor p D t)⁻¹ • X.ζ (aeval_preserves_congruence (update_index_pair a u) N) := by
  rw [torus_action_conjugation, mul_smul, mul_smul, ResidueCoordinateRatios.torus_unit_fixes (n := X.padic_value_prime_zpow a) (X.weighted_matrix_condition_of_integer_weight h hN), X.smul_zeta_eq _ h]
theorem weight_action_fixes_zeta (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N) (hN : N ≤ hyp 1 a) :
    X.recursive_weight_bound a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [recursive_weight_bound_zero, one_smul]
  · rw [X.torsion_update_identity a u D t h (ResidueCoordinateRatios.single_satisfies_weight_bound hN), ResidueCoordinateRatios.updated_index_fixed_of_le u hN]
    exact ResidueCoordinateRatios.inverse_torus_action_fixed (X.weighted_matrix_condition_of_integer_weight h (ResidueCoordinateRatios.single_satisfies_weight_bound hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem normalized_ratio_eq_restriction (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) : X.recursive_weight_bound a (lie_preservation_equations b) D t • X.ζ (normalized_coordinate_ratio i a b 0) = X.restrict_transformed_coordinates i a b 1 D t ∧
    (X.recursive_weight_bound a (lie_preservation_equations b) D t)⁻¹ • X.ζ (normalized_coordinate_ratio i a b 0) = X.restrict_transformed_coordinates i a b (-1) D t := by
  have key : ∀ q, X.recursive_weight_bound a (q • lie_preservation_equations b) D t • X.ζ (normalized_coordinate_ratio i a b 0) = X.restrict_transformed_coordinates i a b q D t := fun q => by
    rw [X.torsion_update_identity _ _ _ _ (.inl (ResidueCoordinateRatios.normalized_coordinate_ratio_fg _ _ _ _)) (ResidueCoordinateRatios.normalized_ratio_zero_weight _), ResidueCoordinateRatios.normalized_ratio_translate h, zero_add, restrict_transformed_coordinates]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← recursive_weight_add, add_neg_cancel, recursive_weight_zero]
private theorem restriction_torus_smul (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (padic_matrix_set_transform p)ˣ) :
    X.restrict_transformed_coordinates i a b s D (t * r) = unit_action_hom ((X.padic_value_prime_zpow a).tor p D r)⁻¹ • X.restrict_transformed_coordinates i a b s D t := by
  simp only [restrict_transformed_coordinates, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem normalized_ratio_weighted_support {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.weighted_support_condition (Finsupp.single a 1) (normalized_coordinate_ratio i a b s) := ResidueCoordinateRatios.normalized_ratio_weighted_support X h hs
theorem prime_measure_condition_of_ne : X.restricted_coordinates_congruent_up_to_unit i a b := ResidueCoordinateRatios.prime_measure_condition_of_ne X hi h
private theorem normalized_ratio_scalar_action (s t r : ι → (padic_matrix_set_transform p)ˣ) (hr : ∀ x, (s x : padic_matrix_set_transform p) + t x = r x) :
    con_103 p (fun D x => ((X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹ * X.recursive_weight_bound a (lie_preservation_equations b) D (r x) * (X.recursive_weight_bound a (lie_preservation_equations b) D (s x))⁻¹) •
      X.ζ (normalized_coordinate_ratio i a b 0)) fun _ _ => X.ζ (normalized_coordinate_ratio i a b 0) := by
  have one : ∀ x, ((s x / r x : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) + (t x / r x : (padic_matrix_set_transform p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.prime_measure_condition_of_ne hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r x))⁻¹).smul fun D x => (X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹
  refine (con_103.ideal_morphism_transport fun D x => ?_).trans (base.trans (.ideal_morphism_transport fun D x => ?_))
  · have e := X.restriction_torus_smul (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.normalized_ratio_eq_restriction h D (s x)).2, e, X.torus_action_conjugation a _ D (r x), mul_smul, mul_smul, map_inv unit_action_hom,
      smul_inv_smul]
  · rw [← restriction_torus_smul, div_mul_cancel, ← (X.normalized_ratio_eq_restriction h D (t x)).1, inv_smul_smul]
theorem normalized_ratio_constant_action (s t : ι → padic_matrix_set_transform p) (hst : ∀ x, s x + t x ≠ 0) :
    con_103 p (fun D x => ((X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹ * X.recursive_weight_bound a (lie_preservation_equations b) D (s x + t x) * (X.recursive_weight_bound a (lie_preservation_equations b) D (s x))⁻¹) •
      X.ζ (normalized_coordinate_ratio i a b 0)) fun _ _ => X.ζ (normalized_coordinate_ratio i a b 0) := by
  refine con_103.comparison_of_reindex_on_support (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases blo_104 : J
  · refine .ideal_morphism_transport fun D x => ?_
    rcases x.2.mpr blo_104 with e | e <;> simp [e, recursive_weight_bound_zero]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => blo_104 (x.2.mp e)
    exact X.normalized_ratio_scalar_action hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end EquivariantPrimeFamily

end Ari_102.Pri_101
