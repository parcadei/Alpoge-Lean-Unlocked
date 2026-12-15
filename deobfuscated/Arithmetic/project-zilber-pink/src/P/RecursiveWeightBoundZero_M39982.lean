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
theorem recursive_weight_bound_zero (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) : X.recursive_weight_bound a u D 0 = 1 := dif_pos rfl
private theorem torus_action_conjugation (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    X.recursive_weight_bound a u D t =
      unit_action_hom ((X.padic_value_prime_zpow a).tor p D t)⁻¹ * X.a (update_index_pair a u) * unit_action_hom ((X.padic_value_prime_zpow a).tor p D t) := by
  rw [recursive_weight_bound, dif_neg t.ne_zero, Units.mk0_val]
theorem recursive_weight_zero (a D : ℕ) (t : padic_matrix_set_transform p) : X.recursive_weight_bound a 0 D t = 1 := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [recursive_weight_bound_zero, torus_action_conjugation, update_index_pair_identity]
theorem recursive_weight_add (a : ℕ) (u u' : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) :
    X.recursive_weight_bound a (u + u') D t = X.recursive_weight_bound a u D t * X.recursive_weight_bound a u' D t := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [recursive_weight_bound_zero, torus_action_conjugation, update_index_pair_add]
  group
theorem torus_recursive_weight_mul (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (r : (padic_matrix_set_transform p)ˣ) (t : padic_matrix_set_transform p) :
    unit_action_hom ((X.padic_value_prime_zpow a).tor p D r)⁻¹ * X.recursive_weight_bound a u D t * unit_action_hom ((X.padic_value_prime_zpow a).tor p D r) =
      X.recursive_weight_bound a u D (r * t) := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · simp [recursive_weight_bound_zero]
  rw [← Units.val_mul, mul_comm r t, torus_action_conjugation, torus_action_conjugation]
  simp only [map_mul, mul_inv_rev, map_inv]
  group
private theorem torsion_update_identity (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N)
    (hN : finsupp_integer_weight_compatibility (Finsupp.single a 1) N) :
    X.recursive_weight_bound a u D t • X.ζ N = unit_action_hom ((X.padic_value_prime_zpow a).tor p D t)⁻¹ • X.ζ (aeval_preserves_congruence (update_index_pair a u) N) := by
  rw [torus_action_conjugation, mul_smul, mul_smul, ResidueCoordinateRatios.torus_unit_fixes (n := X.padic_value_prime_zpow a) (X.weighted_matrix_condition_of_integer_weight h hN),
    X.smul_zeta_eq _ h]
theorem weight_action_fixes_zeta (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : padic_matrix_set_transform p) {N : WeightedIrreducibilityBounds p m} (h : weighted_bound_condition N)
    (hN : N ≤ hyp 1 a) : X.recursive_weight_bound a u D t • X.ζ N = X.ζ N := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · rw [recursive_weight_bound_zero, one_smul]
  have k := ResidueCoordinateRatios.single_satisfies_weight_bound hN
  rw [X.torsion_update_identity a u D t h k, ResidueCoordinateRatios.updated_index_fixed_of_le _ hN,
    ResidueCoordinateRatios.inverse_torus_action_fixed (n := X.padic_value_prime_zpow a) (X.weighted_matrix_condition_of_integer_weight h k)]

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem normalized_ratio_eq_restriction (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    X.recursive_weight_bound a (lie_preservation_equations b) D t • X.ζ (normalized_coordinate_ratio i a b 0) = X.restrict_transformed_coordinates i a b 1 D t ∧
      (X.recursive_weight_bound a (lie_preservation_equations b) D t)⁻¹ • X.ζ (normalized_coordinate_ratio i a b 0) = X.restrict_transformed_coordinates i a b (-1) D t := by
  have e := X.recursive_weight_add a (lie_preservation_equations b) (-lie_preservation_equations b) D t
  rw [add_neg_cancel, recursive_weight_zero, eq_comm, mul_eq_one_iff_inv_eq] at e
  have f := ResidueCoordinateRatios.normalized_ratio_translate (i := i) h (0 : ZMod (p ^ (m + 1)))
  have g := fun u => X.torsion_update_identity a u D t (.inl (ResidueCoordinateRatios.normalized_coordinate_ratio_fg i a b 0)) (ResidueCoordinateRatios.normalized_ratio_zero_weight _)
  rw [e, g, g, ← neg_one_smul (ZMod (p ^ (m + 1))), f, ← one_smul (ZMod (p ^ (m + 1))) (lie_preservation_equations b), f,
    zero_add, zero_add]
  exact ⟨rfl, rfl⟩
private theorem restriction_torus_smul (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (padic_matrix_set_transform p)ˣ) :
    X.restrict_transformed_coordinates i a b s D (t * r) = unit_action_hom ((X.padic_value_prime_zpow a).tor p D r)⁻¹ • X.restrict_transformed_coordinates i a b s D t := by
  simp only [restrict_transformed_coordinates, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem normalized_ratio_weighted_support {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.weighted_support_condition (Finsupp.single a 1) (normalized_coordinate_ratio i a b s) :=
  ResidueCoordinateRatios.normalized_ratio_weighted_support X h hs
private theorem normalized_ratio_scalar_action (s t r : ι → (padic_matrix_set_transform p)ˣ) (hr : ∀ x, (s x : padic_matrix_set_transform p) + t x = r x) :
    con_103 p (fun D x => ((X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹ * X.recursive_weight_bound a (lie_preservation_equations b) D (r x) *
      (X.recursive_weight_bound a (lie_preservation_equations b) D (s x))⁻¹) • X.ζ (normalized_coordinate_ratio i a b 0)) fun _ _ => X.ζ (normalized_coordinate_ratio i a b 0) := by
  refine (con_103.ideal_morphism_transport fun D x => ?_).trans (((con_103.comp (ResidueCoordinateRatios.prime_measure_condition_of_ne X hi h)
    fun _ x => ⟨(s x * (r x)⁻¹, t x * (r x)⁻¹), by simp [← add_mul, hr]⟩).smul fun D x =>
      (X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹ * unit_action_hom ((X.padic_value_prime_zpow a).tor p D (r x))⁻¹).trans
    (con_103.ideal_morphism_transport fun D x => ?_))
  · have e := X.restriction_torus_smul (i := i) (a := a) (b := b) (-1) D (r x) (s x * (r x)⁻¹)
    rw [inv_mul_cancel_right] at e
    rw [mul_smul, mul_smul, (X.normalized_ratio_eq_restriction h D (s x)).2, e, X.torus_action_conjugation a _ D (r x)]
    simp only [map_inv, mul_smul, smul_inv_smul]
  · dsimp only
    rw [mul_smul, ← X.restriction_torus_smul, inv_mul_cancel_right, ← (X.normalized_ratio_eq_restriction h D (t x)).1, inv_smul_smul]
theorem normalized_ratio_constant_action (s t : ι → padic_matrix_set_transform p) (hst : ∀ x, s x + t x ≠ 0) :
    con_103 p (fun D x => ((X.recursive_weight_bound a (lie_preservation_equations b) D (t x))⁻¹ * X.recursive_weight_bound a (lie_preservation_equations b) D (s x + t x) *
      (X.recursive_weight_bound a (lie_preservation_equations b) D (s x))⁻¹) • X.ζ (normalized_coordinate_ratio i a b 0)) fun _ _ => X.ζ (normalized_coordinate_ratio i a b 0) := by
  refine con_103.comparison_of_reindex_on_support (fun x => s x = 0 ∨ t x = 0) fun j => ?_
  by_cases hj : j
  · exact con_103.ideal_morphism_transport fun D x => by obtain e | e := x.2.mpr hj <;> simp [e, recursive_weight_bound_zero]
  have n (x : {x // (s x = 0 ∨ t x = 0) = j}) := not_or.1 (hj ∘ x.2.mp)
  exact X.normalized_ratio_scalar_action hi h (ι := {x // _ = j}) (fun x => .mk0 (s x) (n x).1)
    (fun x => .mk0 (t x) (n x).2) (fun x => .mk0 (s x + t x) (hst x)) fun _ => rfl
end EquivariantPrimeFamily

end Ari_102.Pri_101
