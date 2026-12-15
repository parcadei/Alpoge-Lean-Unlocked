module
public import P.InvariantPairApproximation_M30483
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.WeightedFiberComparison_M05796
public import P.WeightedFiberDistanceBound_M57983

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.cone_valuation_distance_bound (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    0 ≤ matrix_family_bilinear_form (w.exists_derivation_over_algebraic_extension.con_100 P n a E) (witt_lift_matrix_condition (w.A.res P) Z) := by
  exact w.exists_derivation_over_algebraic_extension.cone_valuation_distance_bound P ha hE int_109

theorem FlatUltrafilterModel.InvariantPairApproximation.exists_prime_power_lift {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.exists_prime_power_coordinate_pair (J.generated_algebra_of_ideal_bounds hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_1963 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_loc_19448 _
  have height_bound_scaled_monomial := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  rw [div_le_iff₀ hq]
  have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
  push_cast at h_mem_1963 ⊢
  nlinarith

theorem FlatUltrafilterModel.weighted_fiber_distance_bound {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.WeightedFiberEstimate x R B e)
    (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) (h : ω.hol_101 ε fun P => dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.extension_set_of_finset * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (isi_100 x ^ 2 + isi_100 x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ matrix_family_bilinear_form x x' := by
  have hd := w.weighted_fiber_comparison hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (isi_100 x ^ 2 + isi_100 x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem FlatUltrafilterModel.InvariantPairApproximation.residue_dist_small_exception {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    sc.ω.hol_101 sc.e fun P => dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤
      sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.hol_101 sc.e _ := J.names X hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.GermExpressionBound := J.generated_algebra_of_ideal_bounds hP
  obtain ⟨E, hE⟩ := J.exists_prime_power_lift w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.dist_le_of_rare_residue_error P (J.Y X)) c ≤ sc.e ∧ 0 ≤ matrix_family_bilinear_form c (witt_lift_matrix_condition (w.A.res P) Z) :=
    ⟨w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E, hQ E hE, w.cone_valuation_distance_bound P J.concatenate_intervals hE.eventually_norm_sub_fderiv_le_second_variable int_109⟩
  rw [w.residue_error_eq_restriction hSp int_109]
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition (w.A.res P) Z) ^ 2 = H Z := local_value_sq_eq int_109
  have hr : isi_100 (w.dist_le_of_rare_residue_error P (J.Y X)) = isi_100 (J.Y X) := (w.projection_preserves_coordinate_and_size hSp (J.Y X)).2
  have hnc : isi_100 c ≤ isi_100 (J.Y X) + sc.e := by
    have h_loc_16003 := dist_triangle c (w.dist_le_of_rare_residue_error P (J.Y X)) 0
    have h_loc_21736 : dist c (w.dist_le_of_rare_residue_error P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : isi_100 c = dist c 0 := rfl
    have hr0 : isi_100 (w.dist_le_of_rare_residue_error P (J.Y X)) = dist (w.dist_le_of_rare_residue_error P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (witt_lift_matrix_condition (w.A.res P) Z) ≤ √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_symm_integral]
    have h0 := matrix_norm_nonneg c
    nlinarith
  calc dist (w.dist_le_of_rare_residue_error P (J.Y X)) (witt_lift_matrix_condition (w.A.res P) Z)
      ≤ dist (w.dist_le_of_rare_residue_error P (J.Y X)) c + dist c (witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end com_125.Field.Quantitative_1
