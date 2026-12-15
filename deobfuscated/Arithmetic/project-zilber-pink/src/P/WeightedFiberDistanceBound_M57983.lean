module
public import P.ExistsUniformWeightPowerBound_M38826
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.BinEntropyLeThreeSqrt_M59847
public import P.ConeOfNonnegativeFamily_M90789
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.cone_valuation_distance_bound (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    0 ≤ matrix_family_bilinear_form (w.con_100 P n a E) (witt_lift_matrix_condition (w.A.res P) Z) := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h
  · rw [← (w.core P).map_valuation_matrix_of_loc int_109, ((w.core P).preserves_pairing_and_invariant _ _).1]
    exact com_125.Cone.pairing_increments_nonneg (w.sys P h) ha hE ((bounded_parameter_set_of_loc int_109).parameter_condition_of_local int_109)
  · simp

theorem FlatUltrafilterModel.InvariantPairApproximation.exists_prime_power_lift {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q}
    (hX : siegel_uniformization_1 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_1963 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_loc_19448 _
  have height_bound_scaled_monomial := J.hat
  have hτ := sc.tau_pos
  rw [div_le_iff₀ hq]
  have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
  push_cast at h_mem_1963 ⊢
  nlinarith

theorem FlatUltrafilterModel.weighted_fiber_distance_bound {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.WeightedFiberEstimate x R B e)
    (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : indexed_polynomial_family_parameter_condition) (h : ω.hol_101 ε fun P => dist (w.A.map_105 P x) (w.A.map_105 P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (isi_100 x ^ 2 + isi_100 x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ matrix_family_bilinear_form x x' := by
  have hd := w.weighted_fiber_comparison hx hx' hδ hS hS' hK ω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (isi_100 x ^ 2 + isi_100 x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem FlatUltrafilterModel.InvariantPairApproximation.residue_dist_small_exception {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    sc.ω.hol_101 sc.e fun P => dist (w.A.map_105 P (J.Y X)) (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) ≤
      sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.hol_101 sc.e _ := J.names X hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ hN le_rfl ?_
  intro P hP hQ
  obtain ⟨E, hE⟩ := J.exists_prime_power_lift w hX hP
  have h1 := hQ E hE
  rw [residue_map_valuation_matrix P int_109]
  have hpos := w.cone_valuation_distance_bound P J.concatenate_intervals hE.eventually_norm_sub_fderiv_le_second_variable int_109
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition (w.A.res P) Z) ^ 2 = H Z := local_value_sq_eq int_109
  have hr : isi_100 (w.A.map_105 P (J.Y X)) = isi_100 (J.Y X) := DenseRationalPlaceSystem.integrality_test_map_residue P _
  have hnc : isi_100 (w.con_100 P sc.n a E) ≤ isi_100 (J.Y X) + sc.e := by
    have h_loc_16003 := dist_triangle (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) 0
    have h_loc_21736 : dist (w.con_100 P sc.n a E) (w.A.map_105 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : isi_100 (w.con_100 P sc.n a E) = dist (w.con_100 P sc.n a E) 0 := rfl
    have hr0 : isi_100 (w.A.map_105 P (J.Y X)) = dist (w.A.map_105 P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist (w.con_100 P sc.n a E) (witt_lift_matrix_condition (w.A.res P) Z) ≤ √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_symm_integral]
    have h0 := matrix_norm_nonneg (w.con_100 P sc.n a E)
    nlinarith
  calc dist (w.A.map_105 P (J.Y X)) (witt_lift_matrix_condition (w.A.res P) Z)
      ≤ dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) + dist (w.con_100 P sc.n a E) (witt_lift_matrix_condition (w.A.res P) Z) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end com_125
