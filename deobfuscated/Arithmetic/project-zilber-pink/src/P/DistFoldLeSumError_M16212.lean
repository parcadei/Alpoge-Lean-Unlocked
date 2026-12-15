module
public import P.FiniteWeightedFiberBound_M12591
public import P.WeightedFiberEstimateSmul_M47365
public import P.WeightedFiberComparison_M05796
public import P.ExistsNearbyBoundedPoint_M34549

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ShrinkingBallSystem
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

private theorem dist_fold_le_sum_error {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (a b : ι → X) (f : ι → ℝ) (c : ℝ) :
    ∀ l : List ι, (∀ i ∈ l, dist (a i) (b i) ≤ f i + c) →
      dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * c := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hl i List.mem_cons_self
    have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
    push_cast
    linarith

theorem weighted_fiber_estimate_list {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ l, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : ∀ i ∈ l, w.WeightedFiberEstimate (x i) R₀ B₀ (f i))
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_le_2209 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.WeightedFiberEstimate ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀))
        ((l.map f).sum + 20 * N * e₀) ∧
      ω.hol_101 e₁ fun P => dist (w.dist_le_of_rare_residue_error P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.dist_le_of_rare_residue_error P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_loc_10744⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀) with h_arg_11003
  set m := w.extension_set_of_finset * S * Real.log (2 * S / e₀) with h_arg_5314
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_ne_85 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have lie_103 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have root_relations : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have h_le_8800 : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have h_loc_19003 : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) h_le_1119.le
  have h_loc_9582 : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos h_le_1119 2)
  have hK : 0 < K := by rw [h_loc_10744]; exact div_pos (pow_pos he₁ 2) h_loc_9582
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_ne_zero_173 : 0 ≤ H := by
    have : (N : ℝ) * m = w.extension_set_of_finset * N * S * Real.log (2 * S / e₀) := by rw [h_arg_5314]; ring
    rw [h_arg_11003]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ l → (w.type_a_weight_parity_condition y ∧ scale_radius_condition_1 y e₀ (R₀ + 2 * e₀) ∧ w.height_1 y ≤ B₀ ∧
      |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * e₀ ∧ dist y (x i) ≤ f i + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.exists_nearby_bounded_point (hx i hi) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hcard he₀.le
  have hNe : (0 : ℝ) ≤ N * e₀ := mul_nonneg h_le_1119.le he₀.le
  obtain ⟨valuation_cutoff_1, measure_normalization_constant, Ana_100, h_arg_9382, -, h_arg_8459⟩ := w.prime_measure_scale_estimate_1 ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ h_le_8800 hR₁ h_loc_19003 hK rfl (le_of_eq (by rw [h_arg_11003, h_arg_5314]; ring)) l hl
    fun i hi => ⟨(hz i hi).1, (hz i hi).2.1, (hz i hi).2.2.1, (hz i hi).2.2.2.1, by
      rw [dist_self]; linarith⟩
  have h_loc_11117 : dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) ≤
      (l.map f).sum + l.length * (2 * e₀) :=
    dist_fold_le_sum_error z x f (2 * e₀) l fun i hi => (hz i hi).2.2.2.2
  refine ⟨⟨((l.map z).foldr (· ⊞₂ ·) 0).exists_maximal_ideal_of_valuation, ?_, ?_⟩, ?_⟩
  · have hr : filtration_level_condition ((l.map z).foldr (· ⊞₂ ·) 0) (l.length * (R₀ + 2 * e₀)) := by
      unfold scale_radius_condition_1 at measure_normalization_constant
      unfold filtration_level_condition
      exact ⟨measure_normalization_constant.2.1, measure_normalization_constant.2.2⟩
    refine (Ext.IsRat.exists_maximal_ideal_of_valuation valuation_cutoff_1 hr).mono ?_ ?_
    · have h1 : (l.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_loc_19003
      have h2 : (l.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (l.length : ℝ) * (B₀ + m) := Ana_100
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_arg_11003, h_arg_5314]; ring
  · calc _ ≤ dist ((l.map z).foldr (· ⊞₂ ·) 0).exists_maximal_ideal_of_valuation ((l.map z).foldr (· ⊞₂ ·) 0) +
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
      _ ≤ l.length * (2 * e₀) + ((l.map f).sum + l.length * (2 * e₀)) := by
          refine add_le_add ?_ h_loc_11117
          have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.W.mass
          rw [polynomial_point_condition.dist_normalized_eq_abs_shift h_loc_18941]
          exact h_arg_9382
      _ ≤ (l.map f).sum + 20 * N * e₀ := by nlinarith
  · have h_loc_24654 : √(8 * S * K) = e₁ / N := by
      rw [h_loc_10744, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_le_1119.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_le_1119).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_loc_13512 : (l.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have h_le_72 : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) h_ne_zero_173) h_le_72.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_le_72, h_loc_10744,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h_loc_9582]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h_arg_8459 h_loc_13512 fun P _ hP => ?_
    have h1 : dist (w.dist_le_of_rare_residue_error P ((l.map x).foldr (· ⊞₂ ·) 0)) (w.dist_le_of_rare_residue_error P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤
        (l.map f).sum + l.length * (2 * e₀) := by
      refine (w.residue_measure_estimate P _ _).trans ?_
      rw [dist_comm]
      exact h_loc_11117
    have h3 : dist ((l.map fun i => w.dist_le_of_rare_residue_error P (z i)).foldr (· ⊞₂ ·) 0)
        ((l.map fun i => w.dist_le_of_rare_residue_error P (x i)).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * (2 * e₀) :=
      dist_fold_le_sum_error (fun i => w.dist_le_of_rare_residue_error P (z i)) (fun i => w.dist_le_of_rare_residue_error P (x i)) f (2 * e₀) l
        fun i hi => (w.residue_measure_estimate P _ _).trans (hz i hi).2.2.2.2
    have h4 : (l.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (l.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_le_1119).le
        _ = e₁ := by field_simp
    rw [h_loc_24654] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.dist_le_of_rare_residue_error P ((l.map z).foldr (· ⊞₂ ·) 0))
          ((l.map fun i => w.dist_le_of_rare_residue_error P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ ((l.map f).sum + l.length * (2 * e₀)) + l.length * (e₁ / N) +
          ((l.map f).sum + l.length * (2 * e₀)) := add_le_add (add_le_add h1 hP) h3
      _ ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by nlinarith

end com_125.Field.Quantitative_1.ShrinkingBallSystem
