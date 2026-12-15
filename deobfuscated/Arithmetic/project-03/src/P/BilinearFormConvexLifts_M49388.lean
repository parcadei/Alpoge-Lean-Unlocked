module

public import P.FiltrationBreakpoints_M71507
import P.IndicatorTransformAtSix_M02152

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j} [W.IsDense]

private theorem window_indicator_mul_self (μ : ℝ) : (window_indicator η l μ * window_indicator η l μ : ℝ) = window_indicator η l μ := by
  by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
private theorem integral_square_le_scaled_measure (D : CommonMeasureFamily W) (h : HomogeneousEliminationData p η l) :
    ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p ≤ (η * l / 2) ^ 2 * det_scaled_evaluations_eq_smul η := by
  have m := D.fundamental_measure_spec
  rw [D.measure_eq_real_line (by have := h.meromorphic_data; omega)] at m
  have := m.1
  rw [← h.window_indicator_moments.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((window_indicator_measurable_bounded_1 η l).integrable_comp_measurable m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.degree_bound_le_smul_window μ
  by_cases hμ : μ ∈ exists_group_factorization η l
  · simpa [window_indicator, hμ, sq] using mul_self_le_mul_self (exists_bounded_degree_map η l μ).2 le
  · simp [window_indicator, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {G' q x : ReductionCompatible W (j + 1)}
include h hG
theorem lift_convex_combination (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • window_indicator η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.lift_smul_up h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem bilinear_form_convex_lifts (hG' : O.Lift 1 (window_indicator η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * det_scaled_evaluations_eq_smul η := by
  have prod : ∀ μ, ((α • window_indicator η l) μ * (α' • window_indicator η l) μ : ℝ) = α * α' * window_indicator η l μ := fun μ => by
    rw [← window_indicator_mul_self μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(lift_convex_combination h hG hG' hα).independent_sum_matrix_estimate h hG (lift_convex_combination h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.window_indicator_moments.1]
  push_cast
  ring
theorem uniformization_norm_le (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : siegel_uniformization_1 E) :
    isi_100 (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.exists_square_decomposition_of_quartic]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.abs_entry_list_prod_le.1, h.eta_pos]
  have w₁ : det_scaled_evaluations_eq_smul η ≤ 1 := by linarith [h.abs_entry_list_prod_le.2.1, h.eta_lt_quarter]
  have R : (RationalSymplecticTransport η l * RationalSymplecticTransport η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (RationalSymplecticTransport η l).2 (by rw [PrimeIndexedMeasures.transport_scale_eq h]; nlinarith [h.eta_lt_quarter])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.eta_pos; positivity) (by nlinarith [h.eta_lt_quarter]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← pairing_self_eq_norm_sq, hq.independent_sum_matrix_estimate h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((integral_square_le_scaled_measure D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem exists_indicator_lift_1 (hG' : O.Lift 1 (window_indicator η l) G') (hx : x = reduction_compatible_succ G ∨ x = G') : ∃ S, MeasurableSet S ∧ exists_group_factorization η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.unit_lift h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨exists_group_factorization η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
theorem real_place_mem_polar_cone (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : exists_group_factorization η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    mem_polar_cone_1 (real_place_factor p (projective_residues p) (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    mat_100 W (exists_aeval_compatible_specialization η l) (real_place_factor p (projective_residues p) (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      scaled_pair_sum q (fun E => RationalSymplecticTransport η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.exists_indicator_lift h hG hS hA hx
  refine ⟨by simpa using (hx.residue_measure_average_identity h hG hE _ (PrimeIndexedMeasures.card_residue_set_eq_three h).ge (PrimeIndexedMeasures.six_not_mem_projective_residues h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [scaled_pair_sum, scaled_pair_sum, hq'.plane_interpolation_bound h hG hq .rfl (uniformization_projective_transform hE _).1.exists_level_three_translate]

end Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
