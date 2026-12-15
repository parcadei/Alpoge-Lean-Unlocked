module

public import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_comp_selector {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_sub_step {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have mea_102 : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_comp_selector anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne mea_102.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_degree_eq_integral_2 {deg : L → ℝ} {x : Mri_100 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    filtration_degree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, filtration_degree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem BoundedFiltration.integral_step_le {x : Mri_100 L} {R : ℝ} (hR : BoundedFiltration x R) (h_arg_12204 : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (integrable_comp_step_1 hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem tendsto_integral_rescaled_step {ι : Type*} {l : Filter ι} {x : Mri_100 L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.integral_step_le R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section h_arg_8252
variable {L' : Type*} [CompleteValuedLattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (wed_100 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_pairing_sub_indicator (S : L) {y : Mri_100 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f i S)) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y) - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y) l (𝓝 0) := by
  refine (tendsto_integral_rescaled_step hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [map_bot_eq_bot (f i) (wed_100 i), CompleteValuedLattice.val_bot]
  · simp [ht, wed_100]
  · rw [step_pairing_eq_integral, step_pairing_eq_integral, ← integral_sub (integrable_meet_step_sub _ _)
      (integrable_meet_step_sub _ _)]
    simp only [map_filtration_step, wed_100, sub_sub_sub_cancel_right]

private theorem tendsto_pairing_sub {x y : Mri_100 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => matrix_family_bilinear_form (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) x) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y) - matrix_family_bilinear_form x y) l (𝓝 0) := by
  refine (tendsto_integral_rescaled_step hx (fun i S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f i S)) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y) - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_pairing_sub_indicator f wed_100 ht lim S hy).congr fun i => ?_
  · simp [map_bot_eq_bot (f i) (wed_100 i), residual_bot]
  · simp [ht, pairing_top_eq, map_filtration_value]
  · rw [integrable_and_pairing_eq_integral, integrable_and_pairing_eq_integral, ← integral_sub (integrable_centered_weighted_tail _ _) (integrable_centered_weighted_tail _ _)]
    simp only [map_filtration_step, map_filtration_value, sub_sub_sub_cancel_right]

theorem bilinear_form_tendsto (x y : Mri_100 L) :
    Tendsto (fun i => matrix_family_bilinear_form (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) x) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y)) l (𝓝 (matrix_family_bilinear_form x y)) := by
  have witt_matrix_residue_comparison : ∀ i z, isi_100 (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z) = isi_100 z := fun i z => (pairing_le_and_norm_eq _ _ _ z z).2
  have short : ∀ i z z', dist (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (lipschitz_with_one_pullback (f i) (wed_100 i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, has_deriv_at_linear_exp_action⟩ := exists_finite_step_approximation x (ε := ε / 5 / (isi_100 y + 1)) (by have := matrix_norm_nonneg y; positivity)
  obtain ⟨y', -, hy', -, exists_gl_of_dyadic_inverse⟩ := exists_finite_step_approximation y (ε := ε / 5 / (isi_100 x' + 1)) (by have := matrix_norm_nonneg x'; positivity)
  rw [lt_div_iff₀ (by have := matrix_norm_nonneg y; positivity)] at has_deriv_at_linear_exp_action
  rw [lt_div_iff₀ (by have := matrix_norm_nonneg x'; positivity)] at exists_gl_of_dyadic_inverse
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_pairing_sub f wed_100 ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := pairing_sub_profile_bound y x x'
  have h₂ := pairing_sub_profile_bound x' y y'
  have h₃ := (pairing_sub_profile_bound (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (matrix_norm_nonneg _))
  have h₄ := (pairing_sub_profile_bound (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (matrix_norm_nonneg _))
  rw [witt_matrix_residue_comparison] at h₃ h₄
  rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y] at h₁
  rw [matrix_family_pairing_comm (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y), matrix_family_pairing_comm (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end h_arg_8252

end Mri_100
end Ari_102
