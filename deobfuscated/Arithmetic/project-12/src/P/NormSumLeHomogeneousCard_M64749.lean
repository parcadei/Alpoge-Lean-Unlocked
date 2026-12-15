module

public import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace MeasureDifferentiation
open MetricCone Mri_100
variable {L : Type*} [CompleteValuedLattice L]

structure LowerSemicontinuousError (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  eventually_rank_ge : @LowerSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _ ε

def norm_sum_le_homogeneous_card (ε : L → ℝ≥0∞) (x : Mri_100 L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem lintegral_eq_sum_interval_integrals {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

theorem exists_shift_lintegral_round_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have eq_zero_of_grid_vanishing : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [lintegral_eq_sum_interval_integrals hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have mea_102 : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (mea_102 k).aemeasurable, lintegral_eq_sum_interval_integrals hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have compact_chart_density_gluing : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (compact_chart_density_gluing ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum mea_102).aemeasurable
  rw [setLAverage_eq, mean, compact_chart_density_gluing, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (eq_zero_of_grid_vanishing θ).trans_le hθ⟩

namespace LowerSemicontinuousError
variable (h : LowerSemicontinuousError ε)
include h

theorem le_liminf_of_relative_convergence {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => Con_101.is_term_conditional_prod (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := Con_101.measure_metric (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.eventually_rank_ge T c hc)).mono fun _ => le_of_lt)

theorem measurable_fiber_tsum (x : Mri_100 L) : Measurable fun a => ε (x.step a) := by
  let _ := Con_101.measure_metric (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => val_mono (x.anti e)
  refine h.eventually_rank_ge.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = Con_101.is_term_conditional_prod _ _
  rcases le_total a b with e | e
  · rw [Con_101.relative_value_eq_sub_of_le (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem lower_semicontinuous_filtration_bound : LowerSemicontinuous (norm_sum_le_homogeneous_card ε : Mri_100 L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := exists_subsequence_step_tendsto_zero lim
  calc norm_sum_le_homogeneous_card ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.le_liminf_of_relative_convergence ha)
    _ ≤ liminf (fun n => norm_sum_le_homogeneous_card ε (x (k n))) atTop := lintegral_liminf_le fun n => h.measurable_fiber_tsum _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem norm_projection_le_1 (A : ℝ≥0) (x : Mri_100 L) : norm_sum_le_homogeneous_card ε (prime_weight_bound_of_uniform_estimate A x) ≤ norm_sum_le_homogeneous_card ε x := lintegral_mono fun a => by
  simp only [truncated_filtration_step]
  split_ifs <;> simp [h.bot, h.top]

theorem exists_finite_exceptional_specializations (x : Mri_100 L) {η : ℝ} (hη : 0 < η) :
    ∃ y : Mri_100 L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ norm_sum_le_homogeneous_card ε y ≤ norm_sum_le_homogeneous_card ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_dist_approx_zero x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(paired_integrals_eq_diagonal L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(paired_integrals_eq_diagonal L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := exists_shift_lintegral_round_le (h.measurable_fiber_tsum x) hδ
  refine ⟨(x.modular_transition _ θ hδ).prime_weight_bound_of_uniform_estimate n, finite_step_range x θ hδ n, fun a => ?_, ?_, (h.norm_projection_le_1 _ _).trans hθ⟩
  · rw [truncated_filtration_step]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.prime_weight_bound_of_uniform_estimate n) ((x.modular_transition _ θ hδ).prime_weight_bound_of_uniform_estimate n)
  have h₂ := (lipschitz_scaled_projection (L := L) n).dist_le_mul x (x.modular_transition _ θ hδ)
  have h₃ := dist_discretization_le (θ := θ) hδ x
  have h₄ : η / 2 / (√(paired_integrals_eq_diagonal L) + 1) * √(paired_integrals_eq_diagonal L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end LowerSemicontinuousError
end MeasureDifferentiation
end Ari_102
