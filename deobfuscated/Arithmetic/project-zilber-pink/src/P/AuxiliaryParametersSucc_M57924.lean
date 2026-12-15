module
public import P.NumberFieldCoordinateConditions_M14197
public import P.AuxiliaryParameterLeQuarter_M40322
public import P.EvalWeightedHomogeneousScale_M70872

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125

namespace RealMeasure_1

theorem next_le_weighted_term {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ weighted_sequence_term γ om i := by
  unfold weighted_sequence_term
  split_ifs with h
  · subst h
    have h1 := hom (Nat.zero_le 1)
    have h2 := le_max_right γ 0
    linarith
  · exact hom (by omega)

theorem adjusted_scale_le_function_bound {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : adjusted_scale_bound e om i ≤ function_adjusted_bound γ e om i := by
  have h := next_le_weighted_term (γ := γ) hom i
  unfold adjusted_scale_bound function_adjusted_bound
  exact max_le_max (by linarith) le_rfl

theorem function_bound_succ_le {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : function_adjusted_bound γ e om (i + 1) ≤ function_adjusted_bound γ e om i := by
  have h1 : weighted_sequence_term γ om (i + 1) = om i := by simp [weighted_sequence_term]
  have h := next_le_weighted_term (γ := γ) hom i
  unfold function_adjusted_bound
  rw [h1]
  exact max_le_max (by linarith) le_rfl

theorem adjusted_scale_succ_le_1 {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : adjusted_scale_bound e om (i + 1) ≤ adjusted_scale_bound e om i := by
  have h := hom (show i ≤ i + 2 by omega)
  unfold adjusted_scale_bound
  exact max_le_max (by linarith) le_rfl

theorem adjusted_function_eq_zero_of_tail {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : function_adjusted_bound γ e om i = 0 := by
  have h1 : weighted_sequence_term γ om i = 0 := by
    have mul_vec_mem_kernel : i ≠ 0 := by omega
    simp only [weighted_sequence_term, mul_vec_mem_kernel, ↓reduceIte]
    exact hz _ (by omega)
  unfold function_adjusted_bound
  rw [h1, hz i (by omega)]
  exact max_eq_right (by linarith)

theorem adjusted_scale_eq_zero_of_tail {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : adjusted_scale_bound e om i = 0 := by
  unfold adjusted_scale_bound
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem adjusted_bound_le {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (analytic_geometry : 0 ≤ C) (i : ℕ) :
    function_adjusted_bound γ e om i ≤ C + 1 := by
  have hp : weighted_sequence_term γ om i ≤ C + 1 := by
    unfold weighted_sequence_term
    split_ifs
    · have h1 := hC 0
      have h2 : max γ 0 ≤ 1 := max_le hγ zero_le_one
      linarith
    · have h1 := hC (i - 1)
      linarith
  have h3 := hC i
  unfold function_adjusted_bound
  exact max_le (by linarith) (by linarith)

theorem adjusted_scale_bound_le {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (analytic_geometry : 0 ≤ C) (i : ℕ) :
    adjusted_scale_bound e om i ≤ C + 1 := by
  have h1 := hC i
  have h2 := hC (i + 1)
  unfold adjusted_scale_bound
  exact max_le (by linarith) (by linarith)

theorem auxiliary_parameters_succ (γ e : ℝ) (N : ℕ) : exists_uniform_auxiliary_parameters γ e (N + 1) = exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem auxiliary_parameters_eventually_zero {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → exists_uniform_auxiliary_parameters γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : exists_uniform_auxiliary_parameters γ e (r + 1) i = 0 := by
  rw [auxiliary_parameters_succ]
  unfold exists_aeval_compatible_specialization
  rw [adjusted_function_eq_zero_of_tail he hz hi, adjusted_scale_eq_zero_of_tail he hz (by omega)]
  norm_num

end RealMeasure_1

theorem coe_auxiliary_weight (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((exists_uniform_auxiliary_parameters γ e N i μ : ℝ≥0) : ℝ) = RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N i :=
  Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)

theorem auxiliary_profile_coe (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) (μ : ℝ) :
    (fun j => ((exists_uniform_auxiliary_parameters γ e N j μ : ℝ≥0) : ℝ)) = RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N := by
  funext j
  exact coe_auxiliary_weight γ e N j μ

theorem adjusted_function_apply (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e N) = fun i μ => (RealMeasure_1.function_adjusted_bound (γ μ) e (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N) i).toNNReal := by
  funext i μ
  show (RealMeasure_1.function_adjusted_bound (γ μ) e (fun j => ((exists_uniform_auxiliary_parameters γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [auxiliary_profile_coe]

theorem adjusted_scale_apply (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e N) = fun i μ => (RealMeasure_1.adjusted_scale_bound e (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N) i).toNNReal := by
  funext i μ
  show (RealMeasure_1.adjusted_scale_bound e (fun j => ((exists_uniform_auxiliary_parameters γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [auxiliary_profile_coe]

theorem adjusted_parameter_bound (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e N) i μ : ℝ≥0) : ℝ) = RealMeasure_1.function_adjusted_bound (γ μ) e (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N) i := by
  rw [adjusted_function_apply]
  exact Real.coe_toNNReal _ (by unfold RealMeasure_1.function_adjusted_bound; exact le_max_right _ _)

theorem adjusted_scale_coe (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e N) i μ : ℝ≥0) : ℝ) = RealMeasure_1.adjusted_scale_bound e (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N) i := by
  rw [adjusted_scale_apply]
  exact Real.coe_toNNReal _ (by unfold RealMeasure_1.adjusted_scale_bound; exact le_max_right _ _)

theorem auxiliary_parameters_succ_eq_average (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e N) i μ + adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e N) i μ) / 2) = exists_uniform_auxiliary_parameters γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, adjusted_parameter_bound, adjusted_scale_coe, coe_auxiliary_weight, RealMeasure_1.auxiliary_parameters_succ]
  simp [RealMeasure_1.exists_aeval_compatible_specialization]

theorem auxiliary_parameter_zero (γ : ℝ → ℝ) (e : ℝ) : exists_uniform_auxiliary_parameters γ e 0 = 0 := by
  funext i μ
  show (0 : ℝ).toNNReal = 0
  simp

theorem adjusted_scale_le_function {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e N) ≤ function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, adjusted_parameter_bound, adjusted_scale_coe]
  exact RealMeasure_1.adjusted_scale_le_function_bound (RealMeasure_1.auxiliary_parameters_antitone he N) i

theorem family_bound_of_vanish {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    nonnegative_function_family_bound n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem measurable_function_adjusted_bound_1 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => RealMeasure_1.function_adjusted_bound (γ μ) e (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N) i := by
  have hr := fun j => RealMeasure_1.measurable_auxiliary_parameter hγ e N j
  by_cases h : i = 0
  · subst h
    simp only [RealMeasure_1.function_adjusted_bound, RealMeasure_1.weighted_sequence_term, ↓reduceIte]
    exact ((((hr 0).add (hγ.max measurable_const)).add (hr 0)).div_const 2 |>.sub_const e).max measurable_const
  · simp only [RealMeasure_1.function_adjusted_bound, RealMeasure_1.weighted_sequence_term, h, ↓reduceIte]
    exact ((((hr (i - 1)).add (hr i)).div_const 2).sub_const e).max measurable_const

theorem measurable_adjusted_scale_bound_1 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => RealMeasure_1.adjusted_scale_bound e (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N) i := by
  have hr := fun j => RealMeasure_1.measurable_auxiliary_parameter hγ e N j
  simp only [RealMeasure_1.adjusted_scale_bound]
  exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const

theorem auxiliary_parameters_eventually_zero_1 {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, exists_uniform_auxiliary_parameters γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e r j = 0 := by
  intro j hj
  rw [← coe_auxiliary_weight, hz j hj μ, NNReal.coe_zero]

theorem adjusted_function_nonnegative {γ : ℝ → ℝ} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, exists_uniform_auxiliary_parameters γ e r i μ = 0) : nonnegative_function_family_bound n (function_adjusted_bound γ e (exists_uniform_auxiliary_parameters γ e r)) := by
  rw [adjusted_function_apply]
  exact family_bound_of_vanish (C := r / 4 + 1) (fun i => measurable_function_adjusted_bound_1 h_le_3720 e r i)
    (fun i μ => RealMeasure_1.adjusted_bound_le (fun j => RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => RealMeasure_1.function_bound_succ_le (RealMeasure_1.auxiliary_parameters_antitone he r) i)
    (fun μ i hi => RealMeasure_1.adjusted_function_eq_zero_of_tail he (auxiliary_parameters_eventually_zero_1 hz μ) (by omega))

theorem adjusted_scale_nonnegative {γ : ℝ → ℝ} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, exists_uniform_auxiliary_parameters γ e r i μ = 0) : nonnegative_function_family_bound n (adjusted_scale_bound e (exists_uniform_auxiliary_parameters γ e r)) := by
  rw [adjusted_scale_apply]
  exact family_bound_of_vanish (C := r / 4 + 1) (fun i => measurable_adjusted_scale_bound_1 h_le_3720 e r i)
    (fun i μ => RealMeasure_1.adjusted_scale_bound_le (fun j => RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) he r j) he (by positivity) i)
    (fun μ i => RealMeasure_1.adjusted_scale_succ_le_1 (RealMeasure_1.auxiliary_parameters_antitone he r) i)
    (fun μ i hi => RealMeasure_1.adjusted_scale_eq_zero_of_tail he (auxiliary_parameters_eventually_zero_1 hz μ) (by omega))

theorem auxiliary_parameters_nonnegative {γ : ℝ → ℝ} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N j = 0) : nonnegative_function_family_bound n (exists_uniform_auxiliary_parameters γ e N) :=
  family_bound_of_vanish (C := N / 4) (fun i => RealMeasure_1.measurable_auxiliary_parameter h_le_3720 e N i)
    (fun i μ => RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) he N i)
    (fun μ i => RealMeasure_1.auxiliary_parameters_antitone he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem auxiliary_parameters_tail_zero {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, exists_uniform_auxiliary_parameters γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact RealMeasure_1.auxiliary_parameters_eventually_zero he (auxiliary_parameters_eventually_zero_1 (hz r (by omega)) μ) hj

end com_125
