module

public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

def eventually_exists_algebraic_model (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace PrimeMeasureBounds_6
variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}

theorem one_lt_exponent_1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_parameter_map (c : ℝ) : Measurable (eventually_exists_algebraic_model p c) := by
  have h : Measurable fun n : ℤ => (p : ℝ) ^ n := measurable_from_top
  have h' : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')

theorem log_normalized_scale (h : 0 < c * μ) :
    Real.log (eventually_exists_algebraic_model p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have := one_lt_exponent_1 (p := p)
  rw [eventually_exists_algebraic_model, Real.log_div h.ne' (by positivity), Real.log_zpow]

theorem normalized_scale_mem_interval (h : 0 < c * μ) : eventually_exists_algebraic_model p c μ ∈ Set.Ico (1 : ℝ) p := by
  have h1 := one_lt_exponent_1 (p := p)
  have h0 : (0 : ℝ) < p := by positivity
  have lo : (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ ≤ c * μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi : c * μ < (p : ℝ) ^ (⌊Real.logb p (c * μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p : ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩

theorem algebraic_model_mem_interval (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) : eventually_exists_algebraic_model p c μ ∈ Set.Ico (1 : ℝ) p :=
  normalized_scale_mem_interval (mul_pos hc (one_pos.trans_le h.1))

theorem measurable_bounded_model_comp {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (hc : 0 < c) : measurable_bounded_on_fundamental_interval p (γ ∘ eventually_exists_algebraic_model p c) :=
  ⟨h.1.comp (measurable_parameter_map c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, algebraic_model_mem_interval hc hμ, rfl⟩)⟩

theorem map_compl_fundamental_interval_zero {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (eventually_exists_algebraic_model p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_parameter_map c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h' => hμ (algebraic_model_mem_interval hc h')) h

theorem int_101 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨mea_102, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp mea_102).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩

end PrimeMeasureBounds_6
end Ari_102.PrimeLocalAnalysis
