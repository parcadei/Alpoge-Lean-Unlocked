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


theorem one_lt_exponent_1 : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_parameter_map (c : ℝ) : Measurable (eventually_exists_algebraic_model p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))

theorem log_normalized_scale (h : 0 < c * μ) :
    Real.log (eventually_exists_algebraic_model p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  rw [eventually_exists_algebraic_model, Real.log_div h.ne' (zpow_pos (by linarith [one_lt_exponent_1 (p := p)]) _).ne',
    Real.log_zpow]

theorem normalized_scale_mem_interval (h : 0 < c * μ) : eventually_exists_algebraic_model p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := one_lt_exponent_1
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [eventually_exists_algebraic_model, le_div_iff₀ hpos, one_mul, ← Real.rpow_intCast,
    ← Real.le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [eventually_exists_algebraic_model, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← Real.rpow_intCast,
    ← Real.rpow_add_one (by linarith), ← Real.logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem algebraic_model_mem_interval (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    eventually_exists_algebraic_model p c μ ∈ Set.Ico (1 : ℝ) p := by
  exact normalized_scale_mem_interval (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem measurable_bounded_model_comp {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (hc : 0 < c) :
    measurable_bounded_on_fundamental_interval p (γ ∘ eventually_exists_algebraic_model p c) := by
  exact ⟨h.1.comp (measurable_parameter_map c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, algebraic_model_mem_interval hc hμ, rfl⟩)⟩

theorem map_compl_fundamental_interval_zero {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (eventually_exists_algebraic_model p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_parameter_map c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ h_le_5281 => hμ (algebraic_model_mem_interval hc h_le_5281)) h

theorem int_101 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, h_loc_1054⟩, ⟨h_loc_11591, h_loc_5433⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * h_loc_11591) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using h_loc_1054 ⟨μ, hμ, rfl⟩) (by simpa using h_loc_5433 ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end PrimeMeasureBounds_6

end Ari_102.PrimeLocalAnalysis
