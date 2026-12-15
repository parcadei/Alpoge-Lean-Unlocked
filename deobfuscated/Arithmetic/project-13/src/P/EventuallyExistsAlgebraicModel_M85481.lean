module

public import P.ExistsJointModularModel_M18429

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime]

private theorem one_lt_exponent_1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] in
theorem measurable_parameter_map (c : ℝ) : Measurable (eventually_exists_algebraic_model p c) := by
  have log : Measurable fun μ : ℝ => Real.logb p (c * μ) :=
    (Real.measurable_log.comp (measurable_const_mul c)).div_const _
  exact (measurable_const_mul c).div ((measurable_of_countable fun k : ℤ => (p : ℝ) ^ k).comp log.floor)

theorem normalized_scale_mem_interval {c μ : ℝ} (h : 0 < c * μ) : eventually_exists_algebraic_model p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp := one_lt_exponent_1 (p := p)
  have pos : (0 : ℝ) < p := one_pos.trans hp
  rw [eventually_exists_algebraic_model, Set.mem_Ico, one_le_div (zpow_pos pos _), div_lt_iff₀ (zpow_pos pos _), ← zpow_one_add₀ pos.ne',
    ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp h, ← Real.logb_lt_iff_lt_rpow hp h]
  exact ⟨Int.floor_le _, by push_cast; linarith [Int.lt_floor_add_one (Real.logb p (c * μ))]⟩

theorem specialization_pow_1 (n : ℕ) {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : eventually_exists_algebraic_model p ((p : ℝ) ^ n) μ = μ := by
  have hp := one_lt_exponent_1 (p := p)
  have pos : (0 : ℝ) < p := one_pos.trans hp
  have hμ : 0 < μ := one_pos.trans_le h.1
  have floor : ⌊Real.logb p ((p : ℝ) ^ n * μ)⌋ = n := by
    rw [Real.logb_mul (pow_pos pos n).ne' hμ.ne', Real.logb_pow, Real.logb_self_eq_one hp, mul_one,
      Int.floor_natCast_add, Int.floor_eq_zero_iff.2 ⟨Real.logb_nonneg hp h.1, ?_⟩, add_zero]
    rw [Real.logb_lt_iff_lt_rpow hp hμ, Real.rpow_one]
    exact h.2
  rw [eventually_exists_algebraic_model, floor, zpow_natCast, mul_div_cancel_left₀ _ (pow_pos pos n).ne']

theorem measurable_bounded_on_fundamental_interval.eventually_exists_algebraic_model {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) {c : ℝ} (hc : 0 < c) : measurable_bounded_on_fundamental_interval p (γ ∘ eventually_exists_algebraic_model p c) :=
  ⟨h.1.comp (measurable_parameter_map c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, normalized_scale_mem_interval (mul_pos hc (one_pos.trans_le hμ.1)), rfl⟩)⟩

omit [Fact p.Prime] in
theorem measurable_bounded_on_fundamental_interval.det_imaginary_part_transform {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ :=
  h.2.imp fun _ h_loc_1054 μ hμ => h_loc_1054 ⟨μ, hμ, rfl⟩

omit [Fact p.Prime] in
theorem measurable_bounded_on_fundamental_interval.mem_lp_two_of_bounded_on_interval {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ μ : ℝ)) 2 m := by
  obtain ⟨ϱ, h_loc_1054⟩ := h.det_imaginary_part_transform
  refine MemLp.of_bound h.1.coe_nnreal_real.aestronglyMeasurable ϱ ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using h_loc_1054 μ hμ

omit [Fact p.Prime] in
theorem simple_func_measurable_bounded (f : SimpleFunc ℝ ℝ≥0) : measurable_bounded_on_fundamental_interval p f :=
  ⟨f.measurable, (f.finite_range.subset (Set.image_subset_range _ _)).bddAbove⟩

omit [Fact p.Prime] in
theorem measurable_bounded_on_fundamental_interval.exists_simple_func_sq_error_tendsto_zero {γ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∃ f : ℕ → SimpleFunc ℝ ℝ≥0,
      Tendsto (fun n => ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 0) := by
  let f := SimpleFunc.approxOn γ h.1 Set.univ 0 (Set.mem_univ _)
  have lim : Tendsto (fun n => ∫ μ, (f n μ - γ μ : ℝ) ^ 2 ∂m) atTop (𝓝 (∫ _, (0 : ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun μ => (γ μ : ℝ) ^ 2) (fun n => ?_)
      (h.mem_lp_two_of_bounded_on_interval hm).integrable_sq (fun n => .of_forall fun μ => ?_) (.of_forall fun μ => ?_)
    · exact (((f n).measurable.coe_nnreal_real.sub h.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · have := SimpleFunc.edist_approxOn_le h.1 (Set.mem_univ 0) μ n
      rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, NNReal.dist_eq, NNReal.dist_eq,
        NNReal.coe_zero, zero_sub, abs_neg] at this
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.2 this
    · have := NNReal.tendsto_coe.2 (SimpleFunc.tendsto_approxOn h.1 (Set.mem_univ 0) (x := μ) (by simp))
      simpa using (this.sub_const (γ μ : ℝ)).pow 2
  exact ⟨f, by simpa using lim⟩

end Ari_102.PrimeLocalAnalysis
