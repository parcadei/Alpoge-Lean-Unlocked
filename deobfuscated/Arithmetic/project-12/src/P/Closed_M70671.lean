module

public import P.OneLtExponent_M88222

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ContinuousMeasure_7
open galois_weight_type

section ReciprocalAffineCharts
variable {T a : ℝ} [Fact (0 < T)]
theorem exists_shift_of_bounded_measurable (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set F : AddCircle T → ℝ := AddCircle.liftIco T a f
  have hF : Measurable F := (hf.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco T a).measurable
  set n : Measure (AddCircle T) := m.map (↑)
  have hF₂ : MemLp F 2 n := .of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _ (AddCircle.equivIco T a z).2)
  have dense := (ContinuousMap.toLp_denseRange ℝ n (p := 2) ℝ ENNReal.ofNat_ne_top).dense_image
    (ContinuousMap.toLp 2 n ℝ).continuous (dense_iff_closure_eq.2 hL)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hd⟩ := dense.exists_dist_lt (hF₂.toLp F) (Real.sqrt_pos.2 hε)
  refine ⟨θ, hθ, ?_⟩
  have e₁ : ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ z, (F z - θ z) ^ 2 ∂n := by
    rw [integral_map (f := fun z => (F z - θ z) ^ 2) AddCircle.measurable_mk'.aemeasurable
      ((hF.sub θ.continuous.measurable).pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from h).mono fun μ hμ => ?_)
    simp only [F, AddCircle.liftIco_coe_apply hμ]
  have e₂ : ∫ z, (F z - θ z) ^ 2 ∂n = dist (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ), hF₂.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) n θ] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e₁, e₂]
  exact (Real.lt_sqrt dist_nonneg).1 hd
end ReciprocalAffineCharts

variable {p : ℕ} (R : galois_weight_type (p := p) → galois_weight_type (p := p) → Prop)
def SubmoduleLimitModel (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure Closed_1 [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.galois_weight_pairing γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).root_enumeration_certificate_at_scale_1.add (const l).galois_weight_kernel) (.const 0)
variable {R} [Fact p.Prime] (H : Closed_1 R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem SubmoduleLimitModel.congr (h : SubmoduleLimitModel R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : SubmoduleLimitModel R θ' :=
  let ⟨γ, γ', hR, h⟩ := h
  ⟨γ, γ', hR, fun μ hμ => (e μ hμ).trans (h μ hμ)⟩
namespace Closed_1
include H
theorem submodule_limit_model_add (h : SubmoduleLimitModel R θ) (h' : SubmoduleLimitModel R θ') : SubmoduleLimitModel R fun μ => θ μ + θ' μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  obtain ⟨δ, δ', hR', h'⟩ := h'
  refine ⟨_, _, H.add _ _ _ _ hR hR', fun μ hμ => ?_⟩
  change θ μ + θ' μ = (γ.1 μ + δ.1 μ : ℝ) - (γ'.1 μ + δ'.1 μ : ℝ)
  rw [h μ hμ, h' μ hμ]
  ring
theorem submodule_limit_neg (h : SubmoduleLimitModel R θ) : SubmoduleLimitModel R fun μ => -θ μ :=
  let ⟨_, _, hR, h⟩ := h
  ⟨_, _, H.neg _ _ hR, fun μ hμ => (congrArg Neg.neg (h μ hμ)).trans (neg_sub _ _)⟩
theorem submodule_limit_model_const_mul (c : ℝ≥0) (h : SubmoduleLimitModel R θ) : SubmoduleLimitModel R fun μ => c * θ μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.smul c _ _ hR, fun μ hμ => ?_⟩
  change c * θ μ = (c * γ.1 μ : ℝ) - (c * γ'.1 μ : ℝ)
  rw [h μ hμ, mul_sub]
theorem submodule_limit_model_mul (c : ℝ) (h : SubmoduleLimitModel R θ) : SubmoduleLimitModel R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact H.submodule_limit_model_const_mul ⟨c, hc⟩ h
  · exact (H.submodule_limit_model_const_mul ⟨-c, neg_nonneg.2 hc⟩ (H.submodule_limit_neg h)).congr fun μ _ => (neg_mul_neg c (θ μ)).symm
theorem submodule_limit_model_max_zero (h : SubmoduleLimitModel R θ) : SubmoduleLimitModel R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.pos _ _ hR, fun μ hμ => ?_⟩
  change max (θ μ) 0 = ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) - 0
  rw [h μ hμ, sub_zero, NNReal.coe_sub_def]
theorem submodule_limit_max (h : SubmoduleLimitModel R θ) (h' : SubmoduleLimitModel R θ') : SubmoduleLimitModel R fun μ => max (θ μ) (θ' μ) :=
  (H.submodule_limit_model_add (H.submodule_limit_model_max_zero (H.submodule_limit_model_add h (H.submodule_limit_neg h'))) h').congr fun μ _ => by
    rw [← max_add_add_right, neg_add_cancel_right, zero_add]
theorem submodule_limit_model_min (h : SubmoduleLimitModel R θ) (h' : SubmoduleLimitModel R θ') : SubmoduleLimitModel R fun μ => min (θ μ) (θ' μ) :=
  (H.submodule_limit_neg (H.submodule_limit_max (H.submodule_limit_neg h) (H.submodule_limit_neg h'))).congr fun μ _ => by rw [max_neg_neg, neg_neg]
theorem submodule_limit_of_constant (c : ℝ) : SubmoduleLimitModel R fun _ => c :=
  (H.submodule_limit_model_mul c (θ := fun _ => 1) ⟨_, _, H.one, fun _ _ => (sub_zero _).symm⟩).congr fun _ _ => (mul_one c).symm
theorem submodule_limit_model_weighted_difference {l : ℝ} (hl : 0 < l) : SubmoduleLimitModel R (weighted_order_difference p l) := by
  lift l to ℝ≥0 using hl.le
  refine ⟨_, _, H.star l hl, fun μ hμ => ?_⟩
  have hc : 0 ≤ integral_kernel_3 p l μ := hl.le.trans (integral_kernel_bounds_2 hl (one_pos.trans_le hμ.1)).1
  change weighted_order_difference p l μ = (((integral_kernel_3 p l μ).toNNReal - (p + 1) / 2 * l : ℝ≥0) : ℝ) +
    (((p + 1) / 2 * l - (integral_kernel_3 p l μ).toNNReal : ℝ≥0) : ℝ) - 0
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def, Real.coe_toNNReal _ hc, sub_zero, weighted_order_difference]
  push_cast
  rw [mul_div_right_comm, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, add_comm]
end Closed_1

instance fact_sub_one_pos : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 one_lt_exponent_1⟩
def circle_kernel {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (weighted_order_difference p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, weighted_order_difference, weighted_order_difference, ← integral_kernel_mul_period one_pos hl, mul_one])
    ((continuous_on_weighted_order_difference hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem circle_kernel_measure_bound {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) : circle_kernel (p := p) hl μ = weighted_order_difference p l μ :=
  AddCircle.liftIco_coe_apply (a := (1 : ℝ)) (p := (p : ℝ) - 1) (f := weighted_order_difference p l) (by rwa [add_sub_cancel])
theorem weighted_order_difference_eq_zero_iff {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    weighted_order_difference p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := one_lt_exponent_1
  have hμ₀ : 0 < μ := one_pos.trans_le hμ.1
  have hl : 0 < 2 * μ / (p + 1) := by positivity
  rw [weighted_order_difference, abs_eq_zero, sub_eq_zero, show (p + 1) * (2 * μ / (p + 1)) / 2 = μ by field_simp]
  constructor
  · intro e
    rw [integral_kernel_equals_rounded_power hl] at e
    have h₀ := LogarithmicBounds.plane_interpolation_bound hp (one_pos.trans_le hν.1) (t := 1) (m := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉)
      (n := 0) (by rw [← e, mul_one]; exact hμ) ⟨by simpa using hν.1, by simpa using hν.2⟩
    rw [e, h₀, zpow_zero, mul_one]
  · rintro rfl
    refine (integral_kernel_eq_self hl ?_ ?_).symm
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith

theorem Closed_1.generic_point_closure_eq_top (H : Closed_1 R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | SubmoduleLimitModel R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨.const _ 0, H.submodule_limit_of_constant 0⟩ (fun f hf g hg => H.submodule_limit_model_min hf hg)
    (fun f hf g hg => H.submodule_limit_max hf hg) fun v x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.const _ (v x), H.submodule_limit_of_constant _, rfl, rfl⟩
  have lift : ∀ z : AddCircle ((p : ℝ) - 1), ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle ((p : ℝ) - 1)) = z := fun z =>
    ⟨_, by simpa using (AddCircle.equivIco _ 1 z).2, (AddCircle.equivIco _ 1).symm_apply_apply z⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := div_pos (by linarith [hμ.1]) (by positivity)
  have h_lt_557 : weighted_order_difference p (2 * μ / (p + 1)) ν ≠ 0 := fun e => hxy (by rw [(weighted_order_difference_eq_zero_iff hμ hν).1 e])
  refine ⟨.const _ (v μ) + ((v ν - v μ) / weighted_order_difference p (2 * μ / (p + 1)) ν) • circle_kernel hl.le,
    H.submodule_limit_model_add (H.submodule_limit_of_constant _) (H.submodule_limit_model_mul _ ((H.submodule_limit_model_weighted_difference hl).congr fun _ h => circle_kernel_measure_bound _ h)), ?_, ?_⟩
  · change v μ + _ * circle_kernel hl.le μ = _
    rw [circle_kernel_measure_bound _ hμ, (weighted_order_difference_eq_zero_iff hμ hμ).2 rfl, mul_zero, add_zero]
  · change v μ + _ * circle_kernel hl.le ν = _
    rw [circle_kernel_measure_bound _ hν, div_mul_cancel₀ _ h_lt_557, add_sub_cancel]

theorem Closed_1.integral_polynomial_extension_lemma (H : Closed_1 R) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    (γ γ' : galois_weight_type (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', hR, hθ⟩, hε⟩ := exists_shift_of_bounded_measurable (a := 1) _ H.generic_point_closure_eq_top (m := m)
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real) (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have h₁ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
      have h₂ : (γ'.1 μ : ℝ) ≤ C' := hC' ⟨μ, hμ, rfl⟩
      refine (abs_sub _ _).trans ?_
      rw [NNReal.abs_eq, NNReal.abs_eq]
      exact add_le_add h₁ h₂) hε
  refine ⟨δ, δ', hR, lt_of_eq_of_lt (integral_congr_ae ?_) hε⟩
  exact (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ => by simp only [← hθ μ hμ, Pi.sub_apply]

end Ari_102.PrimeLocalAnalysis.ContinuousMeasure_7
