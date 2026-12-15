module
public import P.PowMemWittEvaluationSubmodule_M01820

@[expose] public section

noncomputable section
namespace Corollaries_1.zilber_pink_conjecture_1.formal_derivative_reduction
open MvPowerSeries IsLocalRing Finsupp GradedPowerSeriesIdeal

theorem period_lattice_countable (Λ : PeriodPair) : (Λ.lattice : Set ℂ).Countable :=
  (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * Λ.ω₁ + p.2 * Λ.ω₂).mono fun y hy => by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hy
    exact ⟨(m, n), rfl⟩

theorem exists_unit_ball_generators (Λ : PeriodPair) (s : Finset ℂ) : ∃ b, ∀ q ∈ s, b - q ∉ Λ.lattice := by
  by_contra h
  push Not at h
  have hc : (⋃ q ∈ (s : Set ℂ), (fun l => q + l) '' (Λ.lattice : Set ℂ)).Countable :=
    s.finite_toSet.countable.biUnion fun q _ => (period_lattice_countable Λ).image _
  refine not_countable_complex (hc.mono fun b _ => ?_)
  obtain ⟨q, hq, hb⟩ := h b
  exact Set.mem_biUnion (Finset.mem_coe.2 hq) ⟨b - q, hb, add_sub_cancel q b⟩

theorem sub_not_mem_lattice_symm {Λ : PeriodPair} {a b : ℂ} (h : a - b ∉ Λ.lattice) : b - a ∉ Λ.lattice :=
  fun h' => h (by simpa using Λ.lattice.neg_mem h')

theorem relation_evaluation_compatibility (Λ : PeriodPair) (c : ℂ) (D : Finset ℂ) : ∃ b b' : ℂ, ∀ q ∈ D,
    q - b ∉ Λ.lattice ∧ q - b' ∉ Λ.lattice ∧ q - -(c + b + b') ∉ Λ.lattice := by
  classical
  obtain ⟨b, hb⟩ := exists_unit_ball_generators Λ D
  obtain ⟨b', hb'⟩ := exists_unit_ball_generators Λ (D ∪ D.image fun q => -(q + c + b))
  refine ⟨b, b', fun q hq => ⟨sub_not_mem_lattice_symm (hb q hq), sub_not_mem_lattice_symm (hb' q (Finset.mem_union_left _ hq)), ?_⟩⟩
  have := hb' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
  rwa [show b' - -(q + c + b) = q - -(c + b + b') by ring] at this

def theta_combination (θ : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) : ℂ := ∏ j, θ (t - a j)

variable {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem theta_product_ne_zero_iff (hθ : LatticeThetaFunction Λ η θ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) :
    theta_combination θ a t ≠ 0 ↔ ∀ j, t - a j ∉ Λ.lattice := by
  simp [theta_combination, Finset.prod_ne_zero_iff, hθ.zero_iff]

theorem differentiable_theta_translate_product (hθ : LatticeThetaFunction Λ η θ) {n : ℕ} (a : Fin n → ℂ) : Differentiable ℂ (theta_combination θ a) := by
  have : theta_combination θ a = ∏ j, fun t => θ (t - a j) := by ext; simp [theta_combination, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun j _ => hθ.differentiable.comp (differentiable_id.sub_const _)

theorem theta_product_weighted_frame (hθ : LatticeThetaFunction Λ η θ) {n N : ℕ} (hn : n = 2 * N) (a : Fin n → ℂ) (ha : ∑ j, a j = 0) :
    Wei_100 Λ η N (theta_combination θ a) := by
  refine ⟨differentiable_theta_translate_product hθ a, fun ω hω z => ?_⟩
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e : ∀ j, θ (z + ω - a j) = (s : ℤ) * Complex.exp (η ω * (z - a j + ω / 2)) * θ (z - a j) := fun j => by
    rw [show z + ω - a j = z - a j + ω by ring, hs]
  have det_eq_weight_two_minor : ((s : ℤ) : ℂ) ^ n = 1 := by
    rw [hn, pow_mul, ← Int.cast_pow, sq, ← Units.val_mul, Int.units_mul_self]; simp
  have hsum : ∑ j, η ω * (z - a j + ω / 2) = N * η ω * (2 * z + ω) := by
    rw [Finset.sum_congr rfl fun j _ => (by ring : η ω * (z - a j + ω / 2) = η ω * (z + ω / 2) - η ω * a j),
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ha, Finset.card_univ, Fintype.card_fin, hn]
    ring
  simp only [theta_combination, e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, det_eq_weight_two_minor, one_mul, hsum]

theorem weighted_frame_constant_one : Wei_100 Λ η 0 fun _ => 1 := ⟨differentiable_const _, fun _ _ _ => by simp⟩

theorem symmetric_product_mem_polynomial_space {N : ℕ} {u v : ℂ → ℂ} (hu : Wei_100 Λ η N u) (wed_100 : Wei_100 Λ η N v) (i : Fin 2) :
    (fun z : Fin 2 → ℂ => u (z i) * v (z i.rev)) ∈ exists_polynomial_of_independent_ratios Λ η N := by
  fin_cases i
  · exact Submodule.subset_span ⟨u, v, hu, wed_100, rfl⟩
  · exact Submodule.subset_span ⟨v, u, wed_100, hu, funext fun z => mul_comm _ _⟩

theorem coordinate_pullback_mem_growth_space {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i : Fin 2) : (fun z : Fin 2 → ℂ => u (z i)) ∈ exists_polynomial_of_growth :=
  fun z _ => AnalyticAt.comp (g := u) (f := fun z : Fin 2 → ℂ => z i) (hu.analyticAt (z i))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z)

theorem partial_deriv_coordinate_comp {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i j : Fin 2) (z : Fin 2 → ℂ) :
    complex_partial_deriv j (fun z => u (z i)) z = if i = j then deriv u (z i) else 0 := by
  have h : HasFDerivAt (fun z : Fin 2 → ℂ => u (z i)) (deriv u (z i) • ContinuousLinearMap.proj i) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := u) (f := fun z : Fin 2 → ℂ => z i) z (hu (z i)).hasDerivAt
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i z)
  rw [complex_partial_deriv, h.fderiv]
  simp [Pi.single_apply]

theorem constant_coeff_eq_eval (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : constantCoeff (exists_glued_residue_data x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change exists_glued_residue_data x f 0 = f x
  simp [exists_glued_residue_data]

theorem linear_coeff_eq_partial_deriv (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) (j : Fin 2) :
    coeff (single j 1) (exists_glued_residue_data x f) = complex_partial_deriv j f x := by
  change exists_glued_residue_data x f (single j 1) = _
  fin_cases j <;> simp [exists_glued_residue_data]

theorem analytic_expansion_mul (symmetric_lift_of_box : power_series_inverse_condition) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ exists_polynomial_of_growth) (hg : g ∈ exists_polynomial_of_growth) :
    exists_glued_residue_data x (f * g) = exists_glued_residue_data x f * exists_glued_residue_data x g := by
  obtain ⟨ι, -, h⟩ := (symmetric_lift_of_box x).1
  simpa [h] using map_mul ι ⟨f, hf⟩ ⟨g, hg⟩

theorem elimination_data_compatible (symmetric_lift_of_box : power_series_inverse_condition) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ exists_polynomial_of_growth) (hg : g ∈ exists_polynomial_of_growth) :
    exists_glued_residue_data x (f + g) = exists_glued_residue_data x f + exists_glued_residue_data x g := by
  obtain ⟨ι, -, h⟩ := (symmetric_lift_of_box x).1
  simpa [h] using map_add ι ⟨f, hf⟩ ⟨g, hg⟩

theorem iterated_action_smul (symmetric_lift_of_box : power_series_inverse_condition) (x : Fin 2 → ℂ) (c : ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ exists_polynomial_of_growth) :
    exists_glued_residue_data x (c • f) = c • exists_glued_residue_data x f := by
  obtain ⟨ι, -, h⟩ := (symmetric_lift_of_box x).1
  simpa [h] using map_smul ι c ⟨f, hf⟩

theorem analytic_fixed_point_condition (symmetric_lift_of_box : power_series_inverse_condition) (x : Fin 2 → ℂ) : exists_glued_residue_data x 0 = 0 := by
  obtain ⟨ι, -, h⟩ := (symmetric_lift_of_box x).1
  simpa [h] using map_zero ι

theorem formal_expansion_pow (symmetric_lift_of_box : power_series_inverse_condition) (x : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ exists_polynomial_of_growth) (n : ℕ) :
    exists_glued_residue_data x (f ^ n) = exists_glued_residue_data x f ^ n := by
  obtain ⟨ι, -, h⟩ := (symmetric_lift_of_box x).1
  simpa [h] using map_pow ι ⟨f, hf⟩ n

theorem sub_linear_term_mem_maximal_ideal_sq (ol : power_series_derivative_condition) {F : GradedPowerSeriesAction ℂ} {i : Fin 2} {d : ℂ} (h₀ : constantCoeff F = 0)
    (h₁ : ∀ j, coeff (single j 1) F = if i = j then d else 0) : F - d • X i ∈ maximalIdeal (GradedPowerSeriesAction ℂ) ^ 2 := by
  classical
  rw [mem_maximal_ideal_pow_iff_order ol]
  refine nat_le_order fun μ hμ => ?_
  rw [curve_cover_derivation_estimate] at hμ
  simp only [map_sub, map_smul, coeff_X, smul_eq_mul]
  obtain h | h | h : (μ 0 = 0 ∧ μ 1 = 0) ∨ (μ 0 = 1 ∧ μ 1 = 0) ∨ (μ 0 = 0 ∧ μ 1 = 1) := by omega
  · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨h.1, h.2⟩)
    simp [coeff_zero_eq_constantCoeff_apply, h₀, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · obtain rfl : μ = single 0 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]
  · obtain rfl : μ = single 1 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]

theorem mul_sub_linear_term_mem_maximal_ideal_sq {F U : GradedPowerSeriesAction ℂ} {i : Fin 2} {d : ℂ} (h : F - d • X i ∈ maximalIdeal (GradedPowerSeriesAction ℂ) ^ 2) : F * U - (d * constantCoeff U) • X i ∈ maximalIdeal (GradedPowerSeriesAction ℂ) ^ 2 := by
  have hU : U - C (constantCoeff U) ∈ maximalIdeal (GradedPowerSeriesAction ℂ) := mem_maximal_ideal_iff_valuation_lt_one.2 (by simp)
  have hX : d • (X i : GradedPowerSeriesAction ℂ) ∈ maximalIdeal (GradedPowerSeriesAction ℂ) :=
    Submodule.smul_of_tower_mem _ _ (mem_maximal_ideal_iff_valuation_lt_one.2 (constantCoeff_X i))
  rw [show F * U - (d * constantCoeff U) • X i = (F - d • X i) * U + d • X i * (U - C (constantCoeff U)) by
    simp only [smul_eq_C_mul, map_mul]; ring]
  refine add_mem (Ideal.mul_mem_right _ _ h) ?_
  rw [sq]
  exact Ideal.mul_mem_mul hX hU

theorem theta_product_deriv_ne_zero {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : LatticeThetaFunction Λ η θ) {n : ℕ}
    (a : Fin (n + 1) → ℂ) (h : ∀ j : Fin n, a 0 - a j.succ ∉ Λ.lattice) : deriv (theta_combination θ a) (a 0) ≠ 0 := by
  have e : theta_combination θ a = (fun t => θ (t - a 0)) * theta_combination θ (Fin.tail a) := by
    ext t; simp [theta_combination, Fin.prod_univ_succ, Fin.tail]
  have h₁ : HasDerivAt (fun t => θ (t - a 0)) (deriv θ (a 0 - a 0)) (a 0) :=
    ((hθ.differentiable _).hasDerivAt).comp_sub_const _ _
  have h₂ := h₁.mul (differentiable_theta_translate_product hθ (Fin.tail a) (a 0)).hasDerivAt
  rw [e, h₂.deriv, sub_self, (hθ.zero_iff 0).2 (zero_mem _), zero_mul, add_zero]
  exact mul_ne_zero (hθ.simple 0 (zero_mem _)) ((theta_product_ne_zero_iff hθ _ _).2 h)


def graded_series_submodule {Γ : Type} (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (x : Γ → Fin 2 → ℂ) (W : Γ → GradedPowerSeriesAction ℂ) (symmetric_lift_of_box : power_series_inverse_condition)
    (he : ∀ n, ∀ h ∈ exists_polynomial_of_independent_ratios Λ η n, h ∈ exists_polynomial_of_growth) (n : ℕ) : Submodule ℂ (Γ → GradedPowerSeriesAction ℂ) where
  carrier := {v | ∃ h ∈ exists_polynomial_of_independent_ratios Λ η n, v = fun γ => exists_glued_residue_data (x γ) h * W γ ^ n}
  add_mem' := by
    rintro _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ + h₂, add_mem m₁ m₂, funext fun γ => by
      simp only [Pi.add_apply]; rw [elimination_data_compatible symmetric_lift_of_box _ (he n _ m₁) (he n _ m₂)]; ring⟩
  zero_mem' := ⟨0, zero_mem _, funext fun γ => by simp [analytic_fixed_point_condition symmetric_lift_of_box]⟩
  smul_mem' := by
    rintro c _ ⟨h, m, rfl⟩
    exact ⟨c • h, Submodule.smul_mem _ c m, funext fun γ => by
      simp only [Pi.smul_apply]; rw [iterated_action_smul symmetric_lift_of_box _ c (he n _ m), smul_mul_assoc]⟩

end formal_derivative_reduction

open formal_derivative_reduction GradedPowerSeriesIdeal MvPowerSeries IsLocalRing Finsupp in
theorem formal_derivative_reduction_1 : formal_derivative_reduction := by
  intro ol symmetric_lift_of_box sl Λ η θ hθ Γ _ x hx
  classical
  have he : ∀ n, ∀ h ∈ exists_polynomial_of_independent_ratios Λ η n, h ∈ exists_polynomial_of_growth := fun n h hh => ((sl Λ η θ hθ n).1 h hh).1
  have hmul : ∀ a b, ∀ f ∈ exists_polynomial_of_independent_ratios Λ η a, ∀ g ∈ exists_polynomial_of_independent_ratios Λ η b, f * g ∈ exists_polynomial_of_independent_ratios Λ η (a + b) :=
    fun a b f hf g hg => (sl Λ η θ hθ a).2.1 b (Submodule.mul_mem_mul hf hg)
  obtain ⟨b₀, hb₀⟩ := exists_unit_ball_generators Λ (Finset.univ.image (fun p : Γ × Fin 2 => x p.1 p.2) ∪
    Finset.univ.image fun p : Γ × Fin 2 => -x p.1 p.2)
  have hpos : ∀ γ i, x γ i - b₀ ∉ Λ.lattice := fun γ i => sub_not_mem_lattice_symm
    (hb₀ _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩)))
  have hneg : ∀ γ i, x γ i - -b₀ ∉ Λ.lattice := fun γ i => by
    have := hb₀ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩))
    rwa [show b₀ - -x γ i = x γ i - -b₀ by ring] at this
  set φ := theta_combination θ ![b₀, -b₀]
  set χ := theta_combination θ ![b₀, -b₀, b₀, -b₀]
  have hφ : Wei_100 Λ η 1 φ := theta_product_weighted_frame hθ rfl _ (by simp)
  have hχ : Wei_100 Λ η 2 χ := theta_product_weighted_frame hθ rfl _ (by simp [Fin.sum_univ_four])
  have h_le_170 : ∀ γ i, φ (x γ i) ≠ 0 := fun γ i => (theta_product_ne_zero_iff hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
  have h_le_4882 : ∀ γ i, χ (x γ i) ≠ 0 := fun γ i => (theta_product_ne_zero_iff hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
    · exact hpos γ i
    · exact hneg γ i
  set w : (Fin 2 → ℂ) → ℂ := fun z => φ (z 0) * φ (z 1)
  have hw : w ∈ exists_polynomial_of_independent_ratios Λ η 1 := Submodule.subset_span ⟨φ, φ, hφ, hφ, rfl⟩
  have hw0 : ∀ γ, w (x γ) ≠ 0 := fun γ => mul_ne_zero (h_le_170 γ 0) (h_le_170 γ 1)
  have h_mem_1583 : ∀ n, w ^ n ∈ exists_polynomial_of_independent_ratios Λ η n := fun n => by
    induction n with
    | zero => exact pow_zero w ▸ Submodule.subset_span ⟨_, _, weighted_frame_constant_one, weighted_frame_constant_one, (mul_one 1).symm⟩
    | succ n ih => rw [pow_succ]; exact hmul n 1 _ ih _ hw
  set W : Γ → GradedPowerSeriesAction ℂ := fun γ => (exists_glued_residue_data (x γ) w)⁻¹
  have hW : ∀ γ, exists_glued_residue_data (x γ) w * W γ = 1 := fun γ =>
    MvPowerSeries.mul_inv_cancel _ (by rw [constant_coeff_eq_eval]; exact hw0 γ)
  have h_ne_zero_699 : ∀ γ, constantCoeff (W γ) ≠ 0 := fun γ h0 => by
    have := congrArg constantCoeff (hW γ)
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  refine ⟨fun N => ⟨w ^ N, h_mem_1583 N, fun γ => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hw0 γ)⟩, fun M => ?_⟩
  set V := graded_series_submodule Λ η x W symmetric_lift_of_box he
  have one : ∀ n, (1 : Γ → GradedPowerSeriesAction ℂ) ∈ V n := fun n => ⟨w ^ n, h_mem_1583 n, funext fun γ => by
    rw [Pi.one_apply, formal_expansion_pow symmetric_lift_of_box _ (he 1 w hw), ← mul_pow, hW, one_pow]⟩
  have mul : ∀ {a b : ℕ} {u v : Γ → GradedPowerSeriesAction ℂ}, u ∈ V a → v ∈ V b → u * v ∈ V (a + b) := by
    rintro a b _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ * h₂, hmul a b _ m₁ _ m₂, funext fun γ => by
      simp only [Pi.mul_apply]; rw [analytic_expansion_mul symmetric_lift_of_box _ (he a _ m₁) (he b _ m₂), pow_add]; ring⟩
  have hψ : ∀ c (D : Finset ℂ), ∃ ψ : ℂ → ℂ, Wei_100 Λ η 2 ψ ∧ ψ c = 0 ∧ deriv ψ c ≠ 0 ∧
      ∀ d ∈ D, d - c ∉ Λ.lattice → ψ d ≠ 0 := fun c D => by
    obtain ⟨b, b', h_ne_zero_1195⟩ := relation_evaluation_compatibility Λ c (insert c D)
    refine ⟨theta_combination θ ![c, b, b', -(c + b + b')], theta_product_weighted_frame hθ rfl _ (by simp [Fin.sum_univ_four]),
      ?_, ?_, fun d hd hdc => (theta_product_ne_zero_iff hθ _ _).2 fun j => ?_⟩
    · by_contra eva_108
      exact (theta_product_ne_zero_iff hθ _ _).1 eva_108 0 (by simp)
    · have hc := h_ne_zero_1195 c (Finset.mem_insert_self c D)
      simpa using theta_product_deriv_ne_zero hθ ![c, b, b', -(c + b + b')] fun j => by
        fin_cases j
        · simpa using hc.1
        · simpa using hc.2.1
        · simpa using hc.2.2
    · have hd' := h_ne_zero_1195 d (Finset.mem_insert_of_mem hd)
      fin_cases j
      · simpa using hdc
      · simpa using hd'.1
      · simpa using hd'.2.1
      · simpa using hd'.2.2
  have sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ v ∈ V n, constantCoeff (v γ') = 0 ∧ constantCoeff (v γ) ≠ 0 := by
    intro γ γ' eva_108
    obtain ⟨i, hi⟩ : ∃ i, x γ i - x γ' i ∉ Λ.lattice := by
      by_contra hcon
      push Not at hcon
      exact eva_108 (hx γ γ' hcon).symm
    obtain ⟨ψ, hψs, h_loc_9247, -, h_diff_43⟩ := hψ (x γ' i) {x γ i}
    refine ⟨2, _, ⟨_, symmetric_product_mem_polynomial_space hψs hχ i, rfl⟩, ?_, ?_⟩
    · simp [constant_coeff_eq_eval, h_loc_9247]
    · simp only [map_mul, map_pow, constant_coeff_eq_eval]
      exact mul_ne_zero (mul_ne_zero (h_diff_43 _ (Finset.mem_singleton_self _) hi) (h_le_4882 γ i.rev)) (pow_ne_zero 2 (h_ne_zero_699 γ))
  have gen : ∀ γ i, ∃ n, ∃ v ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ v γ ∈ maximalIdeal (GradedPowerSeriesAction ℂ) ∧
      v γ - d • X i ∈ maximalIdeal (GradedPowerSeriesAction ℂ) ^ 2 := by
    intro γ i
    obtain ⟨ψ, hψs, h_loc_9247, hψ', -⟩ := hψ (x γ i) ∅
    set F := exists_glued_residue_data (x γ) fun z => ψ (z i)
    set G := exists_glued_residue_data (x γ) fun z => χ (z i.rev)
    have h_loc_14253 : exists_glued_residue_data (x γ) (fun z => ψ (z i) * χ (z i.rev)) = F * G :=
      analytic_expansion_mul symmetric_lift_of_box _ (coordinate_pullback_mem_growth_space hψs.1 i) (coordinate_pullback_mem_growth_space hχ.1 i.rev)
    have hF0 : constantCoeff F = 0 := by rw [constant_coeff_eq_eval]; exact h_loc_9247
    have h_mem_1992 : F - deriv ψ (x γ i) • X i ∈ maximalIdeal (GradedPowerSeriesAction ℂ) ^ 2 :=
      sub_linear_term_mem_maximal_ideal_sq ol hF0 fun j => by rw [linear_coeff_eq_partial_deriv, partial_deriv_coordinate_comp hψs.1]
    refine ⟨2, _, ⟨_, symmetric_product_mem_polynomial_space hψs hχ i, rfl⟩, deriv ψ (x γ i) * constantCoeff (G * W γ ^ 2),
      mul_ne_zero hψ' ?_, ?_, ?_⟩
    · simp only [G, map_mul, map_pow, constant_coeff_eq_eval]
      exact mul_ne_zero (h_le_4882 γ i.rev) (pow_ne_zero 2 (h_ne_zero_699 γ))
    · rw [h_loc_14253, mul_assoc]
      exact Ideal.mul_mem_right _ _ (mem_maximal_ideal_iff_valuation_lt_one.2 hF0)
    · rw [h_loc_14253, mul_assoc]
      exact mul_sub_linear_term_mem_maximal_ideal_sq h_mem_1992
  obtain ⟨L, hL⟩ := exists_projective_data_at_blowup_stage V one mul ol sep gen M
  refine ⟨L, fun y => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, wed_100⟩ := hL fun γ => y γ * W γ ^ L
  refine ⟨h, hh, fun γ => (mem_maximal_ideal_pow_iff_order ol).1 ?_⟩
  have hp : (exists_glued_residue_data (x γ) w * W γ) ^ L = 1 := by rw [hW γ, one_pow]
  rw [show exists_glued_residue_data (x γ) h - y γ = (exists_glued_residue_data (x γ) h * W γ ^ L - y γ * W γ ^ L) * exists_glued_residue_data (x γ) w ^ L by
    linear_combination (-(exists_glued_residue_data (x γ) h - y γ)) * hp]
  exact Ideal.mul_mem_right _ _ (wed_100 γ)

end Corollaries_1.zilber_pink_conjecture_1
