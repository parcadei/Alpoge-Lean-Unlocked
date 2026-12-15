import Mathlib
import P.ExistsSectionDerivativeMatrix_M13195
import P.LieWordBoundOfInjectiveSumElim_M25148

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B.FiniteSupport_6

open scoped NNReal ENNReal Topology
open Filter AnalyticFieldExtensions_1.B

noncomputable section

section Basic

variable {σ : Type} [Fintype σ]

theorem ad_bracket_eigenvalue_add (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp only [wt, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem constant_weight_ne_zero (ρ : σ → ℝ≥0) (hρ : polyradius_condition ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem norm_weight_ne_top (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem coeff_weight_le_polyradius_norm (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β ≤ polyradius_norm ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) β

theorem polyradius_norm_neg (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : polyradius_norm ρ (-f) = polyradius_norm ρ f := by
  simp only [polyradius_norm, map_neg, nnnorm_neg]

theorem polyradius_norm_sum_le (h_le_8729 : section_derivative_polynomial_condition) {ι : Type} (s : Finset ι) (ρ : σ → ℝ≥0)
    (F : ι → MvPowerSeries σ ℂ) : polyradius_norm ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, polyradius_norm ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyradius_norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((h_le_8729 σ ρ _ _ 0).1).trans (add_le_add le_rfl ih)

end Basic

section Div

variable {σ J : Type} [Fintype σ] [Fintype J]

open Classical in
def complexity_select_option (α : J → σ →₀ ℕ) (β : σ →₀ ℕ) : Option J :=
  if h : ∃ j, α j ≤ β then some (Classical.choose h) else none

theorem selected_exponent_le (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} {j : J} (h : complexity_select_option α β = some j) : α j ≤ β := by
  unfold complexity_select_option at h
  split_ifs at h with hh
  · rw [← Option.some.inj h]
    exact Classical.choose_spec hh

theorem not_le_of_select_none (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} (h : complexity_select_option α β = none) (j : J) : ¬ α j ≤ β := by
  intro hj
  unfold complexity_select_option at h
  rw [dif_pos ⟨j, hj⟩] at h
  exact Option.some_ne_none _ h

open Classical in
def indexed_series_transform (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun γ => if complexity_select_option α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0

open Classical in
def ReductionCompatible (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => if complexity_select_option α β = none then MvPowerSeries.coeff β f else 0

open Classical in
theorem coeff_selected_quotient (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (indexed_series_transform α j f) =
      if complexity_select_option α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0 := rfl

open Classical in
theorem coeff_selection_remainder (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (ReductionCompatible α f) = if complexity_select_option α β = none then MvPowerSeries.coeff β f else 0 := rfl

open Classical in
theorem coeff_indexed_series_transform (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (indexed_series_transform α j f * MvPowerSeries.monomial (α j) 1) =
      if complexity_select_option α β = some j then MvPowerSeries.coeff β f else 0 := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : α j ≤ β
  · rw [if_pos hle, coeff_selected_quotient, tsub_add_cancel_of_le hle]
  · rw [if_neg hle]
    by_cases hs : complexity_select_option α β = some j
    · exact absurd (selected_exponent_le α hs) hle
    · rw [if_neg hs]

theorem exists_sum_variables_mul (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    f = ∑ j, indexed_series_transform α j f * MvPowerSeries.monomial (α j) 1 + ReductionCompatible α f := by
  ext β
  rw [map_add, map_sum]
  simp only [coeff_indexed_series_transform, coeff_selection_remainder]
  cases h : complexity_select_option α β with
  | none => simp
  | some eventually_eq_of_equal_invariants =>
    rw [Finset.sum_eq_single eventually_eq_of_equal_invariants (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ eventually_eq_of_equal_invariants) h), if_pos rfl, if_neg (Option.some_ne_none eventually_eq_of_equal_invariants),
      add_zero]

open Classical in
theorem selected_coeff_weight_eq_ite (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) :
    polyradius_norm ρ (indexed_series_transform α j f) * wt ρ (α j) =
      ∑' β, if complexity_select_option α β = some j then (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0 := by
  have hinj : Function.Injective (fun γ : σ →₀ ℕ => γ + α j) := add_left_injective (α j)
  have hsupp : Function.support (fun β => if complexity_select_option α β = some j then
      (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0) ⊆
      Set.range (fun γ : σ →₀ ℕ => γ + α j) := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hs : complexity_select_option α β = some j
    · exact ⟨β - α j, tsub_add_cancel_of_le (selected_exponent_le α hs)⟩
    · exact absurd (if_neg hs) hβ
  unfold polyradius_norm
  rw [← ENNReal.tsum_mul_right, ← hinj.tsum_eq hsupp]
  congr 1
  funext γ
  rw [coeff_selected_quotient]
  by_cases hs : complexity_select_option α (γ + α j) = some j
  · rw [if_pos hs, if_pos hs, ad_bracket_eigenvalue_add, mul_assoc]
  · rw [if_neg hs, if_neg hs]
    simp

theorem weighted_norm_indexed_series_le (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    ∑ j, polyradius_norm ρ (indexed_series_transform α j f) * wt ρ (α j) ≤ polyradius_norm ρ f := by
  simp only [selected_coeff_weight_eq_ite]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold polyradius_norm
  refine ENNReal.tsum_le_tsum fun β => ?_
  cases h : complexity_select_option α β with
  | none => simp
  | some eventually_eq_of_equal_invariants =>
    rw [Finset.sum_eq_single eventually_eq_of_equal_invariants (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ eventually_eq_of_equal_invariants) h), if_pos rfl]

def HeightGrowthBounds (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  ∑ j, indexed_series_transform α j f * u j

theorem remainder_norm_le_half (h_le_8729 : section_derivative_polynomial_condition) (h1b : section_analytic_polynomial_condition) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, polyradius_norm ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) : polyradius_norm ρ (HeightGrowthBounds α u f) ≤ polyradius_norm ρ f / 2 := by
  unfold HeightGrowthBounds
  calc polyradius_norm ρ (∑ j, indexed_series_transform α j f * u j) ≤ ∑ j, polyradius_norm ρ (indexed_series_transform α j f * u j) := polyradius_norm_sum_le h_le_8729 _ _ _
    _ ≤ ∑ j, polyradius_norm ρ (indexed_series_transform α j f) * (wt ρ (α j) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (h1b σ ρ _ _).trans (by gcongr; exact hu j)
    _ = (∑ j, polyradius_norm ρ (indexed_series_transform α j f) * wt ρ (α j)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ polyradius_norm ρ f / 2 := ENNReal.div_le_div_right (weighted_norm_indexed_series_le ρ α f) 2

noncomputable def valuation_le_aeval_pow (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    ℕ → MvPowerSeries σ ℂ
  | 0 => f
  | n + 1 => -HeightGrowthBounds α u (valuation_le_aeval_pow α u f n)

theorem series_iterate_zero (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    valuation_le_aeval_pow α u f 0 = f := rfl

theorem series_iterate_succ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) (n : ℕ) :
    valuation_le_aeval_pow α u f (n + 1) = -HeightGrowthBounds α u (valuation_le_aeval_pow α u f n) := rfl

theorem series_iterate_norm_geometric_bound (h_le_8729 : section_derivative_polynomial_condition) (h1b : section_analytic_polynomial_condition) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, polyradius_norm ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (n : ℕ) : polyradius_norm ρ (valuation_le_aeval_pow α u f n) ≤ 2⁻¹ ^ n * polyradius_norm ρ f := by
  induction n with
  | zero => rw [series_iterate_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [series_iterate_succ, polyradius_norm_neg]
    calc polyradius_norm ρ (HeightGrowthBounds α u (valuation_le_aeval_pow α u f n)) ≤ polyradius_norm ρ (valuation_le_aeval_pow α u f n) / 2 :=
          remainder_norm_le_half h_le_8729 h1b ρ α u hu _
      _ ≤ (2⁻¹ ^ n * polyradius_norm ρ f) / 2 := ENNReal.div_le_div_right ih 2
      _ = 2⁻¹ ^ (n + 1) * polyradius_norm ρ f := by rw [pow_succ, div_eq_mul_inv]; ring

theorem summable_remainder_coeff (h_le_8729 : section_derivative_polynomial_condition) (h1b : section_analytic_polynomial_condition) (ρ : σ → ℝ≥0) (hρ : polyradius_condition ρ)
    (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, polyradius_norm ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (hf : polyradius_norm ρ f < ⊤) (β : σ →₀ ℕ) :
    Summable (fun i => MvPowerSeries.coeff β (valuation_le_aeval_pow α u f i)) := by
  have hb : ∀ i, (‖MvPowerSeries.coeff β (valuation_le_aeval_pow α u f i)‖₊ : ℝ≥0∞) ≤
      2⁻¹ ^ i * (polyradius_norm ρ f * (wt ρ β)⁻¹) := by
    intro i
    rw [← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (constant_weight_ne_zero ρ hρ β)) (Or.inl (norm_weight_ne_top ρ β))]
    exact (coeff_weight_le_polyradius_norm ρ _ β).trans (series_iterate_norm_geometric_bound h_le_8729 h1b ρ α u hu f i)
  have hs : ∑' i, (‖MvPowerSeries.coeff β (valuation_le_aeval_pow α u f i)‖₊ : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hf.ne (ENNReal.inv_ne_top.mpr (constant_weight_ne_zero ρ hρ β)))
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hs)

theorem summable_ite_zero {ι : Type} (p : Prop) [Decidable p] (c : ι → ℂ) (hc : Summable c) :
    Summable (fun i => if p then c i else 0) := by
  by_cases hp : p
  · simpa [hp] using hc
  · simp [hp]

def residue_parameter_endomorphism (G : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => ∑' i, MvPowerSeries.coeff β (G i)

theorem coeff_residue_parameter_endomorphism (G : ℕ → MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (residue_parameter_endomorphism G) = ∑' i, MvPowerSeries.coeff β (G i) := rfl

theorem polyradius_norm_series_le_tsum (ρ : σ → ℝ≥0) (G : ℕ → MvPowerSeries σ ℂ) :
    polyradius_norm ρ (residue_parameter_endomorphism G) ≤ ∑' i, polyradius_norm ρ (G i) := by
  unfold polyradius_norm
  calc ∑' β, (‖MvPowerSeries.coeff β (residue_parameter_endomorphism G)‖₊ : ℝ≥0∞) * wt ρ β
      ≤ ∑' β, ∑' i, (‖MvPowerSeries.coeff β (G i)‖₊ : ℝ≥0∞) * wt ρ β := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [ENNReal.tsum_mul_right, coeff_residue_parameter_endomorphism]
        gcongr
        exact enorm_tsum_le_tsum_enorm (f := fun i => MvPowerSeries.coeff β (G i))
    _ = _ := ENNReal.tsum_comm

theorem coeff_series_mul_eq_tsum (G : ℕ → MvPowerSeries σ ℂ) (v : MvPowerSeries σ ℂ)
    (hG : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (G i))) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (residue_parameter_endomorphism G * v) = ∑' i, MvPowerSeries.coeff β (G i * v) := by
  classical
  simp only [MvPowerSeries.coeff_mul, coeff_residue_parameter_endomorphism]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, Summable (fun i =>
      MvPowerSeries.coeff p.1 (G i) * MvPowerSeries.coeff p.2 v) :=
    fun p _ => Summable.mul_right _ (hG p.1)
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_right.symm

theorem coeff_series_mul_monomial_eq_tsum (G : ℕ → MvPowerSeries σ ℂ) (a : σ →₀ ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (residue_parameter_endomorphism G * MvPowerSeries.monomial a 1) =
      ∑' i, MvPowerSeries.coeff β (G i * MvPowerSeries.monomial a 1) := by
  by_cases h : a ≤ β
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_true, mul_one, coeff_residue_parameter_endomorphism]
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_false, tsum_zero]

end Div

theorem coordinate_norm_bound_of_analytic (h_le_8729 : section_derivative_polynomial_condition) (h1b : section_analytic_polynomial_condition) : coordinate_norm_bound_1 := by
  intro σ J _ _ ρ hρ α u hu f hf
  classical
  have sc : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (valuation_le_aeval_pow α u f i)) :=
    fun γ => summable_remainder_coeff h_le_8729 h1b ρ hρ α u hu f hf γ
  have sQ : ∀ j γ, Summable (fun i => MvPowerSeries.coeff γ (indexed_series_transform α j (valuation_le_aeval_pow α u f i))) := by
    intro j γ
    simp only [coeff_selected_quotient]
    exact summable_ite_zero _ _ (sc _)
  refine ⟨fun j => residue_parameter_endomorphism (fun i => indexed_series_transform α j (valuation_le_aeval_pow α u f i)), residue_parameter_endomorphism (fun i => ReductionCompatible α (valuation_le_aeval_pow α u f i)), ?_, ?_, ?_⟩
  · ext β
    obtain ⟨A, hA⟩ : ∃ A : ℕ → J → ℂ, A = fun i j =>
        MvPowerSeries.coeff β (indexed_series_transform α j (valuation_le_aeval_pow α u f i) * MvPowerSeries.monomial (α j) 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → J → ℂ, B = fun i j =>
        MvPowerSeries.coeff β (indexed_series_transform α j (valuation_le_aeval_pow α u f i) * u j) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun i => MvPowerSeries.coeff β (ReductionCompatible α (valuation_le_aeval_pow α u f i)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => MvPowerSeries.coeff β (valuation_le_aeval_pow α u f i) := ⟨_, rfl⟩
    have e1 : ∀ i, c i = ∑ j, A i j + R i := by
      intro i
      have := congrArg (MvPowerSeries.coeff β) (exists_sum_variables_mul α (valuation_le_aeval_pow α u f i))
      rw [map_add, map_sum] at this
      simpa only [hA, hR, hc] using this
    have e2 : ∀ i, c (i + 1) = - ∑ j, B i j := by
      intro i
      rw [hc, hB]
      show MvPowerSeries.coeff β (valuation_le_aeval_pow α u f (i + 1)) = _
      rw [series_iterate_succ, HeightGrowthBounds, map_neg, map_sum]
    have coordinate_row_pairing : ∀ j, Summable (fun i => A i j) := by
      intro j
      simp only [hA, coeff_indexed_series_transform]
      exact summable_ite_zero _ _ (sc β)
    have bilinear_mem_shifted_stage : ∀ j, Summable (fun i => B i j) := by
      intro j
      simp only [hB, MvPowerSeries.coeff_mul]
      exact summable_sum fun p _ => Summable.mul_right _ (sQ j p.1)
    have projective_family_weight_2 : Summable R := by
      simp only [hR, coeff_selection_remainder]
      exact summable_ite_zero _ _ (sc β)
    have period_series_value : Summable c := by rw [hc]; exact sc β
    have h_loc_3229 : ∀ j, MvPowerSeries.coeff β (residue_parameter_endomorphism (fun i => indexed_series_transform α j (valuation_le_aeval_pow α u f i)) *
        MvPowerSeries.monomial (α j) 1) = ∑' i, A i j := by
      intro j
      rw [hA]
      exact coeff_series_mul_monomial_eq_tsum _ _ β
    have h_loc_23063 : ∀ j, MvPowerSeries.coeff β (residue_parameter_endomorphism (fun i => indexed_series_transform α j (valuation_le_aeval_pow α u f i)) * u j) =
        ∑' i, B i j := by
      intro j
      rw [hB]
      exact coeff_series_mul_eq_tsum _ (u j) (sQ j) β
    have h_loc_15205 : MvPowerSeries.coeff β (residue_parameter_endomorphism (fun i => ReductionCompatible α (valuation_le_aeval_pow α u f i))) = ∑' i, R i := by
      rw [hR, coeff_residue_parameter_endomorphism]
    have eq_zero_of_rat_mul_integral : MvPowerSeries.coeff β f = c 0 := by simp only [hc, series_iterate_zero]
    rw [map_add, map_sum, eq_zero_of_rat_mul_integral, h_loc_15205]
    simp only [mul_add, map_add, h_loc_3229, h_loc_23063]
    have h_loc_24232 : ∑ j, ∑' i, A i j = ∑' i, ∑ j, A i j :=
      (Summable.tsum_finsetSum fun j _ => coordinate_row_pairing j).symm
    have h_loc_16756 : ∑ j, ∑' i, B i j = ∑' i, ∑ j, B i j :=
      (Summable.tsum_finsetSum fun j _ => bilinear_mem_shifted_stage j).symm
    have hBc : ∑' i, ∑ j, B i j = - ∑' i, c (i + 1) := by
      rw [← tsum_neg]
      congr 1
      funext i
      rw [e2 i, neg_neg]
    have h_le_1577 : ∑' i, ∑ j, A i j + ∑' i, R i = ∑' i, c i := by
      rw [← Summable.tsum_add (summable_sum fun j _ => coordinate_row_pairing j) projective_family_weight_2]
      congr 1
      funext i
      rw [e1 i]
    rw [Finset.sum_add_distrib, h_loc_24232, h_loc_16756, hBc, add_right_comm, h_le_1577, period_series_value.tsum_eq_zero_add]
    ring
  · calc ∑ j, polyradius_norm ρ (residue_parameter_endomorphism (fun i => indexed_series_transform α j (valuation_le_aeval_pow α u f i))) * wt ρ (α j)
        ≤ ∑ j, (∑' i, polyradius_norm ρ (indexed_series_transform α j (valuation_le_aeval_pow α u f i))) * wt ρ (α j) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact polyradius_norm_series_le_tsum ρ _
      _ = ∑' i, ∑ j, polyradius_norm ρ (indexed_series_transform α j (valuation_le_aeval_pow α u f i)) * wt ρ (α j) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, polyradius_norm ρ (valuation_le_aeval_pow α u f i) :=
          ENNReal.tsum_le_tsum fun i => weighted_norm_indexed_series_le ρ α (valuation_le_aeval_pow α u f i)
      _ ≤ ∑' i, 2⁻¹ ^ i * polyradius_norm ρ f :=
          ENNReal.tsum_le_tsum fun i => series_iterate_norm_geometric_bound h_le_8729 h1b ρ α u hu f i
      _ = 2 * polyradius_norm ρ f := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro β hβ j hj
    apply hβ
    have hs : complexity_select_option α β ≠ none := fun h => not_le_of_select_none α h j hj
    rw [coeff_residue_parameter_endomorphism]
    simp only [coeff_selection_remainder, hs, if_false, tsum_zero]

section Weights

variable {σ : Type} [Fintype σ]

theorem prod_min_one_le (ρ : σ → ℝ≥0) (i : σ) : ∏ k, min 1 (ρ k) ≤ ρ i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  calc min 1 (ρ i) * ∏ k ∈ Finset.univ.erase i, min 1 (ρ k) ≤ min 1 (ρ i) * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => min_le_left _ _
    _ ≤ ρ i := by rw [mul_one]; exact min_le_right _ _

theorem prod_min_radius_pos (ρ : σ → ℝ≥0) (hρ : polyradius_condition ρ) : 0 < ∏ k, min 1 (ρ k) :=
  Finset.prod_pos fun k _ => lt_min one_pos (hρ k)

theorem prod_min_one_le_one (ρ : σ → ℝ≥0) : ∏ k, min 1 (ρ k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zero_le) fun k _ => min_le_left _ _

theorem prod_weighted_pow_le (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) (c t : ℝ≥0) (hc : c ≤ 1) (ht : t ≤ 1)
    (ρ : σ → ℝ≥0) (h_le_4880 : ∀ i, c ≤ ρ i) (α : σ →₀ ℕ) (n : ℕ) (hn : n ≤ ∑ i, ω i * α i) :
    ∏ i, ((c * t) ^ ω i) ^ α i ≤ t ^ n * ∏ i, ρ i ^ α i := by
  have h1 : ∏ i, ((c * t) ^ ω i) ^ α i = (∏ i, c ^ (ω i * α i)) * t ^ (∑ i, ω i * α i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_pow]
  rw [h1, mul_comm (t ^ n)]
  refine mul_le_mul' (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_)
    (pow_le_pow_of_le_one (zero_le) ht hn)
  calc c ^ (ω i * α i) ≤ c ^ α i :=
        pow_le_pow_of_le_one (zero_le) hc (Nat.le_mul_of_pos_left _ (hω i))
    _ ≤ ρ i ^ α i := pow_le_pow_left₀ (zero_le) (h_le_4880 i) _

end Weights

theorem finite_type_criterion_2 : analytic_polynomial_hypothesis_5 := by
  intro σ _ ω hω g α₀ hg h1 h_loc_11950
  obtain ⟨ρ, hρ, hM⟩ := hg
  obtain ⟨c, h_arg_3144⟩ : ∃ c : ℝ≥0, c = ∏ k, min 1 (ρ k) := ⟨_, rfl⟩
  have hc0 : 0 < c := h_arg_3144 ▸ prod_min_radius_pos ρ hρ
  have hc1 : c ≤ 1 := h_arg_3144 ▸ prod_min_one_le_one ρ
  have h_le_4880 : ∀ i, c ≤ ρ i := fun i => h_arg_3144 ▸ prod_min_one_le ρ i
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∑ i, ω i * α₀ i := ⟨_, rfl⟩
  obtain ⟨M, h_le_2281⟩ : ∃ M : ℝ≥0, polyradius_norm ρ g = M := ⟨_, (ENNReal.coe_toNNReal hM.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = min 1 (c ^ d / (2 * (M + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (div_pos (pow_pos hc0 d) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc0 hm0)] with θ hθ
  obtain ⟨_, h_le_5931⟩ := hθ
  obtain ⟨t, h_arg_6956⟩ : ∃ t : ℝ≥0, t = θ / c := ⟨_, rfl⟩
  have h_loc_21038 : θ = c * t := by rw [h_arg_6956]; field_simp
  have mem_base_of_mem_dvr_localizations : t < m := by
    rw [h_arg_6956, div_lt_iff₀ hc0, mul_comm]
    exact h_le_5931
  have h_le_1644 : t ≤ 1 := mem_base_of_mem_dvr_localizations.le.trans (hm ▸ min_le_left _ _)
  have htm : t ≤ c ^ d / (2 * (M + 1)) := mem_base_of_mem_dvr_localizations.le.trans (hm ▸ min_le_right _ _)
  have h_le_2318 : t * M ≤ c ^ d / 2 := by
    calc t * M ≤ t * (M + 1) := by gcongr; exact le_self_add
      _ ≤ (c ^ d / (2 * (M + 1))) * (M + 1) := by gcongr
      _ = c ^ d / 2 := by field_simp
  have hN : t ^ (d + 1) * M ≤ (c * t) ^ d / 2 := by
    calc t ^ (d + 1) * M = t ^ d * (t * M) := by ring
      _ ≤ t ^ d * (c ^ d / 2) := by gcongr
      _ = (c * t) ^ d / 2 := by rw [mul_pow]; ring
  have h_loc_4089 : ∀ α : σ →₀ ℕ, wt (fun i => θ ^ ω i) α = ((∏ i, ((c * t) ^ ω i) ^ α i : ℝ≥0) : ℝ≥0∞) := by
    intro α
    unfold wt
    rw [h_loc_21038]
    push_cast
    rfl
  have h_loc_5629 : ∀ α, (‖MvPowerSeries.coeff α (g - MvPowerSeries.monomial α₀ 1)‖₊ : ℝ≥0∞) *
      wt (fun i => θ ^ ω i) α ≤
      ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) := by
    intro α
    classical
    by_cases hα : α = α₀
    · subst hα
      simp [h1]
    · rw [map_sub, MvPowerSeries.coeff_monomial_ne hα, sub_zero]
      by_cases hg0 : MvPowerSeries.coeff α g = 0
      · simp [hg0]
      · have hn : d + 1 ≤ ∑ i, ω i * α i := hd ▸ h_loc_11950 α hα hg0
        have hk := prod_weighted_pow_le ω hω c t hc1 h_le_1644 ρ h_le_4880 α (d + 1) hn
        rw [mul_left_comm]
        gcongr
        rw [h_loc_4089]
        unfold wt
        exact_mod_cast hk
  have hw0 : wt (fun i => θ ^ ω i) α₀ = (((c * t) ^ d : ℝ≥0) : ℝ≥0∞) := by
    rw [h_loc_4089, hd, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  calc polyradius_norm (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1)
      ≤ ∑' α, ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) :=
        ENNReal.tsum_le_tsum h_loc_5629
    _ = ((t ^ (d + 1) * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        change _ * polyradius_norm ρ g = _
        rw [h_le_2281]
        push_cast
        rfl
    _ ≤ (((c * t) ^ d / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hN
    _ = wt (fun i => θ ^ ω i) α₀ / 2 := by
        rw [hw0, ENNReal.coe_div two_ne_zero]
        rfl

theorem finsupp_bound_of_coordinate_norm (h_le_8729 : section_derivative_polynomial_condition) (h_loc_23523 : analytic_section_polynomial_condition) (h4 : coordinate_norm_bound_1) (h_le_377 : analytic_polynomial_hypothesis_5) : analytic_polynomial_family := by
  intro Y _ P μ hP hei_109 hμ f hf
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = MvPowerSeries.coeff (Finsupp.single none μ) P := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Option Y →₀ ℕ, α₀ = Finsupp.single none μ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries (Option Y) ℂ, g = p⁻¹ • P := ⟨_, rfl⟩
  obtain ⟨ω, h_arg_13914⟩ : ∃ ω : Option Y → ℕ, ω = fun o => Option.elim o 1 (fun _ => μ + 1) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ hμ
  have hω : ∀ i, 0 < ω i := by
    intro i
    cases i <;> simp [h_arg_13914]
  have h_mem_2452 : g ∈ analytic_power_series (Option Y) := by
    obtain ⟨ρ, hρ, h⟩ := hP
    refine ⟨ρ, hρ, ?_⟩
    rw [hg, ((h_le_8729 (Option Y) ρ P P p⁻¹).2.1)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  have hg1 : MvPowerSeries.coeff α₀ g = 1 := by
    rw [hg, map_smul, smul_eq_mul, hα₀, ← hp]
    exact inv_mul_cancel₀ hp0
  have h_loc_968 : ω none = 1 := by rw [h_arg_13914]; rfl
  have h_loc_17721 : ∀ y, ω (some y) = μ + 1 := by intro y; rw [h_arg_13914]; rfl
  have h_loc_11950 : ∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 →
      ∑ i, ω i * α₀ i < ∑ i, ω i * α i := by
    intro α eva_108 hα
    have hPα : MvPowerSeries.coeff α P ≠ 0 := by
      intro h
      apply hα
      rw [hg, map_smul, h, smul_zero]
    rw [Fintype.sum_option, Fintype.sum_option, h_loc_968]
    simp only [h_loc_17721, hα₀, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq, if_false,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    by_contra hle
    rw [not_lt] at hle
    have hy : ∀ y, α (some y) = 0 := by
      intro y
      by_contra hy0
      have : μ + 1 ≤ ∑ y, (μ + 1) * α (some y) :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy0))
          (Finset.single_le_sum (f := fun y => (μ + 1) * α (some y))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
    have h_loc_6764 : α = Finsupp.single none (α none) := by
      ext o
      cases o with
      | none => simp
      | some y => simp [hy y]
    have hne' : α none ≠ μ := by
      intro h
      apply eva_108
      rw [h_loc_6764, h, hα₀]
    have hlt : α none < μ := by omega
    exact hPα (by rw [h_loc_6764]; exact hei_109 _ hlt)
  obtain ⟨h_arg_14754, h_loc_3213, h_loc_12017⟩ := hf
  have h_loc_6369 := prod_min_radius_pos h_arg_14754 h_loc_3213
  have exi_115 := h_le_377 (Option Y) ω hω g α₀ h_mem_2452 hg1 h_loc_11950
  have h_loc_17698 : ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0), θ ∈ Set.Ioo 0 (min 1 (∏ k, min 1 (h_arg_14754 k))) :=
    Ioo_mem_nhdsGT (lt_min one_pos h_loc_6369)
  obtain ⟨θ, h_arg_1411, h_ne_zero_1249, h_cont_15⟩ := (exi_115.and h_loc_17698).exists
  have h_lt_112 : polyradius_condition (fun i => θ ^ ω i) := fun i => pow_pos h_ne_zero_1249 _
  have h_le_1071 : ∀ i, θ ^ ω i ≤ h_arg_14754 i := by
    intro i
    calc θ ^ ω i ≤ θ := pow_le_of_le_one (zero_le) (h_cont_15.le.trans (min_le_left _ _))
          (hω i).ne'
      _ ≤ ∏ k, min 1 (h_arg_14754 k) := h_cont_15.le.trans (min_le_right _ _)
      _ ≤ h_arg_14754 i := prod_min_one_le h_arg_14754 i
  have hfB : f ∈ convergent_power_series (fun i => θ ^ ω i) :=
    lt_of_le_of_lt (h_loc_23523 (Option Y) _ h_arg_14754 h_le_1071 f) h_loc_12017
  obtain ⟨h, r, hfe, noe_100, hsupp⟩ := h4 (Option Y) Unit (fun i => θ ^ ω i) h_lt_112 (fun _ => α₀)
    (fun _ => g - MvPowerSeries.monomial α₀ 1) (fun _ => h_arg_1411) f hfB
  refine ⟨p⁻¹ • h (), ?_, ?_⟩
  · refine ⟨fun i => θ ^ ω i, h_lt_112, ?_⟩
    rw [((h_le_8729 (Option Y) _ (h ()) (h ()) p⁻¹).2.1)]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hb1 : polyradius_norm (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ ≤
        2 * polyradius_norm (fun i => θ ^ ω i) f := by
      simpa using noe_100
    have hb2 : polyradius_norm (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ < ⊤ :=
      lt_of_le_of_lt hb1 (ENNReal.mul_lt_top (by norm_num) hfB)
    exact ENNReal.lt_top_of_mul_ne_top_left hb2.ne (constant_weight_ne_zero _ h_lt_112 α₀)
  · intro α hα
    have hr : f - p⁻¹ • h () * P = r := by
      have e : f = h () * g + r := by
        rw [hfe]
        simp
      rw [e, hg, mul_smul_comm, smul_mul_assoc]
      abel
    rw [hr]
    by_contra eva_108
    exact hsupp α eva_108 () (by rw [hα₀]; exact Finsupp.single_le_iff.mpr hα)

theorem coordinate_norm_bound : coordinate_norm_bound_1 :=
  coordinate_norm_bound_of_analytic AnalyticFieldExtensions_1.B.NormContinuity_1.analytic_field_polynomial_condition_holds AnalyticFieldExtensions_1.B.NormContinuity_1.power_series_norm_mul_le

theorem finite_support_criterion_1 : analytic_polynomial_family :=
  finsupp_bound_of_coordinate_norm AnalyticFieldExtensions_1.B.NormContinuity_1.analytic_field_polynomial_condition_holds AnalyticFieldExtensions_1.B.NormContinuity_1.power_series_norm_mono_radius coordinate_norm_bound finite_type_criterion_2

end

end AnalyticFieldExtensions_1.B.FiniteSupport_6
