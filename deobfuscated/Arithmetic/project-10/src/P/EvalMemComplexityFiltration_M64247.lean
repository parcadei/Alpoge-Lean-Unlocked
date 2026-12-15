module

public import P.ExistsMarkedCurveFamily_M13905

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace MatrixPolynomials
open int_102.Sub Fin_101 PolynomialMatrixAction
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem binary_monomial_row_mul_linear_form (p : K × K) (α β : K) (e : ℕ) :
    binary_monomial_row p (e + 1) * linear_form_mul_matrix α β e = (α * p.1 + β * p.2) • binary_monomial_row p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [linear_form_matrix_entry, binary_monomial_row, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem binary_monomial_row_smul (c : K) (p : K × K) (e : ℕ) : binary_monomial_row (c • p) e = c ^ (e - 1) • binary_monomial_row p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [binary_monomial_row, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem linear_form_preimage_bot {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : exi_108 (linear_form_mul_matrix α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := exists_left_inverse_linear_form_mul
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact map_bot_of_left_inverse hs

theorem rotated_pair_ne_zero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem bounded_multiplier_invariant {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    eta_100 A = eta_100 (M := M) (A.map (binary_monomial_row p (e + 1))) + eta_100 (M := M) (A.exi_108 (linear_form_mul_matrix p.2 (-p.1) e)) :=
  ratio_multiplier_invariant (linear_form_preimage_bot (rotated_pair_ne_zero hp) e) (binary_monomial_bound_of_ne_zero hp e) A

theorem binary_monomial_map_le {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.exi_108 (linear_form_mul_matrix α β e)).map (binary_monomial_row p e) ≤ A.map (binary_monomial_row p (e + 1)) := by
  rw [← map_unit_smul h.isUnit, ← binary_monomial_row_mul_linear_form, ← int_102.Sub.ring_map_comp_compatible]
  exact map_monomial_1 _ (map_comap_le_1 _ A)

theorem eval_mem_complexity_filtration_1 {a : Inv_100 M} (h : a.divisor_degree_bound) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (binary_monomial_row p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (map_monomial_1 _ (map_le_iff_le_comap_2.1 (h α β e))).trans (binary_monomial_map_le hl _)

theorem projective_cross_difference_ne_zero {s s' : OnePoint K} (h : s' ≠ s) : (field_range_le_of_ratios_generate s).2 * (field_range_le_of_ratios_generate s').1 + -(field_range_le_of_ratios_generate s).1 * (field_range_le_of_ratios_generate s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [field_range_le_of_ratios_generate]
  · simp [field_range_le_of_ratios_generate]
  · simpa [field_range_le_of_ratios_generate, add_neg_eq_zero] using h

theorem ratio_linear_combination_ne_zero {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (field_range_le_of_ratios_generate s).1 + β * (field_range_le_of_ratios_generate s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := projective_sequence_ultrafilter_bound (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (field_range_le_of_ratios_generate s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(field_range_le_of_ratios_generate s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (projective_cross_difference_ne_zero hs)

theorem LinearFactorProduct.monomial_row_map_mono {q : K[X]} {m : ℕ} (h : LinearFactorProduct q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.exi_108 (rectangular_polynomial_matrix q e (e + m))).map (binary_monomial_row (field_range_le_of_ratios_generate s) e) ≤ A.map (binary_monomial_row (field_range_le_of_ratios_generate s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show rectangular_polynomial_matrix (1 : K[X]) e (e + 0) = 1 from coefficient_matrix_one_diag e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, ratio_linear_combination_ne_zero h₀] with s hs hl A
    rw [← polynomial_coefficient_matrix_mul _ (e' := e + m) (by have := hq.minpoly_nat_degree_le_of_size; omega), ← matrix_pullback_comp]
    refine (hs _).trans ?_
    have := binary_monomial_map_le hl (e := e + m) A
    rwa [affine_matrix_eq_coeff_matrix] at this

theorem coeff_mem_of_eval_mem (T : Finset (OnePoint K)) : ∃ q, LinearFactorProduct q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), eta_100 A ≤ ∑ s ∈ T, eta_100 (M := M) (A.map (binary_monomial_row (field_range_le_of_ratios_generate s) e')) +
      eta_100 (M := M) (A.exi_108 (rectangular_polynomial_matrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [coefficient_matrix_one_diag]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (rotated_pair_ne_zero (one_point_factor_ne_zero s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := bounded_multiplier_invariant (one_point_factor_ne_zero s) (e := e + T.card) A
    have h₂ := ih e _ rfl (exi_108 (linear_form_mul_matrix (field_range_le_of_ratios_generate s).2 (-(field_range_le_of_ratios_generate s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      ratio_multiplier_mono (binary_monomial_map_le (projective_cross_difference_ne_zero (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [matrix_pullback_comp, affine_matrix_eq_coeff_matrix, polynomial_coefficient_matrix_mul _ (by have := hq.minpoly_nat_degree_le_of_size; omega), ← affine_matrix_eq_coeff_matrix] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem subspace_weight_empty_eq_zero (A : M.Sub (Fin 0)) : eta_100 A = 0 := by rw [sub_eq_of_is_empty A ⊥, bottom_weight_eq_zero]

theorem invariant_family_rank_sum (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    eta_100 A ≤ ∑ s ∈ T, eta_100 (M := M) (A.map (binary_monomial_row (field_range_le_of_ratios_generate s) T.card)) := by
  obtain ⟨q, -, h⟩ := coeff_mem_of_eval_mem (M := M) T
  simpa only [subspace_weight_empty_eq_zero, add_zero] using h 0 _ (zero_add _).symm A

theorem rank_bound_of_cofinite_evaluations [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, eta_100 (M := M) (A.map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ) : eta_100 A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (invariant_family_rank_sum T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem siegel_family_linear_bound [Infinite K] {a : Inv_100 M} (h : a.divisor_degree_bound) {ρ : ℝ}
    (exi_115 : ∀ s e, eta_100 (M := M) ((a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ) (e : ℕ) : eta_100 (a.transform_siegel_family e) ≤ e * ρ := by
  rw [transform_eq_supremum_family]
  refine bound_i_sup_of_uniform_bound (directed_marked_curve_family h e) fun x => rank_bound_of_cofinite_evaluations ?_
  filter_upwards [x.2.monomial_row_map_mono (M := M) e] with s hs
  exact (ratio_multiplier_mono (hs _)).trans (exi_115 s _)

theorem tendsto_zero_of_bounded_finite_sums {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem siegel_family_affine_bound {a : Inv_100 M} (h : a.divisor_degree_bound) {ρ C : ℝ}
    (exi_115 : ∀ s e, eta_100 (M := M) ((a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ eta_100 (a e)) :
    Tendsto (fun s => eta_100 (M := M) (⨆ e, (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e))) cofinite (𝓝 ρ) := by
  have := tendsto_zero_of_bounded_finite_sums (f := fun s => ρ - eta_100 (M := M) (⨆ e, (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e))) (c := C)
    (fun s => sub_nonneg.2 (bound_i_sup_of_uniform_bound (eval_mem_complexity_filtration_1 h (one_point_factor_ne_zero s)).directed_le (exi_115 s))) fun T => by
      have h₁ := (hlg _).trans (invariant_family_rank_sum T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        ratio_multiplier_mono (le_iSup (α := M.Sub Unit) (fun e => (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end MatrixPolynomials
end weighted_atlas_transform
end Ari_102
