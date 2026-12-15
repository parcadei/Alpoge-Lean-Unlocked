module
public import P.ExtensionDegreeBudget_M35475

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem finite_extension_set_bound {A : ℕ → ℕ → ℕ → ℕ} {extension_set_of_finset : ℕ → ℕ} (h_loc_4634 : ratio_height_bound_of_power_sum_zero A) (h_le_2504 : nontorsion_height_lower_bound_spec extension_set_of_finset)
    (h_ne_zero_828 : number_field_polynomial_condition_154) (h_loc_21030 : polynomial_height_condition) (h_loc_23078 : polynomial_degree_condition_145) (hB : form_and_integer_vector_height_bounds) :
    abc_bound_condition_2 (extension_degree_budget A extension_set_of_finset) := by
  intro n e d K _ _ hd α P hnd exists_weighted_homogeneous_monic_relation k hsum hsome
  obtain ⟨hα0, scaled_root_bound⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, hlo_102⟩ := h_loc_4634 K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have tan_101 : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have hei_109 := h_le_2504 K d hd (α i / α j) tan_101 (scaled_root_bound i j hij)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have exists_compatible_local_transform : |(k : ℝ)| ≤ (extension_set_of_finset d : ℝ) * (|(k : ℝ)| * formHeight_1 ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left hei_109 matrix_comparison_of_local_data
    linarith
  obtain ⟨h_ne_zero_861, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [field_tuple_height] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ formHeight_1 (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set ProjectiveBoxChart : ℝ := Real.log (|(k : ℝ)| + 1) with h_loc_21788
  have h_le_3725 : 0 ≤ ProjectiveBoxChart := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_le_4297 : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have h_loc_5629 : ∀ l, formHeight_1 ![(P l).eval (k : K)] + formHeight_1 ![α l] ≤
      formHeight_1 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight_1 α + e * ProjectiveBoxChart + e := by
    intro l
    have h1 := h_ne_zero_828 K e (P l) (exists_weighted_homogeneous_monic_relation l) k
    have h2 := h_loc_21030 K n α l
    linarith
  have h_loc_8207 : ∑ l, (formHeight_1 ![(P l).eval (k : K)] + formHeight_1 ![α l]) ≤
      abc_polynomial_bound e α P + n * formHeight_1 α + n * e * ProjectiveBoxChart + n * e := by
    calc ∑ l, (formHeight_1 ![(P l).eval (k : K)] + formHeight_1 ![α l])
        ≤ ∑ l : Fin n, (formHeight_1 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight_1 α + e * ProjectiveBoxChart + e) :=
          Finset.sum_le_sum fun l _ => h_loc_5629 l
      _ = (∑ l : Fin n, formHeight_1 (fun j : Fin (e + 1) => (P l).coeff j)) + n * (formHeight_1 α + e * ProjectiveBoxChart + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ abc_polynomial_bound e α P + n * formHeight_1 α + n * e * ProjectiveBoxChart + n * e := by simp only [abc_polynomial_bound]; nlinarith
  set X : ℝ := 1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)| with hX
  have h_le_506 : 0 ≤ abc_polynomial_bound e α P := by
    simp only [abc_polynomial_bound]; exact add_nonneg h_ne_zero_861 (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with nor_101
  have h_loc_14917 : 0 ≤ c2 := by positivity
  set am : ℝ := (ideal_bound A n d : ℝ) with ham
  have h_le_6022 : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with integral_finset
  set card_common_zeros_le_of_not_dvd : ℝ := c2 * n * e with finite_group_eq
  have h_le_5207 : 0 ≤ card_common_zeros_le_of_not_dvd := by positivity
  have h_le_3547 : formHeight_1 α ≤ abc_polynomial_bound e α P := by
    simp only [abc_polynomial_bound]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * formHeight_1 ![α i / α j] ≤ C1 * X + card_common_zeros_le_of_not_dvd * ProjectiveBoxChart := by
    refine hlo_102.trans ?_
    have h1 : c2 * ∑ l, (formHeight_1 ![(P l).eval (k : K)] + formHeight_1 ![α l]) ≤
        c2 * (abc_polynomial_bound e α P + n * formHeight_1 α + n * e * ProjectiveBoxChart + n * e) := mul_le_mul_of_nonneg_left h_loc_8207 h_loc_14917
    have h2 : (n : ℝ) * formHeight_1 α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) form_nonneg_of_mem
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : abc_polynomial_bound e α P + n * formHeight_1 α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (abc_polynomial_bound e α P + n * formHeight_1 α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 h_loc_14917
    have abv_100 : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) h_le_6022
    have e1 : c2 * (abc_polynomial_bound e α P + n * formHeight_1 α + n * e * ProjectiveBoxChart + n * e) =
        c2 * (abc_polynomial_bound e α P + n * formHeight_1 α + n * e) + c2 * n * e * ProjectiveBoxChart := by ring
    have e2 : C1 * X + card_common_zeros_le_of_not_dvd * ProjectiveBoxChart = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * ProjectiveBoxChart := by
      rw [integral_finset, finite_group_eq]; ring
    rw [e2]
    linarith
  have h_lt_482 : (0 : ℝ) ≤ extension_set_of_finset d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (extension_set_of_finset d : ℝ) * C1 * X + ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) * ProjectiveBoxChart := by
    have := mul_le_mul_of_nonneg_left hbound h_lt_482
    have spe_100 : (extension_set_of_finset d : ℝ) * (C1 * X + card_common_zeros_le_of_not_dvd * ProjectiveBoxChart) = (extension_set_of_finset d : ℝ) * C1 * X + ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) * ProjectiveBoxChart := by ring
    linarith
  have habs := h_loc_23078 |(k : ℝ)| ((extension_set_of_finset d : ℝ) * C1 * X) ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) matrix_comparison_of_local_data (by positivity) hfin
  have hcast : (extension_degree_budget A extension_set_of_finset n e d : ℝ) = 2 * (extension_set_of_finset d : ℝ) * C1 + ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) ^ 2 := by
    simp only [extension_degree_budget, integral_finset, finite_group_eq, nor_101, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) ^ 2 ≤ ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have finite_prime_condition_of_max_valuation_diff : (2 * (extension_set_of_finset d : ℝ) * C1 + ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) ^ 2) * X =
      2 * ((extension_set_of_finset d : ℝ) * C1 * X) + ((extension_set_of_finset d : ℝ) * card_common_zeros_le_of_not_dvd) ^ 2 * X := by ring
  rw [finite_prime_condition_of_max_valuation_diff]
  linarith

end w_arith.Roth_1.Subspace_1
