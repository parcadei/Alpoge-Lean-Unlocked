import P.WeightedNormMulLe_M80082

open scoped BigOperators
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial

namespace exists_bounded_singular_etale_chart

section h_arg_308
variable {σ : Type}

def mvp_100 (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|

theorem polynomial_absolute_size_nonneg_1 (f : MvPolynomial σ ℤ) : 0 ≤ mvp_100 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem absolute_size_eq_sum_of_support_subset_1 (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    mvp_100 f = ∑ a ∈ s, |f.coeff a| :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]

theorem minpoly_coeff_le_exp (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ mvp_100 f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact polynomial_absolute_size_nonneg_1 f

theorem polynomial_absolute_size_zero : mvp_100 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvp_100]

theorem coe_107 (f g : MvPolynomial σ ℤ) : mvp_100 (f + g) ≤ mvp_100 f + mvp_100 g := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 (f + g) support_add, absolute_size_eq_sum_of_support_subset_1 f Finset.subset_union_left,
    absolute_size_eq_sum_of_support_subset_1 g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem sum_nat_abs_coeff_neg (f : MvPolynomial σ ℤ) : mvp_100 (-f) = mvp_100 f := by
  simp [mvp_100, support_neg]

theorem coe_114 (f g : MvPolynomial σ ℤ) : mvp_100 (f - g) ≤ mvp_100 f + mvp_100 g := by
  rw [sub_eq_add_neg, ← sum_nat_abs_coeff_neg g]
  exact coe_107 f (-g)

theorem pol_108 (s : σ →₀ ℕ) (c : ℤ) : mvp_100 (monomial s c) ≤ |c| := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem polynomial_absolute_size_one : mvp_100 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := pol_108 (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h

theorem sum_101 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    mvp_100 (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mvp_100 (g i) :=
  Finset.le_sum_of_subadditive mvp_100 polynomial_absolute_size_zero.le coe_107 s g

theorem polynomial_size_product_bound_3 (f g : MvPolynomial σ ℤ) : mvp_100 (f * g) ≤ mvp_100 f * mvp_100 g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, mvp_100, mvp_100, Finset.sum_mul]
  refine (sum_101 _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show mvp_100 g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (sum_101 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (pol_108 _ _).trans (abs_mul _ _).le

theorem polynomial_absolute_size_mul_le_1 {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : mvp_100 f ≤ a) (hg : mvp_100 g ≤ b) :
    mvp_100 (f * g) ≤ a * b :=
  (polynomial_size_product_bound_3 f g).trans (mul_le_mul hf hg (polynomial_absolute_size_nonneg_1 g) ((polynomial_absolute_size_nonneg_1 f).trans hf))

theorem absolute_size_pow_le_1 (f : MvPolynomial σ ℤ) (n : ℕ) : mvp_100 (f ^ n) ≤ mvp_100 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact polynomial_absolute_size_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_size_product_bound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (polynomial_absolute_size_nonneg_1 f))

theorem polynomial_absolute_size_pow_le {f : MvPolynomial σ ℤ} {a : ℤ} (hf : mvp_100 f ≤ a) (n : ℕ) :
    mvp_100 (f ^ n) ≤ a ^ n :=
  (absolute_size_pow_le_1 f n).trans (pow_le_pow_left₀ (polynomial_absolute_size_nonneg_1 f) hf n)

theorem polynomial_absolute_size_prod_le {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    mvp_100 (∏ i ∈ s, g i) ≤ ∏ i ∈ s, mvp_100 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact polynomial_absolute_size_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact polynomial_absolute_size_mul_le_1 le_rfl ih

theorem total_degree_mul_le {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add hf hg)

theorem total_degree_pow_le_1 {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a :=
  (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)

theorem pow_mul_succ_le_exp_cube {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem three_pow_add_one_le_two_pow {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := pow_mul_succ_le_exp_cube (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

end h_arg_308

section invariant_pair_family
variable {r : ℕ}

theorem weighted_homogeneous_index_var (l : SevenIndexConstraint r) : (X l : MvPolynomial (SevenIndexConstraint r) ℤ).totalDegree ≤ 1 ∧
    mvp_100 (X l : MvPolynomial (SevenIndexConstraint r) ℤ) ≤ 1 ∧
    (X l : MvPolynomial (SevenIndexConstraint r) ℤ).IsWeightedHomogeneous (weighted_norm_mul_le r) (weighted_norm_mul_le r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (weighted_norm_mul_le r) l⟩
  have h := pol_108 (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h

private theorem predicate_fin_three {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]

theorem weighted_homogeneous_translate (f : AdmissiblePolynomialFamily r) : f.exists_level_three_translate.totalDegree ≤ 1 ∧ mvp_100 f.exists_level_three_translate ≤ 2 ∧
    f.exists_level_three_translate.IsWeightedHomogeneous (weighted_norm_mul_le r) 1 := by
  obtain ⟨a1, a2, a3⟩ := weighted_homogeneous_index_var (r := r) (.inl 0)
  obtain ⟨evr_100, blm_100, def_100⟩ := weighted_homogeneous_index_var (r := r) (.inl 1)
  have h_le_5401 : (X (.inl 0) : MvPolynomial (SevenIndexConstraint r) ℤ).IsWeightedHomogeneous (weighted_norm_mul_le r) 1 := a3
  have h_loc_16658 : (X (.inl 1) : MvPolynomial (SevenIndexConstraint r) ℤ).IsWeightedHomogeneous (weighted_norm_mul_le r) 1 := def_100
  exact predicate_fin_three (fun g => g.totalDegree ≤ 1 ∧ mvp_100 g ≤ 2 ∧ g.IsWeightedHomogeneous (weighted_norm_mul_le r) 1)
    ⟨a1, by linarith, h_le_5401⟩ ⟨evr_100, by linarith, h_loc_16658⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 evr_100), (coe_107 _ _).trans (by linarith), h_le_5401.add h_loc_16658⟩ f.valuation_comparison_of_linear_forms

theorem second_coordinate_bounds_1 (f : AdmissiblePolynomialFamily r) : f.snd.totalDegree ≤ 1 ∧ mvp_100 f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (weighted_norm_mul_le r) 1 := by
  obtain ⟨a1, a2, a3⟩ := weighted_homogeneous_index_var (r := r) (.inl 0)
  obtain ⟨evr_100, blm_100, def_100⟩ := weighted_homogeneous_index_var (r := r) (.inl 1)
  have h_le_5401 : (X (.inl 0) : MvPolynomial (SevenIndexConstraint r) ℤ).IsWeightedHomogeneous (weighted_norm_mul_le r) 1 := a3
  have h_loc_16658 : (X (.inl 1) : MvPolynomial (SevenIndexConstraint r) ℤ).IsWeightedHomogeneous (weighted_norm_mul_le r) 1 := def_100
  exact predicate_fin_three (fun g => g.totalDegree ≤ 1 ∧ mvp_100 g ≤ 1 ∧ g.IsWeightedHomogeneous (weighted_norm_mul_le r) 1)
    ⟨evr_100, blm_100, h_loc_16658⟩ ⟨a1, a2, h_le_5401⟩ ⟨a1, a2, h_le_5401⟩ f.valuation_comparison_of_linear_forms

theorem constraint_weighted_homogeneous (f : AdmissiblePolynomialFamily r) (i : Fin 5) : (f.thr_101 i).totalDegree ≤ 1 ∧ mvp_100 (f.thr_101 i) ≤ 1 ∧
    (f.thr_101 i).IsWeightedHomogeneous (weighted_norm_mul_le r) (f.weighted_norm_mul_le i) :=
  weighted_homogeneous_index_var (.inr (f, i))

theorem weight_three_eq_seven (f : AdmissiblePolynomialFamily r) : f.weighted_norm_mul_le 3 = 7 := by
  cases f <;> rfl

theorem fifth_weight_eq_seven (f : AdmissiblePolynomialFamily r) : f.weighted_norm_mul_le 4 = 7 := by
  cases f <;> rfl

theorem exists_unit_bounded_logs (f : AdmissiblePolynomialFamily r) : f.exists_adjoin_coeffs_of_valuation_cover.totalDegree ≤ 1 ∧ mvp_100 f.exists_adjoin_coeffs_of_valuation_cover ≤ 1 ∧
    f.exists_adjoin_coeffs_of_valuation_cover.IsWeightedHomogeneous (weighted_norm_mul_le r) (if f.shift then 7 else 0) := by
  unfold AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover
  split_ifs
  · have h := constraint_weighted_homogeneous f 3
    rw [weight_three_eq_seven] at h
    exact h
  · exact ⟨by simp, polynomial_absolute_size_one, isWeightedHomogeneous_one ℤ _⟩

theorem top_coordinate_bounds (f : AdmissiblePolynomialFamily r) : f.top.totalDegree ≤ 2 ∧ mvp_100 f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (weighted_norm_mul_le r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := weighted_homogeneous_translate f
  obtain ⟨evr_100, blm_100, def_100⟩ := second_coordinate_bounds_1 f
  unfold AdmissiblePolynomialFamily.top
  split_ifs
  · obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := constraint_weighted_homogeneous f 3
    obtain ⟨d1, d2, d3⟩ := constraint_weighted_homogeneous f 4
    rw [weight_three_eq_seven] at curve_point_vanishing_of_fiber_hypotheses
    rw [fifth_weight_eq_seven] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (curve_point_vanishing_of_fiber_hypotheses.mul a3).sub (d3.mul def_100)⟩
    · exact total_degree_mul_le c1 a1
    · exact total_degree_mul_le d1 evr_100
    · have h1 := polynomial_absolute_size_mul_le_1 c2 a2
      have h2 := polynomial_absolute_size_mul_le_1 d2 blm_100
      exact (coe_114 _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩

theorem weighted_homogeneous_norm_form (f : AdmissiblePolynomialFamily r) (s : Fin 6) : (f.gram_form_eq_quadratic_of_sum s).totalDegree ≤ 2 ∧ mvp_100 (f.gram_form_eq_quadratic_of_sum s) ≤ 3 ∧
    (f.gram_form_eq_quadratic_of_sum s).IsWeightedHomogeneous (weighted_norm_mul_le r) (f.coordinate_growth_bound s) := by
  have exists_nonarchimedean_approximation : ∀ {g : MvPolynomial (SevenIndexConstraint r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ mvp_100 g ≤ b ∧ g.IsWeightedHomogeneous (weighted_norm_mul_le r) m →
      g.totalDegree ≤ 2 ∧ mvp_100 g ≤ 3 ∧ g.IsWeightedHomogeneous (weighted_norm_mul_le r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [exists_nonarchimedean_approximation (by norm_num) (by norm_num) (weighted_homogeneous_translate f), exists_nonarchimedean_approximation (by norm_num) (by norm_num) (second_coordinate_bounds_1 f),
    exists_nonarchimedean_approximation (by norm_num) (by norm_num) (top_coordinate_bounds f), exists_nonarchimedean_approximation (by norm_num) (by norm_num) (constraint_weighted_homogeneous f 0),
    exists_nonarchimedean_approximation (by norm_num) (by norm_num) (constraint_weighted_homogeneous f 1), exists_nonarchimedean_approximation (by norm_num) (by norm_num) (constraint_weighted_homogeneous f 2)]

theorem exponent_pos_and_le_cube (f : AdmissiblePolynomialFamily r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem index_le_cube (f : AdmissiblePolynomialFamily r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem weighted_norm_bounds (f : AdmissiblePolynomialFamily r) (i : Fin 5) : 0 < f.weighted_norm_mul_le i ∧ f.weighted_norm_mul_le i ≤ 41 * (r + 1) ^ 3 := by
  have he := exponent_pos_and_le_cube f
  have hk := index_le_cube f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [AdmissiblePolynomialFamily.weighted_norm_mul_le] at he hk ⊢ <;> omega

theorem coordinate_growth_le_cubic (f : AdmissiblePolynomialFamily r) (s : Fin 6) : f.coordinate_growth_bound s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := weighted_norm_bounds f 0
  have h1 := weighted_norm_bounds f 1
  have h2 := weighted_norm_bounds f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [AdmissiblePolynomialFamily.coordinate_growth_bound] <;> (try split_ifs) <;> omega

theorem shifted_weight_identity (f : AdmissiblePolynomialFamily r) :
    f.k * f.weighted_norm_mul_le 0 + f.e * (f.weighted_norm_mul_le 1 + ((if f.shift then 7 else 0) + 1)) =
      f.e * (f.weighted_norm_mul_le 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [AdmissiblePolynomialFamily.weighted_norm_mul_le, AdmissiblePolynomialFamily.e, AdmissiblePolynomialFamily.k, AdmissiblePolynomialFamily.shift] <;> ring
  · simp [AdmissiblePolynomialFamily.weighted_norm_mul_le, AdmissiblePolynomialFamily.e, AdmissiblePolynomialFamily.k, AdmissiblePolynomialFamily.shift]

theorem lead_is_weighted_homogeneous (f : AdmissiblePolynomialFamily r) : f.lead.IsWeightedHomogeneous (weighted_norm_mul_le r) f.weighted_norm_degree_bound := by
  obtain ⟨_, _, triple_sub_one_mul_eq_zero⟩ := exists_unit_bounded_logs f
  obtain ⟨_, _, polynomial_bound_by_sixth_power⟩ := constraint_weighted_homogeneous f 2
  obtain ⟨_, _, matrix_submodule_bound_combined⟩ := top_coordinate_bounds f
  have h := ((triple_sub_one_mul_eq_zero.pow 2).mul (polynomial_bound_by_sixth_power.pow f.e)).mul (matrix_submodule_bound_combined.pow (f.e - 1))
  have hfw : f.coordinate_growth_bound 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.weighted_norm_mul_le 2 + (f.e - 1) • (if f.shift then 8 else 1) =
      f.weighted_norm_degree_bound := by
    unfold AdmissiblePolynomialFamily.weighted_norm_degree_bound
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h

end invariant_pair_family

end exists_bounded_singular_etale_chart

end w_arith.Flat.LieFactorIsomorphism
