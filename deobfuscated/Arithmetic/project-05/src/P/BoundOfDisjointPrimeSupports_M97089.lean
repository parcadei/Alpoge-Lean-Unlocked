import P.SpecializedRootHeightBound_M67267

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
open MvPolynomial

namespace nonarchimedean_coeff_matrix_entry_bound

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

theorem bound_of_disjoint_prime_supports (wed_100 : IsNonarchimedean v) {ι : Type} (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (g i) ≤ c) : v (∑ i ∈ s, g i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (wed_100 _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem abs_coeff_mul_le (wed_100 : IsNonarchimedean v) {σ : Type} {p q : MvPolynomial σ F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : ∀ γ, v (p.coeff γ) ≤ a) (hq : ∀ γ, v (q.coeff γ) ≤ b) (γ : σ →₀ ℕ) :
    v ((p * q).coeff γ) ≤ a * b := by
  classical
  rw [coeff_mul]
  refine bound_of_disjoint_prime_supports wed_100 _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (hp _) (hq _) (v.nonneg _) ha

theorem coeff_pow_seminorm_bounds (wed_100 : IsNonarchimedean v) {σ : Type} {p : MvPolynomial σ F} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ γ, v (p.coeff γ) ≤ a) (k : ℕ) (γ : σ →₀ ℕ) : v ((p ^ k).coeff γ) ≤ a ^ k := by
  induction k generalizing γ with
  | zero =>
    classical
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact abs_coeff_mul_le wed_100 (pow_nonneg ha k) ha ih hp γ

theorem coeff_prod_pow_le (wed_100 : IsNonarchimedean v) {σ ι : Type} (f : ι → MvPolynomial σ F) (α : ι → ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ i γ, v ((f i).coeff γ) ≤ A) (s : Finset ι) (γ : σ →₀ ℕ) :
    v ((∏ i ∈ s, f i ^ α i).coeff γ) ≤ A ^ (∑ i ∈ s, α i) := by
  induction s using Finset.cons_induction generalizing γ with
  | empty =>
    classical
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact abs_coeff_mul_le wed_100 (pow_nonneg hA _) (pow_nonneg hA _) (coeff_pow_seminorm_bounds wed_100 hA (hf a) (α a)) ih γ

theorem variable_coeff_height_nonpos {σ : Type} (j : σ) (γ : σ →₀ ℕ) : v ((X j : MvPolynomial σ F).coeff γ) ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

end nonarchimedean_coeff_matrix_entry_bound

open nonarchimedean_coeff_matrix_entry_bound in
theorem absolute_value_polynomial_bound_2 : nonarchimedean_coeff_matrix_entry_bound := by
  intro F _ v r n f j A wed_100 hA hf γ col
  have h_ne_zero_861 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * succ_mul_pow_self r n := by
    calc ∑ i, (col.1 i : ℕ) ≤ ∑ _i : Fin r, succ_mul_pow_self r n :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (col.1 i).isLt
      _ = r * succ_mul_pow_self r n := by simp
  have hentry := abs_coeff_mul_le wed_100 (pow_nonneg h_ne_zero_861 _) (pow_nonneg zero_le_one _)
    (coeff_prod_pow_le wed_100 f (fun i => (col.1 i : ℕ)) h_ne_zero_861 hf Finset.univ)
    (coeff_pow_seminorm_bounds wed_100 zero_le_one (variable_coeff_height_nonpos j) (col.2 : ℕ))
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))
  rw [one_pow, mul_one] at hentry
  exact hentry.trans (pow_le_pow_right₀ hA hsum)

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
