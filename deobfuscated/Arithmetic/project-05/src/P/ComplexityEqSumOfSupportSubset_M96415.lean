module
public import P.PrimeFactorCondition_M77324

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

private def integer_polynomial_complexity (g : ℤ[X]) : ℤ := ∑ i ∈ g.support, |g.coeff i|

private lemma complexity_eq_sum_of_support_subset_1 (g : ℤ[X]) {s : Finset ℕ} (h : g.support ⊆ s) :
    integer_polynomial_complexity g = ∑ i ∈ s, |g.coeff i| := by
  unfold integer_polynomial_complexity
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

private lemma integer_polynomial_complexity_nonneg (g : ℤ[X]) : 0 ≤ integer_polynomial_complexity g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma integer_polynomial_complexity_monomial (n : ℕ) (a : ℤ) : integer_polynomial_complexity (monomial n a) = |a| := by
  rw [complexity_eq_sum_of_support_subset_1 _ (support_monomial_subset n a), Finset.sum_singleton,
    coeff_monomial_same]

private lemma integer_polynomial_complexity_add_le (g h : ℤ[X]) :
    integer_polynomial_complexity (g + h) ≤ integer_polynomial_complexity g + integer_polynomial_complexity h := by
  classical
  rw [complexity_eq_sum_of_support_subset_1 _ (support_add (p := g) (q := h)),
    complexity_eq_sum_of_support_subset_1 g Finset.subset_union_left,
    complexity_eq_sum_of_support_subset_1 h Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

private lemma integer_polynomial_complexity_sum_le {ι : Type*} (t : Finset ι) (F : ι → ℤ[X]) :
    integer_polynomial_complexity (∑ k ∈ t, F k) ≤ ∑ k ∈ t, integer_polynomial_complexity (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [integer_polynomial_complexity]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (integer_polynomial_complexity_add_le _ _).trans (by linarith)

private lemma integer_polynomial_complexity_mul_le (g h : ℤ[X]) :
    integer_polynomial_complexity (g * h) ≤ integer_polynomial_complexity g * integer_polynomial_complexity h := by
  rw [mul_eq_sum_sum]
  refine (integer_polynomial_complexity_sum_le _ _).trans ?_
  rw [integer_polynomial_complexity, integer_polynomial_complexity, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def]
  refine (integer_polynomial_complexity_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integer_polynomial_complexity_monomial, abs_mul]

private lemma integer_polynomial_complexity_pow_le (g : ℤ[X]) (n : ℕ) :
    integer_polynomial_complexity (g ^ n) ≤ integer_polynomial_complexity g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, ← monomial_zero_left, integer_polynomial_complexity_monomial, abs_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (integer_polynomial_complexity_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (integer_polynomial_complexity_nonneg g))

private lemma complexity_prod_le (J : ℕ) (F : ℕ → ℤ[X]) :
    integer_polynomial_complexity (∏ i ∈ range J, F i) ≤ ∏ i ∈ range J, integer_polynomial_complexity (F i) := by
  induction J with
  | zero => rw [prod_range_zero, prod_range_zero, ← C_1, ← monomial_zero_left,
      integer_polynomial_complexity_monomial, abs_one]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (integer_polynomial_complexity_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (integer_polynomial_complexity_nonneg _))

private lemma complexity_translate_le (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {c : ℤ} (hc : 0 ≤ c) :
    integer_polynomial_complexity (f.comp (X + C c)) ≤ (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by
  have hXC : integer_polynomial_complexity (X + C c) ≤ 1 + c := by
    refine (integer_polynomial_complexity_add_le _ _).trans (le_of_eq ?_)
    rw [← monomial_one_one_eq_X, ← monomial_zero_left, integer_polynomial_complexity_monomial,
      integer_polynomial_complexity_monomial, abs_one, abs_of_nonneg hc]
  have h1 : (1 : ℤ) ≤ 1 + c := by linarith
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (integer_polynomial_complexity_sum_le _ _).trans ?_
  calc ∑ j ∈ f.support, integer_polynomial_complexity (C (f.coeff j) * (X + C c) ^ j)
      ≤ ∑ j ∈ f.support, (H : ℤ) * (1 + c) ^ f.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine (integer_polynomial_complexity_mul_le _ _).trans ?_
        rw [← monomial_zero_left, integer_polynomial_complexity_monomial]
        refine mul_le_mul (hf j) ?_ (integer_polynomial_complexity_nonneg _) (Nat.cast_nonneg _)
        exact ((integer_polynomial_complexity_pow_le _ _).trans
          (pow_le_pow_left₀ (integer_polynomial_complexity_nonneg _) hXC j)).trans
          (pow_le_pow_right₀ h1 (le_natDegree_of_mem_supp j hj))
    _ = (f.support.card : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (f.natDegree + 1 : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        have := Finset.card_le_card (supp_subset_range_natDegree_succ (p := f))
        rw [card_range] at this
        exact_mod_cast this
    _ = (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by ring

private lemma translate_ne_zero_and_nat_degree (f : ℤ[X]) (hf : f ≠ 0) (c : ℤ) :
    f.comp (X + C c) ≠ 0 ∧ (f.comp (X + C c)).natDegree = f.natDegree := by
  refine ⟨fun h => ?_, by rw [natDegree_comp, natDegree_X_add_C, mul_one]⟩
  have hlc := leadingCoeff_comp (p := f) (q := X + C c) (by rw [natDegree_X_add_C]; omega)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hlc
  exact leadingCoeff_ne_zero.mpr hf hlc.symm

theorem finite_prime_polynomial_estimate : polynomial_prime_distribution := by
  intro f H J l hf hH
  have exists_weighted_homogeneous_monic_relation : (integer_polynomial_transform f J l).natDegree = J * f.natDegree := by
    unfold integer_polynomial_transform
    rw [natDegree_prod _ _ fun i _ => (translate_ne_zero_and_nat_degree f hf _).1]
    simp_rw [(translate_ne_zero_and_nat_degree f hf _).2]
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨exists_weighted_homogeneous_monic_relation, ?_⟩
  have hsum : ∑ i ∈ range (J * f.natDegree + 1), |((integer_polynomial_transform f J l).coeff i : ℝ)| =
      ((integer_polynomial_complexity (integer_polynomial_transform f J l) : ℤ) : ℝ) := by
    rw [complexity_eq_sum_of_support_subset_1 _ (exists_weighted_homogeneous_monic_relation ▸ supp_subset_range_natDegree_succ), Int.cast_sum]
    simp_rw [Int.cast_abs]
  rw [hsum]
  have hbound :
      integer_polynomial_complexity (integer_polynomial_transform f J l) ≤ (polynomial_family_bound f.natDegree H J l : ℤ) := by
    unfold integer_polynomial_transform polynomial_family_bound
    refine (complexity_prod_le _ _).trans ?_
    calc ∏ i ∈ range J, integer_polynomial_complexity (f.comp (X + C ((i * l : ℕ) : ℤ)))
        ≤ ∏ _i ∈ range J,
            ((f.natDegree + 1) * H * ((J * l : ℕ) + 1) ^ f.natDegree : ℤ) := by
          refine Finset.prod_le_prod₀ (fun i _ => integer_polynomial_complexity_nonneg _) fun i hi => ?_
          refine (complexity_translate_le f H hH (Nat.cast_nonneg _)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm (1 : ℤ)]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : i * l ≤ J * l := Nat.mul_le_mul_right _ (mem_range.mp hi).le
          have : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by exact_mod_cast this
          linarith
      _ = _ := by rw [prod_const, card_range]; push_cast; ring
  exact_mod_cast hbound

end Corollaries_1.power_nonresonance
