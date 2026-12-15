import Mathlib
import P.ConjugateDualListCriterion_M65216

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma gaussian_moment_bound (k : ℕ) (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    t ^ k ≤ (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * t ^ 2) := by
  have h1 : 1 ≤ Real.exp (a * t ^ 2) := Real.one_le_exp (by positivity)
  have h2 : (a * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (a * t ^ 2) :=
    Real.pow_div_factorial_le_exp (x := a * t ^ 2) (hx := by positivity) (n := k)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hak : (0 : ℝ) < a ^ k := pow_pos ha k
  have h3 : t ^ (2 * k) ≤ (k.factorial : ℝ) / a ^ k * Real.exp (a * t ^ 2) := by
    rw [div_le_iff₀ hf, mul_pow, ← pow_mul] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hak]
    nlinarith [h2]
  have h4 : t ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_or_gt t 1 with h | h
    · have : t ^ k ≤ 1 := pow_le_one₀ ht h
      have : 0 ≤ t ^ (2 * k) := by positivity
      linarith
    · have : t ^ k ≤ t ^ (2 * k) := pow_le_pow_right₀ h.le (by omega)
      linarith
  rw [add_mul, one_mul]
  linarith

theorem continuous_archimedean_weight (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ) :
    Continuous (pow_dvd_of_mem_sup_span K A y) := by
  unfold pow_dvd_of_mem_sup_span
  fun_prop

theorem exists_gaussian_decay (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z, ‖pow_dvd_of_mem_sup_span K A y z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := by
  set k := A.card
  set S : ℝ := ∑ v, 1 / y v with h_loc_17124
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => (one_div_pos.2 (hy v)).le
  set m : ℝ := 1 / (1 + S) with h_arg_5314
  have hm : 0 < m := by positivity
  have h_loc_12911 : ∀ v, m ≤ y v := by
    intro v
    have h1 : 1 / y v ≤ S :=
      Finset.single_le_sum (f := fun v => 1 / y v) (fun w _ => (one_div_pos.2 (hy w)).le)
        (Finset.mem_univ v)
    have h2 : 1 / y v ≤ 1 + S := by linarith
    calc m = 1 / (1 + S) := rfl
      _ ≤ 1 / (1 / y v) := one_div_le_one_div_of_le (one_div_pos.2 (hy v)) h2
      _ = y v := by rw [one_div_one_div]
  set a : ℝ := Real.pi * m / 2 with h_loc_17518
  have ha : 0 < a := by positivity
  refine ⟨1 + (k.factorial : ℝ) / a ^ k, a, ha, fun z => ?_⟩
  unfold pow_dvd_of_mem_sup_span
  set E : ℝ := ∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 with h_loc_18443
  have number_field_polynomial_4 : ∀ v : {v : InfinitePlace K // v.IsReal}, 0 ≤ y v.1 * z.1 v ^ 2 := fun v => by
    have := hy v.1; positivity
  have double_block_equiv_1 : ∀ w : {w : InfinitePlace K // w.IsComplex}, 0 ≤ 2 * y w.1 * ‖z.2 w‖ ^ 2 :=
    fun w => by have := hy w.1; positivity
  have hs1 : 0 ≤ ∑ v, y v.1 * z.1 v ^ 2 := Finset.sum_nonneg fun v _ => number_field_polynomial_4 v
  have det_eq_weight_two_minor : 0 ≤ ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2 := Finset.sum_nonneg fun w _ => double_block_equiv_1 w
  have h_loc_1940 : 0 ≤ E := add_nonneg hs1 det_eq_weight_two_minor
  have h_loc_1323 : m * ‖z‖ ^ 2 ≤ E := by
    have hr : 0 ≤ Real.sqrt (E / m) := Real.sqrt_nonneg _
    have key : ‖z‖ ≤ Real.sqrt (E / m) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hr]
        intro v
        rw [Real.norm_eq_abs]
        apply Real.abs_le_sqrt
        rw [le_div_iff₀ hm]
        have h1 : y v.1 * z.1 v ^ 2 ≤ ∑ u, y u.1 * z.1 u ^ 2 :=
          Finset.single_le_sum (f := fun u => y u.1 * z.1 u ^ 2) (fun u _ => number_field_polynomial_4 u)
            (Finset.mem_univ v)
        have h3 : m * z.1 v ^ 2 ≤ y v.1 * z.1 v ^ 2 :=
          mul_le_mul_of_nonneg_right (h_loc_12911 v.1) (sq_nonneg _)
        nlinarith
      · rw [pi_norm_le_iff_of_nonneg hr]
        intro w
        rw [← abs_of_nonneg (norm_nonneg (z.2 w))]
        apply Real.abs_le_sqrt
        rw [le_div_iff₀ hm]
        have h1 : 2 * y w.1 * ‖z.2 w‖ ^ 2 ≤ ∑ u, 2 * y u.1 * ‖z.2 u‖ ^ 2 :=
          Finset.single_le_sum (f := fun u => 2 * y u.1 * ‖z.2 u‖ ^ 2) (fun u _ => double_block_equiv_1 u)
            (Finset.mem_univ w)
        have h3 : m * ‖z.2 w‖ ^ 2 ≤ y w.1 * ‖z.2 w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h_loc_12911 w.1) (sq_nonneg _)
        have h4 : 0 ≤ y w.1 * ‖z.2 w‖ ^ 2 := by have := hy w.1; positivity
        nlinarith
    have h5 := pow_le_pow_left₀ (norm_nonneg z) key 2
    rw [Real.sq_sqrt (div_nonneg h_loc_1940 hm.le), le_div_iff₀ hm] at h5
    linarith
  have height_bound_prod : ‖∏ v ∈ A, ((z.1 v : ℝ) : ℂ)‖ ≤ ‖z‖ ^ k := by
    rw [norm_prod]
    calc ∏ v ∈ A, ‖((z.1 v : ℝ) : ℂ)‖ ≤ ∏ _v ∈ A, ‖z‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => by
            rw [Complex.norm_real]
            exact (norm_le_pi_norm z.1 v).trans (norm_fst_le z))
      _ = ‖z‖ ^ k := Finset.prod_const _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ‖exp (-((Real.pi * E : ℝ) : ℂ))‖ = Real.exp (-(Real.pi * E)) := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  rw [norm_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have hpe : Real.exp (-(Real.pi * E)) ≤ Real.exp (-(2 * a) * ‖z‖ ^ 2) := by
    apply Real.exp_le_exp.2
    have : Real.pi * (m * ‖z‖ ^ 2) ≤ Real.pi * E :=
      mul_le_mul_of_nonneg_left h_loc_1323 Real.pi_pos.le
    rw [h_loc_17518]
    nlinarith
  have hlo_148 := gaussian_moment_bound k a ha ‖z‖ (norm_nonneg z)
  calc ‖∏ v ∈ A, ((z.1 v : ℝ) : ℂ)‖ * Real.exp (-(Real.pi * E))
      ≤ ‖z‖ ^ k * Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        mul_le_mul height_bound_prod hpe (Real.exp_pos _).le (by positivity)
    _ ≤ ((1 + (k.factorial : ℝ) / a ^ k) * Real.exp (a * ‖z‖ ^ 2)) *
          Real.exp (-(2 * a) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlo_148 (Real.exp_pos _).le
    _ = (1 + (k.factorial : ℝ) / a ^ k) * Real.exp (-a * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
