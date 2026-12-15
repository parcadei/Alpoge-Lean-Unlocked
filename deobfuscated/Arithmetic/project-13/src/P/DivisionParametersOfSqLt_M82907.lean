import P.Bounded_M85888

noncomputable section
namespace w_arith.F
open NumberField UniqueFactorizationMonoid
open Ari_102.Pri_101.PrimeSupport_2 (ex exists_multiple_of_eigenvalue_mem coordinate_derivative_of_simple_root)

namespace IdealClass

theorem exists_normalized_algebraic_specialization {r v : ℕ} (wed_100 : 0 < v) (h : v ≤ r ^ 2) : ex r (exists_multiple_of_eigenvalue_mem r v) = v ∧
    coordinate_derivative_of_simple_root r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => wed_100.ne' (congrArg Fin.val e)
  simp only [ex, exists_multiple_of_eigenvalue_mem, coordinate_derivative_of_simple_root, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem division_parameters_of_sq_lt {r v : ℕ} (h : r ^ 2 < v) : ex r (exists_multiple_of_eigenvalue_mem r v) = r ∧ coordinate_derivative_of_simple_root r v = v / r := by
  simp only [ex, exists_multiple_of_eigenvalue_mem, coordinate_derivative_of_simple_root, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem specialization_product_le {r v : ℕ} (wed_100 : 0 < v) : ex r (exists_multiple_of_eigenvalue_mem r v) * coordinate_derivative_of_simple_root r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(exists_normalized_algebraic_specialization wed_100 h).2, (exists_normalized_algebraic_specialization wed_100 h).1, mul_one]
  · rw [(division_parameters_of_sq_lt h).2, (division_parameters_of_sq_lt h).1]
    exact Nat.mul_div_le v r

theorem specialization_multiplicity_formula {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (wed_100 : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (exists_multiple_of_eigenvalue_mem r v) : ℝ) - 1) * coordinate_derivative_of_simple_root r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(exists_normalized_algebraic_specialization wed_100 h).2, (exists_normalized_algebraic_specialization wed_100 h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(division_parameters_of_sq_lt h).2, (division_parameters_of_sq_lt h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def exists_iterate_factorization (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with exists_multiple_of_eigenvalue_mem r ((normalizedFactors I).count P) = j,
    P ^ coordinate_derivative_of_simple_root r ((normalizedFactors I).count P)

theorem factor_count_pos {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem abs_norm_factor_ne_zero {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

theorem log_abs_norm_prod_pow (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem prod_normalized_factor_powers {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem prod_grouped_prime_powers (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, exists_iterate_factorization r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (exists_multiple_of_eigenvalue_mem r ((normalizedFactors I).count P)) * coordinate_derivative_of_simple_root r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => exists_multiple_of_eigenvalue_mem r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [exists_iterate_factorization, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem log_norm_grouped_ideal (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (exists_iterate_factorization r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with exists_multiple_of_eigenvalue_mem r ((normalizedFactors I).count P) = j,
        (coordinate_derivative_of_simple_root r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [exists_iterate_factorization]
  exact log_abs_norm_prod_pow _ _ fun P hP => abs_norm_factor_ne_zero (Finset.mem_filter.1 hP).1

end IdealClass

open IdealClass in
theorem multivariate_polynomial_condition_holds_2 : place_mv_polynomial_condition := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨exists_iterate_factorization r I, ?_, ?_⟩
  · rw [prod_grouped_prime_powers]
    conv_rhs => rw [← prod_normalized_factor_powers hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (specialization_product_le (factor_count_pos hP))
  · have h_loc_15716 : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← prod_normalized_factor_powers hI]
      exact log_abs_norm_prod_pow _ _ fun P hP => abs_norm_factor_ne_zero hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (exists_iterate_factorization r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (exists_multiple_of_eigenvalue_mem r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((coordinate_derivative_of_simple_root r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [log_norm_grouped_ideal, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => exists_multiple_of_eigenvalue_mem r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, h_loc_15716, log_ideal_norm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := specialization_multiplicity_formula hr1 (factor_count_pos hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

end w_arith.F
