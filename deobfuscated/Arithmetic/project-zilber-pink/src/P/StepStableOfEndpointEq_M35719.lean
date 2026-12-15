import Mathlib
import P.ConjugateDualListCriterion_M65216
import P.IntegrableGaussianFourierKernel_M21635
import P.ComplexPhaseEqRealExp_M51098

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def real_place_factor (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) (x : ℝ) : ℂ :=
  (if v ∈ A then (x : ℂ) else 1) * exp (-((Real.pi * y v.1 * x ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (x * b.1 v) : ℝ) : ℂ) * I)

private noncomputable def linear_relation_space (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) (u : ℂ) : ℂ :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

private lemma step_stable_of_endpoint_eq (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b z : mixedSpace K) :
    pow_dvd_of_mem_sup_span K A y z * exp (-((2 * Real.pi * conjugate_dual_list_criterion K z b : ℝ) : ℂ) * I) =
      (∏ v, real_place_factor A y b v (z.1 v)) * ∏ w, linear_relation_space y b w (z.2 w) := by
  simp only [real_place_factor, linear_relation_space, pow_dvd_of_mem_sup_span, conjugate_dual_list_criterion]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, neg_add, ← Finset.sum_neg_distrib]
  ring

private lemma integrable_real_place_factor (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    Integrable (real_place_factor A y b v) := by
  by_cases h : v ∈ A
  · refine (integrable_mul_gaussian_fourier_kernel (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [real_place_factor, h, ite_true]
  · refine (integrable_gaussian_fourier_kernel (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [real_place_factor, h, ite_false, one_mul]

omit [NumberField K] in
private lemma integrable_complex_place_factor (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) : Integrable (linear_relation_space y b w) :=
  complex_phase_eq_real_exp (y w.1) (hy _) (b.2 w)

private lemma real_place_factor_fourier_formula (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    ∫ x, real_place_factor A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ)) := by
  by_cases h : v ∈ A
  · simp only [real_place_factor, h, ite_true]
    rw [fourier_gaussian_linear (y v.1) (hy _) (b.1 v)]
    have h32 : y v.1 ^ (-(3 : ℝ) / 2) = y v.1 ^ (-(1 : ℝ) / 2) * (y v.1)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) / 2 + (-1) by norm_num, Real.rpow_add (hy _),
        Real.rpow_neg_one]
    rw [h32]
    push_cast
    ring
  · simp only [real_place_factor, h, ite_false, one_mul]
    rw [integral_gaussian_fourier_kernel (y v.1) (hy _) (b.1 v)]

omit [NumberField K] in
private lemma complex_place_gaussian_integral (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ∫ u, linear_relation_space y b w u = (((2 * y w.1)⁻¹ : ℝ) : ℂ) *
      exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) :=
  complex_gaussian_fourier_integral (y w.1) (hy _) (b.2 w)

theorem translated_pairing_phase (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    Integrable fun z ↦ pow_dvd_of_mem_sup_span K A y z * exp (-((2 * Real.pi * conjugate_dual_list_criterion K z b : ℝ) : ℂ) * I) := by
  have h1 : Integrable (fun x : ({w : InfinitePlace K // w.IsReal} → ℝ) ↦ ∏ v, real_place_factor A y b v (x v)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun v ↦ integrable_real_place_factor A y hy b v)
  have h2 : Integrable (fun u : ({w : InfinitePlace K // w.IsComplex} → ℂ) ↦ ∏ w, linear_relation_space y b w (u w)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun w ↦ integrable_complex_place_factor y hy b w)
  have h3 := h1.mul_prod h2
  simp_rw [step_stable_of_endpoint_eq]
  exact h3

theorem mixed_fourier_constant_formula (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    mixed_space_transform K (pow_dvd_of_mem_sup_span K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        pow_dvd_of_mem_sup_span K A (fun v ↦ (y v)⁻¹) b := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (∏ v : {v : InfinitePlace K // v.IsReal},
        exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ))) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) =
      exp (-((Real.pi * (∑ v, (y v.1)⁻¹ * b.1 v ^ 2 + ∑ w, 2 * (y w.1)⁻¹ * ‖b.2 w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    push_cast
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : ∀ t : ℝ, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t ↦ by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hL : mixed_space_transform K (pow_dvd_of_mem_sup_span K A y) b =
      (∏ v, ∫ x, real_place_factor A y b v x) * ∏ w, ∫ u, linear_relation_space y b w u := by
    unfold mixed_space_transform
    simp_rw [step_stable_of_endpoint_eq]
    have := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
      (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
      (fun x ↦ ∏ v, real_place_factor A y b v (x v)) (fun u ↦ ∏ w, linear_relation_space y b w (u w))
    rw [integral_fintype_prod_volume_eq_prod (fun v ↦ real_place_factor A y b v),
      integral_fintype_prod_volume_eq_prod (fun w ↦ linear_relation_space y b w)] at this
    exact this
  rw [hL]
  simp only [real_place_factor_fourier_formula A y hy b, complex_place_gaussian_integral y hy b, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.prod_const]
  simp only [pow_dvd_of_mem_sup_span]
  rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  ring

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
