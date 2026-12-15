module
public import P.UniformPolynomialBoundOfGrowth_M76072
public import P.DerivationNeZeroOfTranscendental_M28986

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial Corollaries_1.Curves_1

section Valuation

variable {K : Type} [Field K] {O : ValuationSubring K}

private theorem inv_mem_of_valuation_eq_one {x : K} (h : O.valuation x = 1) : x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]

private theorem valuation_lt_one_of_inv_not_mem {x : K} (hx : x ∈ O) (hx' : x⁻¹ ∉ O) :
    O.valuation x < 1 :=
  lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hx) fun h => hx' (inv_mem_of_valuation_eq_one h)

variable {k : Type} [Field k] [Algebra k K]

private theorem aeval_mem_of_integral_coeffs (hk : ∀ c : k, algebraMap k K c ∈ O) {u : K} (hu : u ∈ O)
    (g : k[X]) : aeval u g ∈ O := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hu n)

private theorem valuation_map_eq_one_of_eq_one (hk : ∀ c : k, algebraMap k K c ∈ O) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k K c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (hk c)) ?_
  have h := (O.valuation_le_one_iff _).2 (hk c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have h0 : O.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h

end Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem exists_integral_differential_factor [CharZero k] {O : ValuationSubring K}
    (hk : ∀ c : k, algebraMap k K c ∈ O) {f : k[X]} {t y : K} (hf : Squarefree f)
    (hy : y ^ 2 = aeval t f) (hy0 : y ≠ 0) (ht : t ∈ O) : ∃ c ∈ O, ∃ u ∈ O, t * c ∈ O ∧
      y⁻¹ • KaehlerDifferential.D k K t = c • KaehlerDifferential.D k K u := by
  by_cases hyi : y⁻¹ ∈ O
  · exact ⟨y⁻¹, hyi, t, ht, mul_mem ht hyi, rfl⟩
  have h_mem_1530 : y ∈ O := (O.mem_or_inv_mem y).resolve_right hyi
  obtain ⟨A, B, hAB⟩ : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.2 hf
  have h_loc_20517 := congrArg (aeval t) hAB
  rw [map_add, map_mul, map_mul, map_one] at h_loc_20517
  have h_finite_2 : O.valuation (aeval t A * aeval t f) < 1 := by
    rw [map_mul, ← hy, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hk ht A))).trans_lt
      (pow_lt_one₀ zero_le (valuation_lt_one_of_inv_not_mem h_mem_1530 hyi) two_ne_zero)
  have he : O.valuation (aeval t B * aeval t (derivative f)) = 1 := by
    refine (O.valuation.map_eq_of_sub_lt ?_).trans (map_one _)
    rwa [map_one, show aeval t B * aeval t (derivative f) - 1 = -(aeval t A * aeval t f) by
      linear_combination h_loc_20517, Valuation.map_neg]
  have he0 : aeval t B * aeval t (derivative f) ≠ 0 := fun h => by simp [h] at he
  have hD : (aeval t B * aeval t (derivative f)) • KaehlerDifferential.D k K t =
      (aeval t B * (2 * y)) • KaehlerDifferential.D k K y := by
    rw [mul_smul, ← Derivation.map_aeval, ← hy, sq, Derivation.leibniz, mul_smul, two_mul,
      add_smul]
  have hc : 2 * aeval t B * (aeval t B * aeval t (derivative f))⁻¹ ∈ O :=
    mul_mem (mul_mem (by simp) (aeval_mem_of_integral_coeffs hk ht B)) (inv_mem_of_valuation_eq_one he)
  refine ⟨_, hc, y, h_mem_1530, mul_mem ht hc, ?_⟩
  rw [← inv_smul_smul₀ he0 (KaehlerDifferential.D k K t), hD, smul_smul, smul_smul]
  congr 1
  field_simp

private theorem exists_local_differential_factor {O : ValuationSubring K}
    (hk : ∀ c : k, algebraMap k K c ∈ O) {f : k[X]} {t y : K} (hf : f.natDegree = 6)
    (hy : y ^ 2 = aeval t f) (ht : t ∉ O) : ∃ c ∈ O, ∃ u ∈ O, t * c ∈ O ∧
      y⁻¹ • KaehlerDifferential.D k K t = c • KaehlerDifferential.D k K u := by
  have hu : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
  have exc_101 : t ≠ 0 := by rintro rfl; exact ht O.zero_mem
  have eq_zero_of_rat_mul_integral : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hf)
  have exists_norm_reduction : (y * t⁻¹ ^ 3) ^ 2 = aeval t⁻¹ (reflect 6 f) := by
    rw [← IntegralIntermediateField_2.aeval_reflect_inv exc_101 hf.le, ← hy]
    ring
  have h_loc_12697 : aeval t⁻¹ (reflect 6 f) - algebraMap k K f.leadingCoeff =
      t⁻¹ * aeval t⁻¹ (reflect 6 f).divX := by
    conv_lhs => rw [← X_mul_divX_add (reflect 6 f)]
    simp [coeff_reflect, leadingCoeff, hf]
  have hR : O.valuation (aeval t⁻¹ (reflect 6 f)) = 1 := by
    refine (O.valuation.map_eq_of_sub_lt ?_).trans (valuation_map_eq_one_of_eq_one hk eq_zero_of_rat_mul_integral)
    rw [h_loc_12697, map_mul, valuation_map_eq_one_of_eq_one hk eq_zero_of_rat_mul_integral]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hk hu _))).trans_lt
      (valuation_lt_one_of_inv_not_mem hu (by rwa [inv_inv]))
  have hw : (y * t⁻¹ ^ 3)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff]
    refine (pow_le_one_iff two_ne_zero).1 ?_
    rw [← map_pow, inv_pow, exists_norm_reduction, map_inv₀, hR, inv_one]
  have h_loc_9617 : KaehlerDifferential.D k K t = (-t ^ 2) • KaehlerDifferential.D k K t⁻¹ := by
    rw [Derivation.leibniz_inv, smul_smul, neg_mul_neg, ← mul_pow, mul_inv_cancel₀ exc_101, one_pow,
      one_smul]
  refine ⟨-(t⁻¹ * (y * t⁻¹ ^ 3)⁻¹), neg_mem (mul_mem hu hw), t⁻¹, hu, ?_, ?_⟩
  · rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ exc_101, one_mul]
    exact neg_mem hw
  · rw [h_loc_9617, smul_smul]
    congr 1
    field_simp

theorem field_algebra_condition_9 : polynomial_field_condition_1 := by
  intro k K _ _ _ _ f t y hf exists_weighted_homogeneous_monic_relation hy hy0
  have key (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O) :
      ∃ c ∈ O, ∃ u ∈ O, t * c ∈ O ∧
        y⁻¹ • KaehlerDifferential.D k K t = c • KaehlerDifferential.D k K u := by
    by_cases ht : t ∈ O
    · exact exists_integral_differential_factor hk hf hy hy0 ht
    · exact exists_local_differential_factor hk exists_weighted_homogeneous_monic_relation hy ht
  constructor <;> simp only [Curves_1.plane_parametrization_condition, joint_arithmetic_bounds, Submodule.mem_iInf] <;> intro O hk <;>
    obtain ⟨c, hc, u, hu, htc, h⟩ := key O hk <;> apply Submodule.subset_span
  · exact ⟨c, hc, u, hu, h⟩
  · exact ⟨t * c, htc, u, hu, by rw [mul_smul, h, smul_smul]⟩

end Corollaries_1.ArithmeticHeights_1
