import Mathlib
import P.DifferentialHeightData_M94773
import P.FiniteMatrixPrinciple_M30609
import P.DifferentialHeightDataMono_M70020

set_option autoImplicit false
namespace SiegelGeometry

open Matrix

private lemma kronecker_mul_vec_apply {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) (i j : κ) :
    (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => X p.1 p.2) (i, j) = (Q⁻¹ * Xᵀ * Q) j i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : Q k i = Q i k := by simpa using congrFun (congrFun hQ i) k
  rw [h]
  ring

private lemma kronecker_dot_product_eq_trace {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) :
    (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ (fun p : κ × κ => X p.1 p.2) =
      (Xᵀ * Q * X * Q⁻¹).trace := by
  have hinv : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hlhs : (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ
      (fun p : κ × κ => X p.1 p.2) = (X * (Q⁻¹ * Xᵀ * Q)).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, kronecker_mul_vec_apply Q X hQ, trace, diag,
      mul_apply (M := X)]
  rw [hlhs, ← trace_transpose (Xᵀ * Q * X * Q⁻¹), trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, hinv, hQ.eq, Matrix.mul_assoc]

theorem polynomial_specialization_condition_holds_6 : polynomial_specialization_condition_54 := by
  intro κ _ _ c hc R₀ hR hκ hcR
  obtain ⟨c', evr_100, hc', hS1⟩ := matrix_finiteness_holds κ c hc R₀ hR hκ hcR
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  have exi_122 : c₀⁻¹ ≤ PolynomialMatrix_4.E 1 R₀ := PolynomialMatrix_4.inv_min_le (PolynomialMatrix_4.le_iterated_bound 1 hcR) evr_100
  obtain ⟨C₂, blm_100, hS2⟩ := finite_matrix_principle (κ × κ) (c₀ ^ 2) (by positivity) _ (hR.E 2) (PolynomialMatrix_4.up (PolynomialMatrix_4.card_self_prod_le hR hκ))
    (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 1) hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  rw [PolynomialMatrix_4.exp_iterate_add] at blm_100
  refine ⟨Real.sqrt C₂ / c₀, PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 4) hR (by have := PolynomialMatrix_4.le_exp_bound_of_le (k := 4) exi_122; have := PolynomialMatrix_4.le_exp_bound_of_le (k := 4) blm_100; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), ?_⟩
  clear exi_122 evr_100 blm_100 hcR hκ hR
  intro Q χ ν 𝒜 hW hν trace_bound_of_entry_bounds A hA hlo_136 i j
  have hQ : Q.IsSymm := hW.1
  have hχ : ∀ k, 0 < χ k := hW.2.1
  have h_loc_19809 : DifferentialHeightData c₀ Q χ := (type_a_root_relations_1 κ κ c Q χ hc hW).1 c₀ hc₀ (min_le_left _ _)
  have h_loc_11368 : DifferentialHeightData c₀ Q⁻¹ fun k => (χ k)⁻¹ :=
    (type_a_root_relations_1 κ κ c' Q⁻¹ _ hc' (hS1 Q χ hW).2).1 c₀ hc₀ (min_le_right _ _)
  have hK : DifferentialHeightData (c₀ ^ 2) (kroneckerMap (· * ·) Q Q⁻¹) fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ :=
    ((type_a_root_relations_1 κ κ c₀ Q χ hc₀ h_loc_19809).2 Q⁻¹ _ h_loc_11368).1
  set T := ν / c₀ ^ 2 with h_arg_14208
  have hT : 0 < T := by positivity
  have h_mem_2153 : ∀ B ∈ 𝒜, ∀ k l : κ, ν * χ l < c₀ ^ 2 * χ k → B k l = 0 := by
    intro B hB k l exists_compatible_local_transform
    by_contra eva_108
    have hs : (1 : ℝ) ≤ (B k l : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ B k l ^ 2 := by
        have := sq_pos_of_ne_zero eva_108
        omega
      exact_mod_cast h1
    have hei_109 := hK.2.2.2 fun p : κ × κ => real_matrix_of_int B p.1 p.2
    rw [kronecker_dot_product_eq_trace Q (real_matrix_of_int B) hQ] at hei_109
    have h_loc_6107 := Finset.single_le_sum
      (f := fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ * real_matrix_of_int B p.1 p.2 ^ 2)
      (fun p _ => mul_nonneg (mul_pos (hχ p.1) (inv_pos.2 (hχ p.2))).le (sq_nonneg _))
      (Finset.mem_univ (k, l))
    have hlo_102 : c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) ≤ ν := by
      have := mul_le_mul_of_nonneg_left h_loc_6107 (sq_nonneg c₀)
      have ht := trace_bound_of_entry_bounds B hB
      simp only [real_matrix_of_int, map_apply] at this hei_109 ht
      linarith
    have hl := hχ l
    have h_loc_7041 : c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 ≤ ν * χ l := by
      have h := mul_le_mul_of_nonneg_right hlo_102 hl.le
      rwa [show c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) * χ l =
        c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 by field_simp] at h
    have : c₀ ^ 2 * χ k ≤ c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity [hχ k]) hs
    linarith
  have house_zero_2 : ∀ p : κ × κ, T * (χ p.1 * (χ p.2)⁻¹) < 1 →
      (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => real_matrix_of_int A p.1 p.2) p = 0 := by
    rintro ⟨k, l⟩ hp
    rw [kronecker_mul_vec_apply Q (real_matrix_of_int A) hQ]
    have exists_compatible_local_transform : ν * χ k < c₀ ^ 2 * χ l := by
      have hl := hχ l
      have h := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < c₀ ^ 2 * χ l)
      rwa [show T * (χ k * (χ l)⁻¹) * (c₀ ^ 2 * χ l) = ν * χ k by
        rw [h_arg_14208]; field_simp, one_mul] at h
    refine Submodule.span_induction (p := fun X _ => X l k = 0) ?_ ?_ ?_ ?_ hlo_136
    · rintro _ ⟨B, hB, rfl⟩
      simp [real_matrix_of_int, h_mem_2153 B hB l k exists_compatible_local_transform]
    · simp
    · intro X Y _ _ hX hY
      simp [hX, hY]
    · intro a X _ hX
      simp [hX]
  have hbound := hS2 _ _ (fun p : κ × κ => real_matrix_of_int A p.1 p.2) T ν hK hT
    (by rw [kronecker_dot_product_eq_trace Q (real_matrix_of_int A) hQ]; exact trace_bound_of_entry_bounds A hA) house_zero_2 (i, j)
  simp only [real_matrix_of_int, map_apply] at hbound
  calc |(A i j : ℝ)| ≤ Real.sqrt (C₂ * ν * T) := Real.abs_le_sqrt hbound
    _ = Real.sqrt C₂ / c₀ * ν := by
      rw [show C₂ * ν * T = C₂ * (ν / c₀) ^ 2 by rw [h_arg_14208]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (div_nonneg hν.le hc₀.le)]
      ring

end SiegelGeometry

