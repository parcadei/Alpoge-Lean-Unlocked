import Mathlib
import P.DifferentialHeightData_M94773
import P.CoordinateDegreeHolds_M79144
import P.PairedCoordinateLocus_M29481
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

theorem arithmetic_polynomial_estimate : obs_100 := by
  intro κ _ _ c hc
  obtain ⟨c', hc', hS1⟩ := coordinate_degree_holds κ c hc
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  obtain ⟨C₂, hS2⟩ := paired_coordinate_locus_2 (κ × κ) (c₀ ^ 2) (by positivity)
  refine ⟨Real.sqrt C₂ / c₀, ?_⟩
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
