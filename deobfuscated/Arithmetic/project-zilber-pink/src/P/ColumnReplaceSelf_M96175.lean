import Mathlib
import P.FieldRangeLeOfRatiosGenerate_M36557

set_option autoImplicit false

namespace finite_scale_index.polynomial_differential_condition_15

open Matrix

section
variable {e r : ℕ}

def matrix_column (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → ℂ := fun i => m i j

noncomputable def coordinate_variation (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → Fin r → ℂ :=
  fun i k => if k = j then
    -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m) k') / z (matrix_column j m) j
    else m i k

theorem of_mul_vec_apply (c : Fin e → Fin r → ℂ) (w : Fin r → ℂ) (i : Fin e) :
    (Matrix.of c *ᵥ w) i = ∑ k, c i k * w k := by
  simp [Matrix.mulVec, dotProduct]

theorem sum_masked_eq_sum_sub_term (a w : Fin r → ℂ) (j : Fin r) :
    ∑ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' = ∑ k', a k' * w k' - a j * w j := by
  have h : ∀ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' =
      a k' * w k' - (if k' = j then a j * w j else 0) := by
    intro k'; by_cases hk : k' = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k' _ => h k'), Finset.sum_sub_distrib]
  simp

theorem column_replace_self (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ) :
    matrix_column j (fun i k => if k = j then v i else c i k) = v := by
  funext i; simp [matrix_column]

theorem recover_matrix_of_kernel_relation (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ)
    (h_loc_114 : z v j ≠ 0) (hcz : Matrix.of c *ᵥ z v = 0) :
    coordinate_variation z j (fun i k => if k = j then v i else c i k) = c := by
  funext i k
  simp only [coordinate_variation, column_replace_self]
  by_cases hk : k = j
  · subst hk
    simp only [eq_self_iff_true, if_true]
    have h1 := congrFun hcz i
    rw [of_mul_vec_apply, Pi.zero_apply] at h1
    have h2 : ∑ k', (if k' = k then (0:ℂ) else 1) * (if k' = k then v i else c i k') * z v k' =
        ∑ k', (if k' = k then (0:ℂ) else 1) * c i k' * z v k' := by
      apply Finset.sum_congr rfl; intro k' _; by_cases h : k' = k <;> simp [h]
    rw [h2, sum_masked_eq_sum_sub_term (c i) (z v) k, h1, zero_sub, neg_neg, mul_div_assoc, div_self h_loc_114, mul_one]
  · simp [hk]

theorem column_replacement_formula (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ) (t : ℂ) :
    coordinate_variation z j (m + t • fun i k => if k = j then ξ i else 0) =
      fun i k => if k = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m + t • ξ) k') /
        z (matrix_column j m + t • ξ) j else m i k := by
  have hcol : matrix_column j (m + t • fun i k => if k = j then ξ i else 0) = matrix_column j m + t • ξ := by
    funext i; simp [matrix_column]
  funext i k
  simp only [coordinate_variation, hcol]
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true]
    congr 2
    apply Finset.sum_congr rfl; intro k' _
    by_cases h : k' = j <;> simp [h]
  · simp [hk]

theorem differentiable_at_column_reconstruction (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_mem_2487 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (wed_100 : matrix_column j m ∈ Ω)
    (h_loc_114 : z (matrix_column j m) j ≠ 0) : DifferentiableAt ℂ (coordinate_variation z j) m := by
  have hcol : DifferentiableAt ℂ (matrix_column (e := e) j) m := by
    unfold matrix_column; fun_prop
  have bounded_integral_weighted_coeff : DifferentiableAt ℂ (fun m => z (matrix_column j m)) m :=
    (hz.differentiableAt (h_mem_2487.mem_nhds wed_100)).comp m hcol
  have integral_linear_independence : ∀ k', DifferentiableAt ℂ (fun m => z (matrix_column j m) k') m :=
    fun k' => differentiableAt_pi.mp bounded_integral_weighted_coeff k'
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro k
  by_cases hk : k = j
  · simp only [coordinate_variation, hk, eq_self_iff_true, if_true, div_eq_mul_inv]
    have hs : DifferentiableAt ℂ (fun m : Fin e → Fin r → ℂ =>
        ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m) k') m :=
      DifferentiableAt.fun_sum fun k' _ => ((differentiableAt_const _).mul (by fun_prop)).mul (integral_linear_independence k')
    exact hs.neg.mul ((integral_linear_independence j).inv h_loc_114)
  · simp only [coordinate_variation, hk, if_false]
    fun_prop

theorem differentiable_column_chart (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_mem_2487 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (wed_100 : matrix_column j m ∈ Ω) (h_loc_114 : z (matrix_column j m) j ≠ 0)
    (exists_det_difference_representation : Matrix.of (coordinate_variation z j m) *ᵥ fderiv ℂ z (matrix_column j m) ξ = 0) :
    HasDerivAt (fun t : ℂ => coordinate_variation z j (m + t • fun i k => if k = j then ξ i else 0)) 0 0 := by
  have h_diff_64 : HasFDerivAt z (fderiv ℂ z (matrix_column j m)) (matrix_column j m) :=
    (hz.differentiableAt (h_mem_2487.mem_nhds wed_100)).hasFDerivAt
  have h_loc_17868 : HasDerivAt (fun t : ℂ => matrix_column j m + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const ξ).const_add (matrix_column j m)
  have int_109 : HasDerivAt (fun t : ℂ => z (matrix_column j m + t • ξ)) (fderiv ℂ z (matrix_column j m) ξ) 0 :=
    h_diff_64.comp_hasDerivAt_of_eq 0 h_loc_17868 (by simp)
  have h_lt_1098 : ∀ k', HasDerivAt (fun t : ℂ => z (matrix_column j m + t • ξ) k') (fderiv ℂ z (matrix_column j m) ξ k') 0 :=
    fun k' => hasDerivAt_pi.mp int_109 k'
  rw [funext (column_replacement_formula z j m ξ)]
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro k
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true, Pi.zero_apply]
    have hN : HasDerivAt (fun t : ℂ => ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m + t • ξ) k')
        (∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (matrix_column j m) ξ k') 0 :=
      HasDerivAt.fun_sum (fun k' _ => (h_lt_1098 k').const_mul _)
    have h_loc_8439 : z (matrix_column j m + (0:ℂ) • ξ) j ≠ 0 := by simpa using h_loc_114
    have hq := HasDerivAt.div
      (c := fun t : ℂ => -∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m + t • ξ) k')
      (d := fun t : ℂ => z (matrix_column j m + t • ξ) j) hN.neg (h_lt_1098 j) h_loc_8439
    beta_reduce at hq
    refine hq.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have h1 := congrFun exists_det_difference_representation i
    rw [of_mul_vec_apply, Pi.zero_apply] at h1
    have h2 : ∀ k', coordinate_variation z j m i k' * fderiv ℂ z (matrix_column j m) ξ k' =
        (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (matrix_column j m) ξ k' +
        (if k' = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m) k') /
          z (matrix_column j m) j * fderiv ℂ z (matrix_column j m) ξ j else 0) := by
      intro k'; by_cases h : k' = j
      · subst h; simp [coordinate_variation]
      · simp [coordinate_variation, h]
    rw [Finset.sum_congr rfl (fun k' _ => h2 k'), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [div_eq_zero_iff]; left
    have e1 : -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m) k') / z (matrix_column j m) j *
        fderiv ℂ z (matrix_column j m) ξ j * z (matrix_column j m) j =
        -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrix_column j m) k') * fderiv ℂ z (matrix_column j m) ξ j := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h_loc_114]
    linear_combination (-z (matrix_column j m) j) * h1 + e1
  · simp only [hk, if_false, Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem column_chart_derivative (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_mem_2487 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (wed_100 : matrix_column j m ∈ Ω) (h_loc_114 : z (matrix_column j m) j ≠ 0)
    (exists_det_difference_representation : Matrix.of (coordinate_variation z j m) *ᵥ fderiv ℂ z (matrix_column j m) ξ = 0) :
    fderiv ℂ (coordinate_variation z j) m (fun i k => if k = j then ξ i else 0) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => m + t • fun i k => if k = j then ξ i else 0)
      (fun i k => if k = j then ξ i else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (fun i k => if k = j then ξ i else (0:ℂ))).const_add m
  have h1 : HasDerivAt (fun t : ℂ => coordinate_variation z j (m + t • fun i k => if k = j then ξ i else 0))
      (fderiv ℂ (coordinate_variation z j) m (fun i k => if k = j then ξ i else 0)) 0 :=
    (differentiable_at_column_reconstruction z Ω h_mem_2487 hz j m wed_100 h_loc_114).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (differentiable_column_chart z Ω h_mem_2487 hz j m ξ wed_100 h_loc_114 exists_det_difference_representation)

end

theorem finite_differential : differential_operator_continuity_condition := by
  intro e r Ω z h_mem_2487 hz
  let S : Fin r → Set (Fin e → Fin r → ℂ) := fun j => {m | matrix_column j m ∈ Ω ∧ z (matrix_column j m) j ≠ 0 ∧
    ∃ ξ : Fin e → ℂ, ξ ≠ 0 ∧ Matrix.of (coordinate_variation z j m) *ᵥ fderiv ℂ z (matrix_column j m) ξ = 0}
  have h_loc_13536 : ∀ j, (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (coordinate_variation z j '' S j) = 0 := by
    intro j
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun m => (fderiv ℂ (coordinate_variation z j) m).restrictScalars ℝ) (fun m hm => ?_) (fun m hm => ?_)
    · exact ((differentiable_at_column_reconstruction z Ω h_mem_2487 hz j m hm.1 hm.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · obtain ⟨wed_100, h_loc_114, ξ, hξ, exists_det_difference_representation⟩ := hm
      show LinearMap.det ((fderiv ℂ (coordinate_variation z j) m).restrictScalars ℝ :
        (Fin e → Fin r → ℂ) →ₗ[ℝ] (Fin e → Fin r → ℂ)) = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨fun i k => if k = j then ξ i else 0, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        exact column_chart_derivative z Ω h_mem_2487 hz j m ξ wed_100 h_loc_114 exists_det_difference_representation
      · intro h0; apply hξ; funext i
        have := congrFun (congrFun h0 i) j
        simpa using this
  have hB : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (⋃ j, coordinate_variation z j '' S j) = 0 := MeasureTheory.measure_iUnion_null h_loc_13536
  have hD : Dense (⋃ j, coordinate_variation z j '' S j)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (MeasureTheory.Measure.interior_eq_empty_of_null hB)
  refine hD.mono ?_
  intro c hc v wed_100 bounded_specialize_integer_variables hcz ξ hξ
  by_contra eva_108
  obtain ⟨j, hj⟩ : ∃ j, z v j ≠ 0 := by
    by_contra h; push_neg at h; exact bounded_specialize_integer_variables (funext h)
  refine hc (Set.mem_iUnion.mpr ⟨j, fun i k => if k = j then v i else c i k, ⟨?_, ?_, ξ, eva_108, ?_⟩,
    recover_matrix_of_kernel_relation z j c v hj hcz⟩)
  · rw [column_replace_self]; exact wed_100
  · rw [column_replace_self]; exact hj
  · rw [recover_matrix_of_kernel_relation z j c v hj hcz, column_replace_self]; exact hξ

end finite_scale_index.polynomial_differential_condition_15
