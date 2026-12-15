import P.NumberFieldCoordinateConditions_M79544
noncomputable section
namespace w_arith.EffectiveForm_1
namespace AdjoinedCoordinates
open MvPolynomial V.SchemeSetting_1 SearchHeights_1

theorem prepend_zero_index {R : Type} (a : R) (x : ℕ → R) : bound_of_adjoint_spectral_condition a x 0 = a := rfl

theorem prepend_succ {R : Type} (a : R) (x : ℕ → R) (n : ℕ) : bound_of_adjoint_spectral_condition a x (n + 1) = x n := rfl

theorem get_default_map_range {β : Type} (n i : ℕ) (f : ℕ → β) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem get_default_range_map (n i : ℕ) (f : ℕ → Sea_100) (hi : ¬i < n) : ((List.range n).map f).getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, hi]

end AdjoinedCoordinates
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 AdjoinedCoordinates

theorem dedekind_ideal_condition_of_smooth_frame : finite_span_bound_3 := by
  intro growth_duality_hypotheses_of_size_bounds tendsto_coeff_sum_smul out E x hs
  classical
  obtain ⟨n, D, auxiliary_coefficient_polynomial, R, hD, hlo_168⟩ := lie_word_functional_of_index_bounds tendsto_coeff_sum_smul E x hs
  let h := growth_duality_hypotheses_of_size_bounds.code
  let exists_partial_specialization_lift : ℕ → MvPolynomial ℕ ℤ := fun j => X (2 * j)
  let e1 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 1 - 1
  let e2 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 3 ^ (n + 1) +
    ∑ k ∈ Finset.range (n + 1), rename (2 * ·) (auxiliary_coefficient_polynomial k) * X 3 ^ k
  let V : ℕ → MvPolynomial ℕ ℤ := homogeneous_relation_matrix exists_partial_specialization_lift fun i => if i < exists_uniform_lattice_bound_1 E then aeval (bound_of_adjoint_spectral_condition (X 3) exists_partial_specialization_lift) (R i) * X 1 else 0
  let spe_100 : MvPolynomial ℕ ℤ := ∑ l ∈ Finset.range E.length, (E.getD l []).val V * X (2 * (l + 3) + 1) - 1
  let EB : List Sea_100 := [search_of_bombieri_lang h e1, search_of_bombieri_lang h e2, search_of_bombieri_lang h spe_100]
  let h_loc_21586 : (ℕ → ℂ) → (ℕ → ℂ) → Sea_100 → ℂ := fun x' y c =>
    c.val (homogeneous_relation_matrix x' fun i => if i < exists_uniform_lattice_bound_1 E then aeval (bound_of_adjoint_spectral_condition (y 1) x') (R i) * y 0 else 0)
  have key : ∀ x' y : ℕ → ℂ, (∀ c ∈ EB, c.val (exists_iterate_close_to_constant x' y) = 0) ↔
      (aeval x' D * y 0 - 1 = 0 ∧
        aeval x' D * y 1 ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (auxiliary_coefficient_polynomial k) * y 1 ^ k = 0 ∧
        ∑ l ∈ Finset.range E.length, h_loc_21586 x' y (E.getD l []) * y (l + 3) - 1 = 0) := by
    intro x' y
    have hdb : ∀ P : MvPolynomial ℕ ℤ, aeval (exists_iterate_close_to_constant x' y) (rename (2 * ·) P) = aeval x' P := fun P => by
      have e : (exists_iterate_close_to_constant x' y ∘ fun j => 2 * j) = x' := funext fun j => interleave_even_1 x' y j
      rw [aeval_rename, e]
    have h1 : exists_iterate_close_to_constant x' y 1 = y 0 := interleave_odd x' y 0
    have h3 : exists_iterate_close_to_constant x' y 3 = y 1 := interleave_odd x' y 1
    have hcons : (fun i => aeval (exists_iterate_close_to_constant x' y) (bound_of_adjoint_spectral_condition (X 3) exists_partial_specialization_lift i)) = bound_of_adjoint_spectral_condition (y 1) x' := by
      funext s
      cases s with
      | zero => simp only [prepend_zero_index, aeval_X, h3]
      | succ s => simp only [prepend_succ, exists_partial_specialization_lift, aeval_X, interleave_even_1]
    have hh : ∀ p : MvPolynomial ℕ ℤ, aeval (exists_iterate_close_to_constant x' y) (aeval (bound_of_adjoint_spectral_condition (X 3) exists_partial_specialization_lift) p) = aeval (bound_of_adjoint_spectral_condition (y 1) x') p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, aeval_X]
        exact congrArg _ (congrFun hcons i)
    have hV : ∀ t, aeval (exists_iterate_close_to_constant x' y) (V t) =
        homogeneous_relation_matrix x' (fun i => if i < exists_uniform_lattice_bound_1 E then aeval (bound_of_adjoint_spectral_condition (y 1) x') (R i) * y 0 else 0) t := by
      intro t
      simp only [V, homogeneous_relation_matrix]
      split_ifs with ht hi
      · simp only [exists_partial_specialization_lift, aeval_X, interleave_even_1]
      · rw [map_mul, aeval_X, h1]
        rw [hh]
      · simp
    have hc : ∀ c : Sea_100, aeval (exists_iterate_close_to_constant x' y) (c.val V) = h_loc_21586 x' y c := fun c => by
      rw [← val_map_ring_hom (aeval (R := ℤ) (exists_iterate_close_to_constant x' y))]
      exact congrArg (fun v => c.val v) (funext hV)
    simp only [EB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, polynomial_expression_eval]
    simp only [e1, e2, spe_100, map_sub, map_add, map_mul, map_pow, map_sum, map_one, aeval_X, hdb, h1, h3,
      interleave_odd, hc]
  obtain ⟨A, d2, hA, has_deriv_at_linear_mul_difference, h_loc_11894⟩ := out EB x (by
    rintro ⟨y, hy⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (key x y).mp hy
    have hy0 : y 0 = (aeval x D)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp shifted_commutator_sandwich_eq_zero)
    have hE := hlo_168 (y 1) mul_106
    have hz : ∀ l ∈ Finset.range E.length, h_loc_21586 x y (E.getD l []) * y (l + 3) = 0 := by
      intro l hl
      have hmem : E.getD l [] ∈ E := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]
        exact List.getElem_mem _
      have := hE _ hmem
      rw [show h_loc_21586 x y (E.getD l []) = 0 from ?_, zero_mul]
      rw [← this, different_bound]
      simp only [h_loc_21586, hy0, div_eq_mul_inv]
    rw [Finset.sum_eq_zero hz, zero_sub] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    exact one_ne_zero (neg_eq_zero.mp ad_mul_vec_eq_inclusion_mul_ad_mul_projection))
  let regularity_along_line : MvPolynomial ℕ ℤ := d2.val X
  have h_loc_21917 : ∀ v : ℕ → ℂ, d2.val v = aeval v regularity_along_line := fun v => val_174 v d2
  refine ⟨A, (List.range (n + 1)).map (fun k => search_of_bombieri_lang h (auxiliary_coefficient_polynomial k * regularity_along_line)),
    (List.range (exists_uniform_lattice_bound_1 E)).map (fun i => search_of_bombieri_lang h (R i * rename Nat.succ regularity_along_line)), search_of_bombieri_lang h (D * regularity_along_line), n, hA, ?_, ?_⟩
  · rw [polynomial_expression_eval, map_mul, ← h_loc_21917]
    exact mul_ne_zero hD has_deriv_at_linear_mul_difference
  intro x' hA' hd' θ hθ c hc
  rw [polynomial_expression_eval, map_mul] at hd'
  have hD' : aeval x' D ≠ 0 := left_ne_zero_of_mul hd'
  have h_le_8625 : aeval x' regularity_along_line ≠ 0 := right_ne_zero_of_mul hd'
  have exists_mvpolynomial_of_bivariate : aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (auxiliary_coefficient_polynomial k) * θ ^ k = 0 := by
    rw [polynomial_expression_eval, map_mul, weighted_multiindex_sum] at hθ
    have e : ∑ i ∈ Finset.range (n + 1),
        (((List.range (n + 1)).map fun k => search_of_bombieri_lang h (auxiliary_coefficient_polynomial k * regularity_along_line)).getD i []).val x' * θ ^ i =
          aeval x' regularity_along_line * ∑ k ∈ Finset.range (n + 1), aeval x' (auxiliary_coefficient_polynomial k) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [get_default_map_range _ _ _ _ (Finset.mem_range.mp hi), polynomial_expression_eval, map_mul]
      ring
    rw [e] at hθ
    have : aeval x' regularity_along_line * (aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (auxiliary_coefficient_polynomial k) * θ ^ k) = 0 := by
      rw [← hθ]; ring
    exact (mul_eq_zero.mp this).resolve_left h_le_8625
  have h_loc_24996 : (fun i => (((List.range (exists_uniform_lattice_bound_1 E)).map fun i => search_of_bombieri_lang h (R i * rename Nat.succ regularity_along_line)).getD i []).val
      (bound_of_adjoint_spectral_condition θ x') / (search_of_bombieri_lang h (D * regularity_along_line)).val x') =
        fun i => if i < exists_uniform_lattice_bound_1 E then aeval (bound_of_adjoint_spectral_condition θ x') (R i) * (aeval x' D)⁻¹ else 0 := by
    funext i
    by_cases hi : i < exists_uniform_lattice_bound_1 E
    · simp only [hi, ↓reduceIte]
      rw [get_default_map_range _ _ _ _ hi, polynomial_expression_eval, polynomial_expression_eval, map_mul, map_mul, aeval_rename]
      have e : (bound_of_adjoint_spectral_condition θ x' ∘ Nat.succ) = x' := rfl
      rw [e]
      field_simp
    · simp only [hi, ↓reduceIte]
      rw [get_default_range_map _ _ _ hi]
      simp [Sea_100.val]
  rw [h_loc_24996]
  by_contra eva_108
  obtain ⟨l, hl, hlc⟩ := List.mem_iff_getElem.mp hc
  let commuting_span_involution_bound : ℂ := c.val (exists_iterate_close_to_constant x' fun i => if i < exists_uniform_lattice_bound_1 E then aeval (bound_of_adjoint_spectral_condition θ x') (R i) * (aeval x' D)⁻¹ else 0)
  let y : ℕ → ℂ := fun t => if t = 0 then (aeval x' D)⁻¹ else if t = 1 then θ else if t = l + 3 then commuting_span_involution_bound⁻¹ else 0
  have hy0 : y 0 = (aeval x' D)⁻¹ := by simp [y]
  have hy1 : y 1 = θ := by simp [y]
  have com_102 : ∀ l', h_loc_21586 x' y (E.getD l' []) = (E.getD l' []).val
      (exists_iterate_close_to_constant x' fun i => if i < exists_uniform_lattice_bound_1 E then aeval (bound_of_adjoint_spectral_condition θ x') (R i) * (aeval x' D)⁻¹ else 0) := by
    intro l'
    simp only [h_loc_21586, hy0, hy1, different_bound]
  refine h_loc_11894 x' hA' ?_ ⟨y, (key x' y).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← h_loc_21917] at h_le_8625
    exact h_le_8625
  · rw [hy0, mul_inv_cancel₀ hD', sub_self]
  · rw [hy1]; exact exists_mvpolynomial_of_bivariate
  · rw [Finset.sum_eq_single l]
    · rw [com_102, List.getD_eq_getElem _ _ hl, hlc]
      have h_loc_18248 : y (l + 3) = commuting_span_involution_bound⁻¹ := by simp [y]
      rw [h_loc_18248, mul_inv_cancel₀ eva_108, sub_self]
    · intro l' _ hl'
      have h_loc_18248 : y (l' + 3) = 0 := by simp [y, hl']
      rw [h_loc_18248, mul_zero]
    · intro hl'
      exact absurd (Finset.mem_range.mpr hl) hl'

end w_arith.EffectiveForm_1
