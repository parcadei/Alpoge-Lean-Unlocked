import P.SumPderivVariable_M84283

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialFamilies
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1.PolynomialDegree_2
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def polynomial_coordinate_matrix (c : 𝓛.γ → k) : Matrix (Variants_1 𝓛 a ξ) (Variants_1 𝓛 a ξ) k :=
  fun δ δ' => eval_nested_mv_polynomial c (exi_109 𝓛 a ξ) (pderiv (.inr (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm δ'))) (presentation_relation 𝓛 a ξ δ))

omit [Field k] in
theorem sum_partial_derivative_indicator {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem nested_eval_partial_derivative {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_with_direction c x (fun l => if l = n then 1 else 0) P = eval_nested_mv_polynomial c x (pderiv (.inr n) P) := by
  simp [eval_with_direction]

theorem generator_derivative_delta (m : Fin d) (u : polynomial_coordinate_space 𝓛) :
    aeval (exi_109 𝓛 a ξ) (pderiv (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm (.inl u))) (exists_geometric_bound_of_generators 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have eva_108 : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ measurable_event_mem_matrix_space 𝓛 j)
    rw [generator_image_eq_variable, pderiv_X, if_neg eva_108]
    simp [Pi.single_apply]
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨m, h⟩, variant_polynomial]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem complement_coordinate_eq_zero (m : Fin d) (ε : Unit ⊕ rational_polynomial_data a ξ) :
    aeval (exi_109 𝓛 a ξ) (pderiv (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm (.inr ε))) (exists_geometric_bound_of_generators 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [generator_image_eq_variable, pderiv_X]
    simp [Pi.single_apply]
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨m, h⟩, variant_polynomial]
    simp [pderiv_X, Pi.single_apply]

theorem nested_polynomial_partial_derivative (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : Variants_1 𝓛 a ξ) :
    eval_nested_mv_polynomial c (exi_109 𝓛 a ξ) (pderiv (.inr (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, eval_nested_mv_polynomial c a (pderiv (.inr m) P) *
        aeval (exi_109 𝓛 a ξ) (pderiv (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm δ)) (exists_geometric_bound_of_generators 𝓛 a ξ m)) := by
  classical
  rw [← nested_eval_partial_derivative, generic_point_directional_derivative]
  simp only [sum_partial_derivative_indicator]

theorem coordinate_matrix_principal_block (c : 𝓛.γ → k) (u u' : polynomial_coordinate_space 𝓛) :
    polynomial_coordinate_matrix (a := a) ξ c (.inl u) (.inl u') = eval_nested_mv_polynomial c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [polynomial_coordinate_matrix, presentation_relation, nested_polynomial_partial_derivative]
  simp only [generator_derivative_delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem coordinate_matrix_mixed_block (c : 𝓛.γ → k) (u : polynomial_coordinate_space 𝓛) (ε : Unit ⊕ rational_polynomial_data a ξ) :
    polynomial_coordinate_matrix (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [polynomial_coordinate_matrix, presentation_relation, nested_polynomial_partial_derivative]
  simp [complement_coordinate_eq_zero]

theorem coordinate_matrix_auxiliary_block (c : 𝓛.γ → k) (ε ε' : Unit ⊕ rational_polynomial_data a ξ) :
    polynomial_coordinate_matrix (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [polynomial_coordinate_matrix, presentation_relation, variant_polynomial, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [polynomial_coordinate_matrix, presentation_relation, map_sub, map_sub, nested_polynomial_partial_derivative]
    simp only [complement_coordinate_eq_zero, mul_zero, Finset.sum_const_zero, sub_zero, variant_polynomial, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem relation_jacobian_det_ne_zero (c : 𝓛.γ → k) (hS : coordinate_polynomial_relations 𝓛 c a) :
    (Matrix.of fun u u' : polynomial_coordinate_space 𝓛 => eval_nested_mv_polynomial c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_loc_21970⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_loc_21970 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderiv_aeval_sum_inr, aeval_substitution, dif_neg u.2, mul_comm]

theorem coordinate_matrix_of_relations (c : 𝓛.γ → k) (hS : coordinate_polynomial_relations 𝓛 c a) : (polynomial_coordinate_matrix (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (polynomial_coordinate_matrix (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact coordinate_matrix_mixed_block ξ c u ε
  have h_loc_5346 : (polynomial_coordinate_matrix (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, coordinate_matrix_auxiliary_block, Matrix.one_apply]
  have h_loc_5274 : (polynomial_coordinate_matrix (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : polynomial_coordinate_space 𝓛 => eval_nested_mv_polynomial c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact coordinate_matrix_principal_block ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (polynomial_coordinate_matrix (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, h_loc_5346, Matrix.det_one, mul_one,
    h_loc_5274]
  exact relation_jacobian_det_ne_zero c hS

theorem generic_presentation_derivative (c : 𝓛.γ → k) (i j : Fin (finrank_add_one_of_cyclic_ker 𝓛 a ξ)) :
    aeval (exi_109 𝓛 a ξ) (pderiv (Sum.inr j : uniform_derivation_property 𝓛 a ξ) (subst c (presentation_relation 𝓛 a ξ (exists_weighted_enumeration 𝓛 a ξ i)))) =
      eval_nested_mv_polynomial c (exi_109 𝓛 a ξ) (pderiv (.inr (.inr j)) (presentation_relation 𝓛 a ξ (exists_weighted_enumeration 𝓛 a ξ i))) := by
  classical
  rw [pderiv_aeval_sum_inr, aeval_substitution]

theorem generic_point_complement_jacobian (c : 𝓛.γ → k) (hS : coordinate_polynomial_relations 𝓛 c a) :
    aeval (exi_109 𝓛 a ξ) (w_arith.V.CoprimeSumHypotheses.complement_jacobian fun j => subst c ((binary_witt_polynomials 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [w_arith.V.CoprimeSumHypotheses.complement_jacobian, AlgHom.map_det]
  have hE : (aeval (exi_109 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((binary_witt_polynomials 𝓛 a ξ).ρ i))) =
      (polynomial_coordinate_matrix (a := a) ξ c).submatrix (exists_weighted_enumeration 𝓛 a ξ) (exists_weighted_enumeration 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, polynomial_coordinate_matrix,
      Equiv.symm_apply_apply]
    exact generic_presentation_derivative ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact coordinate_matrix_of_relations ξ c hS

end w_arith.RelativeForm_1.PolynomialFamilies
