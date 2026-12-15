import P.ExistsGeometricBoundOfGenerators_M83760

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialFamilies
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1.PolynomialDegree_2
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem sum_pderiv_variable {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem eval_direction_variable_right {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    eval_with_direction c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [eval_with_direction, pderiv_X, Pi.single_apply]

theorem generic_point_directional_derivative (c : 𝓛.γ → k) (w : uniform_derivation_property 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    eval_with_direction c (exi_109 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, eval_nested_mv_polynomial c a (pderiv (.inr m) P) * ∑ l,
          aeval (exi_109 𝓛 a ξ) (pderiv l (exists_geometric_bound_of_generators 𝓛 a ξ m)) * w l := by
  classical
  have wed_100 : (fun n => eval_nested_mv_polynomial c (exi_109 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (exists_geometric_bound_of_generators 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [eval_nested_clear_denominators]
    exact aeval_generator_substitution 𝓛 a ξ c
  rw [lift, directional_eval_chain_rule, wed_100, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, directional_eval_left_variable, mul_zero, Finset.sum_const_zero,
      zero_add,
    directional_eval_rename_right, eval_nested_clear_denominators]

theorem tangent_recovers_coordinate {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (wed_100 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (exi_109 𝓛 a ξ) (pderiv l (exists_geometric_bound_of_generators 𝓛 a ξ m)) * tangent_1 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [generator_image_eq_variable, sum_pderiv_variable, wed_100]
    rfl
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, variant_polynomial, sum_pderiv_variable, tangent_1, Sum.elim_inr,
      Equiv.apply_symm_apply, directional_derivative_coordinates]

theorem aeval_pderiv_rename_right (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    eval_nested_mv_polynomial c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, eval_nested_clear_denominators, aeval_rename]
  rfl

theorem tangent_annihilates_presentation_relation (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (wed_100 : coordinate_frame_condition 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : Variants_1 𝓛 a ξ) : eval_with_direction c (exi_109 𝓛 a ξ) (tangent_1 𝓛 a ξ v i)
        (presentation_relation 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [presentation_relation, generic_point_directional_derivative]
    simp only [tangent_recovers_coordinate ξ wed_100.1]
    exact wed_100.2 i u.1 u.2
  · rw [presentation_relation, eval_with_direction_sub, directional_eval_one_2, variant_polynomial, rename_X, eval_direction_variable_right]
    simp [tangent_1, directional_derivative_coordinates]
  · rw [presentation_relation, eval_with_direction_sub, generic_point_directional_derivative, variant_polynomial, rename_X, eval_direction_variable_right]
    simp only [tangent_recovers_coordinate ξ wed_100.1, aeval_pderiv_rename_right]
    simp [tangent_1, directional_derivative_coordinates]

end w_arith.RelativeForm_1.PolynomialFamilies

end

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialFamilies
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1.PolynomialDegree_2
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def polynomial_coordinate_matrix (c : 𝓛.γ → k) : Matrix (Variants_1 𝓛 a ξ) (Variants_1 𝓛 a ξ) k :=
  fun δ δ' => eval_nested_mv_polynomial c (exi_109 𝓛 a ξ) (pderiv (.inr (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm δ'))) (presentation_relation 𝓛 a ξ δ))

omit [Field k] in
theorem sum_partial_derivative_indicator {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem nested_eval_partial_derivative {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_with_direction c x (fun l => if l = n then 1 else 0) P =
        eval_nested_mv_polynomial c x (pderiv (.inr n) P) := by
  simp [eval_with_direction]

theorem generator_derivative_delta (m : Fin d) (u : polynomial_coordinate_space 𝓛) :
    aeval (exi_109 𝓛 a ξ) (pderiv (.inr ((exists_weighted_enumeration 𝓛 a ξ).symm (.inl u))) (exists_geometric_bound_of_generators 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have eva_108 : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ measurable_event_mem_matrix_space 𝓛 j)
    rw [generator_image_eq_variable, pderiv_X, if_neg eva_108]
    simp [Pi.single_apply]
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨m, h⟩, variant_polynomial]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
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
  simp only [generator_derivative_delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem coordinate_matrix_mixed_block (c : 𝓛.γ → k) (u : polynomial_coordinate_space 𝓛) (ε : Unit ⊕ rational_polynomial_data a ξ) :
    polynomial_coordinate_matrix (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [polynomial_coordinate_matrix, presentation_relation, nested_polynomial_partial_derivative]
  simp [complement_coordinate_eq_zero]

theorem coordinate_matrix_auxiliary_block (c : 𝓛.γ → k) (ε ε' : Unit ⊕ rational_polynomial_data a ξ) :
    polynomial_coordinate_matrix (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [polynomial_coordinate_matrix, presentation_relation, variant_polynomial, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [polynomial_coordinate_matrix, presentation_relation, map_sub, map_sub, nested_polynomial_partial_derivative]
    simp only [complement_coordinate_eq_zero, mul_zero, Finset.sum_const_zero, sub_zero, variant_polynomial,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem relation_jacobian_det_ne_zero (c : 𝓛.γ → k) (hS : coordinate_polynomial_relations 𝓛 c a) :
    (Matrix.of fun u u' : polynomial_coordinate_space 𝓛 => eval_nested_mv_polynomial c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_loc_21970⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_loc_21970 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderiv_aeval_sum_inr, aeval_substitution, dif_neg u.2, mul_comm]

theorem coordinate_matrix_of_relations (c : 𝓛.γ → k) (hS : coordinate_polynomial_relations 𝓛 c a) :
    (polynomial_coordinate_matrix (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (polynomial_coordinate_matrix (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact coordinate_matrix_mixed_block ξ c u ε
  have h_loc_5346 : (polynomial_coordinate_matrix (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, coordinate_matrix_auxiliary_block, Matrix.one_apply]
  have h_loc_5274 : (polynomial_coordinate_matrix (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : polynomial_coordinate_space 𝓛 =>
      eval_nested_mv_polynomial c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact coordinate_matrix_principal_block ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (polynomial_coordinate_matrix (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      h_loc_5346, Matrix.det_one, mul_one,
    h_loc_5274]
  exact relation_jacobian_det_ne_zero c hS

theorem generic_presentation_derivative (c : 𝓛.γ → k) (i j : Fin (finrank_add_one_of_cyclic_ker 𝓛 a ξ)) :
    aeval (exi_109 𝓛 a ξ) (pderiv (Sum.inr j : uniform_derivation_property 𝓛 a ξ)
        (subst c (presentation_relation 𝓛 a ξ (exists_weighted_enumeration 𝓛 a ξ i)))) =
      eval_nested_mv_polynomial c (exi_109 𝓛 a ξ) (pderiv (.inr (.inr j)) (presentation_relation 𝓛 a ξ (exists_weighted_enumeration 𝓛 a ξ i))) := by
  classical
  rw [pderiv_aeval_sum_inr, aeval_substitution]

theorem generic_point_complement_jacobian (c : 𝓛.γ → k) (hS : coordinate_polynomial_relations 𝓛 c a) :
    aeval (exi_109 𝓛 a ξ) (w_arith.V.CoprimeSumHypotheses.complement_jacobian fun j => subst c ((binary_witt_polynomials 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [w_arith.V.CoprimeSumHypotheses.complement_jacobian, AlgHom.map_det]
  have hE : (aeval (exi_109 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((binary_witt_polynomials 𝓛 a ξ).ρ i))) =
      (polynomial_coordinate_matrix (a := a) ξ c).submatrix (exists_weighted_enumeration 𝓛 a ξ) (exists_weighted_enumeration 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        polynomial_coordinate_matrix,
      Equiv.symm_apply_apply]
    exact generic_presentation_derivative ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact coordinate_matrix_of_relations ξ c hS

end w_arith.RelativeForm_1.PolynomialFamilies

end

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialFamilies
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem coefficient_height_rename_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    coefficient_height (rename f P) = coefficient_height P := by
  classical
  unfold coefficient_height
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem coefficient_height_add_le_1 {σ : Type} (P Q : MvPolynomial σ ℤ) : coefficient_height (P - Q) ≤
    coefficient_height P + coefficient_height Q := by
  rw [sub_eq_add_neg]
  exact (coefficient_height_add_le _ _).trans (by rw [coefficient_height_neg])

theorem projective_condition_variable_1 {σ : Type} (n : σ) : projective_point_field_condition 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, coefficient_height_monomial_le]
  norm_num

theorem variable_sub_constant_height_bound {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    projective_point_field_condition 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (coefficient_height_add_le_1 _ _).trans ?_⟩
  rw [X, C_apply, coefficient_height_monomial_le, coefficient_height_monomial_le]
  norm_num
  omega

theorem degree_height_aeval_le {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, projective_point_field_condition 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ coefficient_height (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (monomial_substitution_degree_and_height Φ hΦ m _).1.trans (hm m hm'))
  · refine (coefficient_height_sum_le_2 _ _).trans ?_
    calc ∑ m ∈ P.support, coefficient_height (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (monomial_substitution_degree_and_height Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : PointedFieldExtension (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem geometric_generator_degree_bound (l : Fin d) : projective_point_field_condition 2 1 (exists_geometric_bound_of_generators 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [generator_image_eq_variable]
    exact projective_condition_variable_1 _
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨l, h⟩, variant_polynomial]
    exact variable_sub_constant_height_bound _ (nat_abs_shift_le_one a l)

theorem generic_point_polynomial_representation (m : 𝓛.γ ⊕ Fin d) :
    projective_point_field_condition 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (exists_geometric_bound_of_generators 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ uniform_derivation_property 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact projective_condition_variable_1 _
  · have h := geometric_generator_degree_bound 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, coefficient_height_rename_3 Sum.inr_injective]; exact h.2⟩

theorem lift_degree_and_height_bound {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded_1 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ coefficient_height (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  degree_height_aeval_le _ (generic_point_polynomial_representation 𝓛 a ξ) hP

theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 b P) : Bounded_1 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (coefficient_height_rename_3 hf P).trans_le hP.2⟩

theorem presentation_relation_bounded {g e : ℕ} (hg : 𝓛.Pol_100 g) (h_loc_3428 : e ≤ g) (hξ : ∀ i, Bounded_1 e (ξ i))
    (δ : Variants_1 𝓛 a ξ) :
    Bounded_1 (2 * g + 1) (presentation_relation 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := lift_degree_and_height_bound 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [presentation_relation, variant_polynomial, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (coefficient_height_add_le_1 _ _).trans ?_⟩
    rw [X, coefficient_height_monomial_le, coefficient_height_one]
    omega
  · have h := lift_degree_and_height_bound 𝓛 a ξ (bounded_rename_of_le Sum.inr_injective (hξ z.1))
    rw [presentation_relation, variant_polynomial, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (coefficient_height_add_le_1 _ _).trans ?_⟩
    rw [X, coefficient_height_monomial_le]
    have := (h.2.trans (h2 e h_loc_3428))
    simp only [Int.natAbs_one]
    omega

theorem binary_witt_polynomial_size_bound {g e : ℕ} (hg : 𝓛.Pol_100 g) (h_loc_3428 : e ≤ g) (hξ : ∀ i, Bounded_1 e (ξ i)) :
    (binary_witt_polynomials 𝓛 a ξ).Pol_100 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [binary_witt_polynomials], by simp [binary_witt_polynomials]⟩,
    fun j => presentation_relation_bounded 𝓛 a ξ hg h_loc_3428 hξ (exists_weighted_enumeration 𝓛 a ξ j)⟩

theorem exists_bounded_generic_point_polynomial {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded_1 e (ξ i)) (l : uniform_derivation_property 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded_1 e P ∧ exi_109 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [exi_109]⟩
    have := (projective_condition_variable_1 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [exi_109, Sum.elim_inr]
    rcases exists_weighted_enumeration 𝓛 a ξ j with u | _ | z
    · have hs := variable_sub_constant_height_bound u.1 (t := -shift a u.1) (by simpa using nat_abs_shift_le_one a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [shifted_polynomial_coordinates]
    · exact ⟨1, ⟨by simp, by rw [← coefficient_height, coefficient_height_one]; exact Nat.one_le_two_pow⟩, by
          simp [shifted_polynomial_coordinates]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end w_arith.RelativeForm_1.PolynomialFamilies

end
