module
public import P.ExistsUniformTraceBound_M88690
public import P.SpecializationComparison_M44924
public import P.DerivationMvPolynomialAeval_M95559

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : witt_homogeneous_certificate r p γ K)

private theorem sum_smul_derivation_apply_1 {ι : Type} (d : ι → Derivation ℚ K K) (s : Finset ι) (c : ι → K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem algebraic_independent_of_det_ne_zero_1 {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (d : ι → Derivation ℚ K K) (h : (Matrix.of fun a i => d a (y i)).det ≠ 0) : AlgebraicIndependent ℚ y := by
  set A := Matrix.of fun a i => d a (y i)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have hd : ∀ c i, (∑ a, A⁻¹ c a • d a) (y i) = if c = i then 1 else 0 := by
    intro c i
    rw [sum_smul_derivation_apply_1]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) c) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [A] using h1
  set e := Fintype.equivFin ι
  have hw := w_arith.V.AffineRatioCover.algebraic_independent_of_dual_derivations (y ∘ e.symm)
    (fun j => ∑ a, A⁻¹ (e.symm j) a • d a) fun i j => by
      rw [Function.comp_apply, hd]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg fun h => hij (e.symm.injective h).symm, if_neg hij]
  have := hw.comp e e.injective
  convert this using 1
  funext i
  simp

private theorem det_sum_eq_sum_over_functions {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : ι → κ → K) (E : κ → ι → K) :
    (Matrix.of fun t t' => ∑ l, Q t l * E l t').det =
      ∑ φ : ι → κ, (∏ t, Q t (φ t)) * (Matrix.of fun t t' => E (φ t) t').det := by
  calc (Matrix.of fun t t' => ∑ l, Q t l * E l t').det
      = Matrix.detRowAlternating (fun t => ∑ l, Q t l • E l) := by
        show Matrix.detRowAlternating _ = _
        congr 1
        ext t t'
        simp [Finset.sum_apply]
    _ = ∑ φ : ι → κ, Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) :=
        Matrix.detRowAlternating.toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [show Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) =
          Matrix.detRowAlternating.toMultilinearMap (fun t => Q t (φ t) • E (φ t)) from rfl,
          MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl

private theorem splitting_coordinate_is_algebraic (hX : X.CubicSplittingHeightData g) (i : γ ⊕ Fin (r + 1)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range X.v)) (X.W i) := by
  obtain ⟨H, hH, -, h_ne_zero_173⟩ := hX.size i
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (X.U ⊕ X.T) => o.elim (X.W i) X.v := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_ne_zero_173
  rw [hX.indep.option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem splitting_coordinates_transcendence_basis (hX : X.CubicSplittingHeightData g) : IsTranscendenceBasis ℚ X.v := by
  refine hX.indep.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range X.v)
  have hgen : IntermediateField.adjoin L (Set.range X.W) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : gen X.W ≤ (IntermediateField.adjoin L (Set.range X.W)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L _ hx
    rw [hX.gen_eq_adjoin_of_range_eq] at hle
    exact hle IntermediateField.mem_top
  have hA := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range X.W) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (X.splitting_coordinate_is_algebraic hX i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField L K).val⟩

private theorem derivation_coordinate (hX : X.CubicSplittingHeightData g) (t : X.T) (a : X.U ⊕ X.T) :
    X.D t (X.v a) = if Sum.inr t = a then 1 else 0 := by
  cases a with
  | inl j => simp [v, (hX.dual t).1 j]
  | inr t' =>
    have h := (hX.dual t).2 t'
    simp only [coordinate_derivation] at h
    simp [v, h]

theorem exists_dual_derivation_basis_2 (hX : X.CubicSplittingHeightData g) : ∃ aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K), X.adapted_derivation_basis aev_100 := by
  classical
  have hT := X.splitting_coordinates_transcendence_basis hX
  obtain ⟨b, hb⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (E := ℚ) (C := K) (K := K) hT
  refine ⟨b, fun j a => ?_, fun t => ?_⟩
  · rw [hb]
    by_cases h : a = .inl j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  · have house_zero_2 : X.D t - b (.inr t) = 0 := by
      ext x
      rw [Derivation.zero_apply]
      refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (E := ℚ) (C := K) (K := K) _ ?_
        (hT.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, hb, X.derivation_coordinate hX]
      split_ifs <;> simp_all
    exact (sub_eq_zero.1 house_zero_2).symm

private theorem coordinate_deriv_zero_or_one (hX : X.CubicSplittingHeightData g) {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100)
    (c a : X.U ⊕ X.T) : aev_100 c (X.v a) = if a = c then 1 else 0 := by
  cases c with
  | inl j =>
    have h := has_deriv_at_radial_eval.1 j a
    split_ifs at h ⊢ <;> simp_all
  | inr t =>
    rw [has_deriv_at_radial_eval.2 t, X.derivation_coordinate hX]
    split_ifs <;> simp_all

private theorem derivation_jacobian_change_of_basis (hX : X.CubicSplittingHeightData g) {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)}
    (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms b ε φ) * ∏ j : X.U, X.W (.inl j) =
      (Matrix.of fun t t' : X.T => X.D t' (X.thr_101 b ε (φ t)) / X.thr_101 b ε (φ t)).det := by
  have hW : ∀ j : X.U, X.W (.inl j) ≠ 0 := fun j => hX.indep.ne_zero (.inl j)
  unfold w_arith.V.der_108
  set M := Matrix.of fun a i => aev_100 a (X.valuation_comparison_of_linear_forms b ε φ i) / X.valuation_comparison_of_linear_forms b ε φ i
  have h21 : M.toBlocks₂₁ = 0 := by
    ext t j
    simp [M, Matrix.toBlocks₂₁, valuation_comparison_of_linear_forms, has_deriv_at_radial_eval.2 t, (hX.dual t).1 j]
  have h_loc_5274 : M.toBlocks₁₁ = Matrix.diagonal fun j : X.U => (X.W (.inl j))⁻¹ := by
    ext j j'
    have h := X.coordinate_deriv_zero_or_one hX has_deriv_at_radial_eval (.inl j) (.inl j')
    change aev_100 (.inl j) (X.W (.inl j')) = _ at h
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, valuation_comparison_of_linear_forms, Sum.elim_inl, Matrix.diagonal_apply, h]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have h_loc_5346 : M.toBlocks₂₂ =
      Matrix.transpose (Matrix.of fun t t' : X.T => X.D t' (X.thr_101 b ε (φ t)) / X.thr_101 b ε (φ t)) := by
    ext t t'
    simp [M, Matrix.toBlocks₂₂, valuation_comparison_of_linear_forms, has_deriv_at_radial_eval.2 t]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, h_loc_5274, h_loc_5346, Matrix.det_diagonal,
    Matrix.det_transpose, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [fun j => mul_inv_cancel₀ (hW j)]

private theorem threshold_log_derivative_product (hX : X.CubicSplittingHeightData g) (b : Fin (r + 1)) (hb : X.coordinate_derivation b ≠ 0) (ε : Fin (r + 1) → Bool)
    (i : Fin p) (t' : X.T) :
    X.coordinate_weight i t' = ∑ l, (X.coeff b i l * X.weighted_norm_mul_le b ε l) * (X.D t' (X.thr_101 b ε l) / X.thr_101 b ε l) := by
  rw [((hX.exists_chart_for_parameter_fiber b hb).2 i t'), differential_expression]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hr : X.coordinate_derivation l / X.coordinate_derivation b = X.tangent_minor_cross_identity b l := rfl
  have h_loc_19869 : X.D t' (X.thr_101 b ε l) = X.D t' (X.tangent_minor_cross_identity b l) := by
    unfold thr_101
    split_ifs
    · rw [map_add, Derivation.map_one_eq_zero, zero_add]
    · rfl
  rw [hr, show aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.coordinate_derivation j / X.coordinate_derivation b) (X.q i b l) = X.coeff b i l from rfl]
  by_cases hl : l ∈ X.Λ b
  · have h_loc_24867 : X.thr_101 b ε l = X.tangent_minor_cross_identity b l := by simp [thr_101, hl]
    simp only [weighted_norm_mul_le, if_pos hl, h_loc_24867, mul_one]
  · simp only [weighted_norm_mul_le, if_neg hl]
    rcases eq_or_ne (X.thr_101 b ε l) 0 with h0 | h0
    · have : X.D t' (X.tangent_minor_cross_identity b l) = 0 := by rw [← h_loc_19869, h0, map_zero]
      rw [this, h0]; simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, h_loc_19869]

theorem coordinate_expansion_sum (hX : X.CubicSplittingHeightData g) {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100)
    (b : Fin (r + 1)) (hb : X.coordinate_derivation b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    X.f s = ∑ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.weighted_norm_mul_le b ε (φ t)) *
      (∏ j : X.U, X.W (.inl j)) * w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms b ε φ) := by
  have hf : X.f s = (Matrix.of fun t t' : X.T => ∑ l, (X.coeff b (X.J s t) l * X.weighted_norm_mul_le b ε l) *
      (X.D t' (X.thr_101 b ε l) / X.thr_101 b ε l)).det := by
    simp only [f, X.threshold_log_derivative_product hX b hb ε]
  rw [hf, det_sum_eq_sum_over_functions (fun t l => X.coeff b (X.J s t) l * X.weighted_norm_mul_le b ε l)
    (fun l (t' : X.T) => X.D t' (X.thr_101 b ε l) / X.thr_101 b ε l)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_assoc, mul_comm (∏ j : X.U, X.W (.inl j)), X.derivation_jacobian_change_of_basis hX has_deriv_at_radial_eval b ε φ]

theorem derivation_jacobian_splitting_coordinates (hX : X.CubicSplittingHeightData g) (aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    (X.exi_114 hX aev_100).der_117 (X.splitting_coordinates hX aev_100 b ε φ) = w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms b ε φ) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  set M := Matrix.of fun a i => aev_100 a (X.valuation_comparison_of_linear_forms b ε φ i) / X.valuation_comparison_of_linear_forms b ε φ i
  change (Matrix.of fun i j => (aev_100.reindex e) j (X.valuation_comparison_of_linear_forms b ε φ (e.symm i)) / X.valuation_comparison_of_linear_forms b ε φ (e.symm i)).det = M.det
  refine Eq.trans ?_ ((Matrix.det_submatrix_equiv_self e.symm M.transpose).trans (Matrix.det_transpose M))
  congr 1
  ext i j
  simp [M, Basis.reindex_apply]

private theorem coordinate_at_index (hX : X.CubicSplittingHeightData g) (a : X.U ⊕ X.T) : X.exists_embedding_tensor_retraction (X.index a) = X.v a := by
  have hva : X.W (Sum.map Subtype.val Subtype.val a) = X.v a := by cases a <;> rfl
  have eva_108 : X.v a ≠ 0 := hX.indep.ne_zero a
  simp [exists_embedding_tensor_retraction, index, number_field_valuation_condition_17.extend_finite_family, number_field_valuation_condition_17.indexed_coordinate, hva, eva_108]

theorem admissible_height_index_of_adapted_basis (hX : X.CubicSplittingHeightData g) {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100) :
    GeometricAuxiliaryHypotheses.admissible_multi_index (X.exi_114 hX aev_100) (X.height_index_map hX aev_100) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  have key : ∀ i j : Fin (Fintype.card (X.U ⊕ X.T)),
      (aev_100.reindex e) j (X.exists_embedding_tensor_retraction (X.index (e.symm i))) = if i = j then 1 else 0 := by
    intro i j
    rw [Basis.reindex_apply, X.coordinate_at_index hX, X.coordinate_deriv_zero_or_one hX has_deriv_at_radial_eval]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg fun h => hij (e.symm.injective h), if_neg hij]
  exact key

theorem algebraic_independent_coordinate_ratios_2 (hX : X.CubicSplittingHeightData g) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : X.U => X.W (.inl j)) fun s : X.T => X.f (some s) / X.f none) := by
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := X.exists_dual_derivation_basis_2 hX
  refine algebraic_independent_of_det_ne_zero_1 _ (fun a => aev_100 a) ?_
  set N := Matrix.of fun a i => aev_100 a (Sum.elim (fun j : X.U => X.W (.inl j))
    (fun s : X.T => X.f (some s) / X.f none) i)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext t j
    simp [N, Matrix.toBlocks₂₁, has_deriv_at_radial_eval.2 t, (hX.dual t).1 j]
  have h_loc_5274 : N.toBlocks₁₁ = 1 := by
    ext j j'
    have h := X.coordinate_deriv_zero_or_one hX has_deriv_at_radial_eval (.inl j) (.inl j')
    change aev_100 (.inl j) (X.W (.inl j')) = _ at h
    simp only [N, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl, h, Matrix.one_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have h_loc_5346 : N.toBlocks₂₂ = Matrix.transpose (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)) := by
    ext t s
    simp [N, Matrix.toBlocks₂₂, has_deriv_at_radial_eval.2 t]
  rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.det_fromBlocks_zero₂₁, h_loc_5274, h_loc_5346, Matrix.det_one, one_mul,
    Matrix.det_transpose]
  exact hX.jacobian

end Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
