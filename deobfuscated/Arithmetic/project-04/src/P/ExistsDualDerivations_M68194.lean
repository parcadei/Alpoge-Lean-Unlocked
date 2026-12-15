module
public import P.LocalValuationCondition_M30898
public import P.CoordinateDerivativeEqInverseMatrixSum_M72239
public import P.IsIntegralOfMemSubalgebra_M77689
public import P.FgTopOfPolynomialReconstruction_M90978

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

def derivation_matrix_2 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F : Fin n → Derivation ℚ L L) (w : Fin n → K) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a j => F j (algebraMap K L (w a)) / algebraMap K L (w a)

theorem derivation_algebra_map (ext : FieldExtensionData.absolute_value_valuation_condition_1) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) (hT : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Derivation ℚ L L) (w : P.K) :
    F (algebraMap P.K L w) = ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aev_100 c w) := by
  classical
  have h_loc_17789 := (FieldExtensionData.valued_extension_condition_2.transcendence_basis_bot_iff _).2 (is_transcendence_basis_of_height_index hP)
  let d₁ : Fin P.n → Derivation ℚ P.K L := fun c => (Algebra.linearMap P.K L).compDer (P.aev_100 c)
  have hd₁ : ∀ c v, d₁ c v = algebraMap P.K L (P.aev_100 c v) := fun _ _ => rfl
  let d : Derivation ℚ P.K L :=
    F.compAlgebraMap P.K - ∑ c, F (algebraMap P.K L (P.x (T c))) • d₁ c
  have hd : ∀ v, d v = F (algebraMap P.K L v) -
      ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aev_100 c v) := by
    intro v
    have hs : ∀ s : Finset (Fin P.n), (∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) • d₁ c) v =
        ∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.aev_100 c v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul, hd₁]
    simp only [d, Derivation.sub_apply, Derivation.compAlgebraMap_apply, hs]
  have h0 := ext P.K ⊥ L (Fin P.n) (P.x ∘ T) h_loc_17789 d ?_ ?_
  · have := hd w
    rw [h0, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · intro v wed_100
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 wed_100
    exact Derivation.map_algebraMap _ q
  · intro b
    rw [hd, sub_eq_zero, Finset.sum_eq_single b]
    · simp [hT b b]
    · intro c _ hcb
      simp [hT b c, Ne.symm hcb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

theorem exists_dual_derivations_2 (dual : FieldExtensionData.valuation_compatibility_with_absolute_values) (ext : FieldExtensionData.absolute_value_valuation_condition_1)
    {M ι : Type} [Field M] [CharZero M] [Fintype ι] [DecidableEq ι] (ξ : ι → M)
    (hξ : IsTranscendenceBasis ℚ ξ) :
    ∃ F : ι → Derivation ℚ M M, (∀ j k, F j (ξ k) = if j = k then ξ k else 0) ∧
      ∀ (D : Derivation ℚ M M) (z : M), D z = ∑ j, D (ξ j) / ξ j * F j z := by
  obtain ⟨DomainScaleBound, -, h_le_2598⟩ := dual M ⊥ ι ξ ((FieldExtensionData.valued_extension_condition_2.transcendence_basis_bot_iff ξ).2 hξ)
  have h_ne_zero_246 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ M M := fun j => ξ j • DomainScaleBound j
  have h_loc_23922 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * DomainScaleBound j (ξ k) = _
    rw [h_le_2598]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  refine ⟨F, h_loc_23922, fun D z => ?_⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext M ⊥ M ι ξ ((FieldExtensionData.valued_extension_condition_2.transcendence_basis_bot_iff ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, FieldExtensionData.valued_extension_condition_2.sum_smul_derivation_apply_1, sub_eq_zero]
      simp_rw [h_loc_23922]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h),
        div_mul_cancel₀ _ (h_ne_zero_246 k)]
  conv_lhs => rw [hsum]
  rw [FieldExtensionData.valued_extension_condition_2.sum_smul_derivation_apply_1]

theorem derivation_extension_matrix_formula (ext : FieldExtensionData.absolute_value_valuation_condition_1) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) (hT : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Fin P.n → Derivation ℚ L L) (w : Fin P.n → P.K) :
    (derivation_matrix_2 F w).det = algebraMap P.K L (P.der_117 w) *
      (∏ c, algebraMap P.K L (P.x (T c))) * (derivation_matrix_2 F (P.x ∘ T)).det := by
  have h : derivation_matrix_2 F w = (algebraMap P.K L).mapMatrix (log_derivative_unit_det_criterion.MatrixNormConvexity.derivation_matrix P w) *
      Matrix.diagonal (fun c => algebraMap P.K L (P.x (T c))) * derivation_matrix_2 F (P.x ∘ T) := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, derivation_matrix_2, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      log_derivative_unit_det_criterion.MatrixNormConvexity.derivation_matrix, Function.comp_apply]
    rw [derivation_algebra_map ext hP hT (F j) (w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : algebraMap P.K L (P.x (T c)) ≠ 0 := (map_ne_zero _).2 (P.x_ne _)
    rw [map_div₀]
    field_simp
  rw [h, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  rfl

theorem coordinate_derivative_base_change {P : Pair} (u : Fin P.n → P.K) (hu : P.der_117 u ≠ 0) {L : Type}
    [Field L] [CharZero L] [Algebra P.K L] (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ l a, D l (algebraMap P.K L a) = algebraMap P.K L (log_derivative_unit_det_criterion.MatrixNormConvexity.pair_coordinate_derivation P u l a))
    (w : Fin P.n → P.K) :
    (derivation_matrix_2 D w).det = algebraMap P.K L (P.der_117 w / P.der_117 u) := by
  have h : derivation_matrix_2 D w = (algebraMap P.K L).mapMatrix
      (Matrix.of fun l i => log_derivative_unit_det_criterion.MatrixNormConvexity.pair_coordinate_derivation P u i (w l) / w l) := by
    ext l i
    simp [derivation_matrix_2, hD, map_div₀]
  rw [h, ← RingHom.map_det, log_derivative_unit_det_criterion.MatrixNormConvexity.jacobian_eq_det_mul_jacobian P u hu w, mul_div_assoc,
    div_self hu, mul_one]

theorem derivation_matrix_change_of_basis {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F D : Fin n → Derivation ℚ L L) (ξ : Fin n → L)
    (hD : ∀ l z, D l z = ∑ k, D l (ξ k) / ξ k * F k z) (w : Fin n → K) :
    derivation_matrix_2 D w = derivation_matrix_2 F w * derivation_matrix_2 D ξ := by
  ext a l
  simp only [derivation_matrix_2, Matrix.mul_apply, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hD l, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
