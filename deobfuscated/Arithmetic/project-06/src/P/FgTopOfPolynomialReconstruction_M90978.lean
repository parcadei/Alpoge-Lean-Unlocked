module
public import P.LocalValuationCondition_M30898
public import P.CoordinateDerivativeEqInverseMatrixSum_M72239
public import P.IsAlgebraicAdjoinOfAlgOfSize_M37561

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
open AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

theorem exists_nonzero_jacobian_minor (P : Pair) (O : ValuationSubring P.K) {S : Set P.K} (hS : S.Finite)
    {τ : Fin P.n → P.K} (h_mem_1138 : ∀ c, τ c ∈ S) (hτ : P.der_117 τ ≠ 0) :
    ∃ u : Fin P.n → P.K, (∀ l, u l ∈ S) ∧ P.der_117 u ≠ 0 ∧
      ∀ l, ∀ a ∈ S, log_derivative_unit_det_criterion.MatrixNormConvexity.pair_coordinate_derivation P u l a / a ∈ O := by
  have : Finite S := hS.to_subtype
  have : Nonempty (Fin P.n → S) := ⟨fun c => ⟨τ c, h_mem_1138 c⟩⟩
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : Fin P.n → S =>
    O.valuation (P.der_117 fun l => (w l : P.K))
  have eva_108 : P.der_117 (fun l => (w l : P.K)) ≠ 0 := by
    intro h0
    have h₁ := hw fun c => ⟨τ c, h_mem_1138 c⟩
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hτ h₁
  refine ⟨fun l => w l, fun l => (w l).2, eva_108, fun l a ha => ?_⟩
  have h := log_derivative_unit_det_criterion.MatrixNormConvexity.jacobian_update P (fun l => (w l : P.K)) eva_108 l a
  have hmax := hw (Function.update w l ⟨a, ha⟩)
  have height_linear_forms_le : (fun m => ((Function.update w l ⟨a, ha⟩ m : S) : P.K)) =
      Function.update (fun m => (w m : P.K)) l a := by
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  rw [height_linear_forms_le] at hmax
  rw [← O.valuation_le_one_iff, eq_div_of_mul_eq eva_108 h.symm, map_div₀]
  exact div_le_one_of_le₀ hmax zero_le

theorem jacobian_eq_prod_inv {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : GeometricAuxiliaryHypotheses.admissible_multi_index P T) :
    P.der_117 (P.x ∘ T) = ∏ c, (P.x (T c))⁻¹ := by
  have h : (Matrix.of fun i j => P.aev_100 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun c => (P.x (T c))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.diagonal_apply, hT i j]
    split_ifs <;> simp
  rw [Pair.der_117, h, Matrix.det_diagonal]

theorem is_transcendence_basis_of_height_index {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : height_index_condition g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set F := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hF : ∀ b, IsAlgebraic F (P.x b) := fun b =>
    log_derivative_unit_det_criterion.MatrixNormConvexity.is_algebraic_adjoin_of_alg_of_size hind (halg b)
  have htop : algebraicClosure F P.K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (algebraicClosure F P.K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b =>
        mem_algebraicClosure_iff.2 (hF b))
    exact hle (P.integral_comparison_eq ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic F P.K := (algebraicClosure.eq_top_iff F P.K).1 htop
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) P.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact hind.isTranscendenceBasis_iff_isAlgebraic.2 this

theorem fg_top_of_polynomial_reconstruction (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG :=
  ⟨(Set.finite_range P.x).toFinset, by rw [Set.Finite.coe_toFinset, P.integral_comparison_eq]⟩

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction
