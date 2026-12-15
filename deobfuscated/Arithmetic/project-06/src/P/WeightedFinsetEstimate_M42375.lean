module
public import P.LevelLeOfParameterSubset_M89751
public import P.SumSmulDerivationApply_M67277

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1.Dual
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
  w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (pair_with_derivation_basis exists_derivation_basis_jacobian jacobian_scaling_height alg_111)

theorem height_index_condition_succ (hS : polynomial_submodule_integrality_condition.CommonModulusApproximation_1) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : height_index_condition g P T) : admissible_pair_indices (g + 1) P T := by
  have hinj : Function.Injective T := fun i j h => hP.2.1.injective (congrArg P.x h)
  have hn : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hinj
  have hM : P.M + 1 ≤ g + 1 := by have := hP.1; omega
  refine ⟨(hS P.K P.n (P.x ∘ T)).1 (g + 1) ⟨hP.2.1, by omega, P.M + 1, hM, P.x,
    fun b => alg_111 (Nat.le_succ g) (hP.2.2.1 b), P.integral_comparison_eq⟩, by omega, hM⟩

theorem height_pair_change_basis {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (h_loc_2086 : ∀ u : Fin P.n → P.K, P.der_117 u = (pair_with_derivation_basis P b).der_117 u * δ)
    (h : height_pair_condition P m k f) : height_pair_condition (pair_with_derivation_basis P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have blo_104 := h_loc_2086 u
  refine ⟨u, fun h0 => hu (by rw [blo_104]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (pair_with_derivation_basis P b).der_117 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (pair_with_derivation_basis P b).der_117 u ^ m) = f / (P.x c ^ k * P.der_117 u ^ m) := by
    rw [blo_104]
    ring
  rw [e]
  exact hmem

theorem weighted_finset_estimate (hS : polynomial_submodule_integrality_condition.CommonModulusApproximation_1) {s : ℕ → ℕ} {N : ℕ → ℕ+} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h_loc_7162 : valuation_error_control s N e err) {g m k r : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K}
    (hB : height_pair_condition_1 g P T m k f) (hF : ∀ i, height_pair_condition P m k (f i)) (F : Type) [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (hy : Specialises_1 P.x y) :
    Exceptional_1 (e g (finrank ℚ F)) (y ∘ T) ∨
      ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K) (z : FieldValuedPoint P.K F), δ ≠ 0 ∧
        admissible_pair_indices (g + 1) (pair_with_derivation_basis P b) T ∧ GeometricAuxiliaryHypotheses.admissible_multi_index (pair_with_derivation_basis P b) T ∧
        height_pair_condition_1 g (pair_with_derivation_basis P b) T m k (fun i => f i / δ ^ m) ∧
        (∀ i, height_pair_condition (pair_with_derivation_basis P b) m k (f i / δ ^ m)) ∧ z.val ∘ P.x = y ∧
        PointTransferHypotheses (s g) (N g) (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) (pair_with_derivation_basis P b) T z := by
  obtain ⟨b, δ, hδ, hD, h_loc_2086⟩ := exists_derivation_basis_jacobian P T hB.1
  have hT : admissible_pair_indices (g + 1) (pair_with_derivation_basis P b) T := height_index_condition_succ hS hB.1
  rcases h_loc_7162 g (pair_with_derivation_basis P b) T hT hB.1 hD F y hy with hE | ⟨z, hzy, hz⟩
  · exact Or.inl hE
  exact Or.inr ⟨b, δ, z, hδ, hT, hD, jacobian_scaling_height h_loc_2086 hB, fun i => height_pair_change_basis h_loc_2086 (hF i),
    hzy, hz⟩

end w_arith.LogarithmicHeights_1.Dual
