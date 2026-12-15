module
public import P.NumberFieldValuationHypothesis_M79652

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ProperIntegralVariety w_arith.V Module

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

variable [NumberField k]

theorem reconstruction_transcendence_basis (hD : adapted_derivation_basis) {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) : IsTranscendenceBasis k 𝒜.τ := by
  have h1 : AlgebraicIndependent ℚ 𝒜.τ := 𝒜.independent
  have hQ : IsTranscendenceBasis ℚ 𝒜.τ := by
    refine h1.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun f => ?_⟩
    by_contra hf
    have hind := (h1.option_iff_transcendental f).mpr hf
    obtain ⟨H, h_ne_zero_173, -, hH⟩ := ((hD k V 𝒜.τ h1).1 f).choose_spec
    apply h_ne_zero_173
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [map_zero]
    apply hind
    rw [map_zero, MvPolynomial.aeval_map_algebraMap]
    exact hH
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mp hQ

theorem fg_top_of_polynomial_reconstruction {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) : (⊤ : IntermediateField k V.K).FG := by
  have hle : IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) ≤
      (IntermediateField.adjoin k (Set.range (𝒜.t 0))).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin k _)
  have htop : IntermediateField.adjoin k (Set.range (𝒜.t 0)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) := by
      rw [show IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) = ⊤ from 𝒜.local_ratio_and_ne_zero]
      trivial
    exact hle hx
  exact IntermediateField.fg_def.mpr ⟨_, Set.finite_range _, htop⟩

end w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
