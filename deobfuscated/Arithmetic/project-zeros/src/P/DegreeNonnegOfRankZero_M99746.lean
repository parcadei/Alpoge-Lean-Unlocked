module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.IntegralGaloisExtension

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

theorem degree_nonneg_of_rank_zero (hN : GeneratedFunctionAlgebra.N = 0) : 0 ≤ GeneratedFunctionAlgebra.D := by
  haveI : IsEmpty (Fin GeneratedFunctionAlgebra.N) := by rw [hN]; infer_instance
  obtain ⟨y, hy, -⟩ := GeneratedFunctionAlgebra.power_family_bound (fun ν => isEmptyElim ν) (by
    refine ⟨⟨∅, ?_⟩, fun c => ?_⟩
    · intro x x' _
      exact Subsingleton.elim _ _
    · simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, div_one]
      have hc : ∀ ω : characteristic_locus, (fun ν : Fin GeneratedFunctionAlgebra.N => (isEmptyElim ν : characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) ω) = c :=
        fun ω => Subsingleton.elim _ _
      simp only [hc, eq_self_iff_true, thi_100, Set.setOf_true]
      simp)
  exact (Ext.lie_word_height_nonneg _ hy.fin).trans hy.ht

end ExtendedRiemannHypothesis_1.IntegralGaloisExtension
