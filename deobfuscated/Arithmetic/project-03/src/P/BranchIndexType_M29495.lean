module
public import P.SmoothSeparatedModel_M13683

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open NumberField IsDedekindDomain Module

def uniform_reduction_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  abelian_model_condition C fun K _ _ _ m H => m.lang_silverman_constant ≤ ((finrank ℚ K * H : ℝ) : EReal)

def branch_index_type : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety_1 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim), A.dim = g ∧
    A.admits_siegel_period_matrix ∧ (∀ w ∉ S, A.local_reduction_condition_2 w) ∧ m.Regular_1 ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : AbelianVariety_1 L)
      (ψ : A.coordinate_field_of_two_families →+* A'.coordinate_field_of_two_families), IsCompositum_1 a (algebraMap K _) (algebraMap L _) ψ

end w_arith.AbelianHeights_1.Neron_1
