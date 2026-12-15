import P.StableLiftFamilySucc_M45421
import P.CoordinateMinor_M82343

noncomputable section

namespace ExplicitBounds_1.ArithmeticPolynomials.polynomial_relation_condition_1

open _root_.AbcStatement_1 NumberField MvPolynomial Module

def uniform_polynomial_bound_1 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FinitePolynomialPresentation σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 g (ρ i)) → S.jacobian_level_condition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), w_arith.V.EffectiveForm_1.Tangent_1 ρ x v →
        S.satisfies_presentation c (x ∘ .inl) →
        number_field_frame_condition g x v → G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
          w_arith.V.EffectiveForm_1.Exceptional_1 (G g) (x ∘ .inl) ∨
            ∃ (S' : FinitePolynomialPresentation σ) (c' : S'.γ → F), S'.jacobian_level_condition (G g) ∧
            S'.satisfies_presentation c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def number_field_polynomial_condition_105 : Prop :=
  ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' → w_arith.V.EffectiveForm_1.effective_faltings_coset_bound_candidate G → faltings_coset_bound_2 G → uniform_polynomial_bound_1 G'

def intermediate_field_degree_condition_8 : Prop :=
  ∀ G G', w_arith.V.EffectiveForm_1.theta_locus_at 1 G G' → uniform_polynomial_bound_1 G → effective_faltings_bound G'

theorem effective_faltings_cosets_of_bounds (exists_bihomogeneous_coordinates : w_arith.V.EffectiveForm_1.iterate_and_jump_growth_laws) (level : number_field_polynomial_condition_105)
    (final : intermediate_field_degree_condition_8) :
    effective_theta_locus_bound :=
  fun G _ h next step => final _ _ ((exists_bihomogeneous_coordinates G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end ExplicitBounds_1.ArithmeticPolynomials.polynomial_relation_condition_1
