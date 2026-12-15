module
public import P.CutOutInWeight_M70309

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Core
open AbcStatement_1 NumberField Height MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

def arithmetic_polynomial_condition_108 : Prop := ∀ (U T F : Type) [Field F] (c : U → F) (H : MvPolynomial (U ⊕ T) ℤ), H ≠ 0 →
  aeval (Sum.elim (fun j => C (c j)) X) H ≠ (0 : MvPolynomial T F) ∨
    ∃ h : MvPolynomial U ℤ, h ≠ 0 ∧ (∀ g, Bounded_1 g H → Bounded_1 g h) ∧ aeval c h = 0

def polynomial_growth_condition_8 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : RationalShadowApproximation σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Pol_100 g → S.EtaleSolution c t →
  ∀ H : MvPolynomial (S.U ⊕ S.T) ℤ, Bounded_1 g H → aeval (S.exists_embedding_transcendental_image c t) H = 0 →
    aeval (Sum.elim (fun j : S.U => C (c j)) X) H ≠ (0 : MvPolynomial S.T F) →
    ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T.card < S.T.card

def arithmetic_growth_condition_15 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : RationalShadowApproximation σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Pol_100 g → S.EtaleSolution c t →
  ∀ h : MvPolynomial S.U ℤ, h ≠ 0 → Bounded_1 g h → aeval (fun j : S.U => c j) h = 0 →
    ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T = S.T ∧
      S'.U.card < S.U.card

def uniform_degree_condition (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : RationalShadowApproximation σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Pol_100 g → S.EtaleSolution c t →
  ∀ r : ℝ, (bounded_field_coordinates g r fun i : S.T => t i) → ∃ (S' : RationalShadowApproximation σ) (c' : S'.γ → F), S'.Pol_100 (G g) ∧ S'.EtaleSolution c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def arithmetic_polynomial_bound_41 : Prop := polynomial_relation_condition_1.CutOutInWeight_1 → ∀ G G', Lift G G' → polynomial_growth_condition_8 G'
def arithmetic_polynomial_criterion_4 : Prop := polynomial_relation_condition_1.CutOutInWeight_1 → ∀ G G', Lift G G' → arithmetic_growth_condition_15 G'
def uniform_degree_of_weight_cutout_and_lift : Prop := polynomial_relation_condition_1.CutOutInWeight_1 → ∀ G G', Lift G G' → uniform_degree_condition G'

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Core
