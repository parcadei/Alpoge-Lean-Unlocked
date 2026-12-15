import P.WeierstrassInvariantsAndTorsionMem_M61655
import P.InertiaActionOfFiniteOrder_M82492

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField rational_matrix_subspace_power_bounds
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def ChainMatrixConditions {σ : Type} (P : MvPolynomial σ Ω) (A : Set Ω) : Prop := ∀ α, P.coeff α ∈ A
def exists_finite_coefficients_of_mem_adjoin (G : Finset (MvPolynomial ι Ω)) : Set Ω := {a | ∃ g ∈ G, ∃ α, a = g.coeff α}
def polynomial_generation_over_subrings (G : Finset (MvPolynomial ι Ω)) (J : Set (MvPolynomial ι Ω)) : Prop := ∀ A : Subring Ω, exists_finite_coefficients_of_mem_adjoin G ⊆ A →
  ∀ P ∈ J, ChainMatrixConditions P A → ∃ a : MvPolynomial ι Ω → MvPolynomial ι Ω, (∀ g, ChainMatrixConditions (a g) A) ∧ P = ∑ g ∈ G, a g * g
def stabilizes_intermediate_field (τ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) : Prop := ∀ a, τ a ∈ E ↔ a ∈ E
def rooted_direction_relation (k : Type) [Field k] [Algebra k Ω] (x : ι → Ω) (V O : ValuationSubring Ω) : Prop :=
  ∀ a, IsIntegral (weierstrass_invariants_and_torsion_mem k x) a → V.valuation a < 1 → O.valuation a < 1
def valuation_comparison_at_level (E : IntermediateField k Ω) (O V : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) : Prop :=
  (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ j, x j ∈ V) ∧ ∃ w : Fin m → MvPolynomial ι k, valuation_subring_coordinate_condition V E fun a => aeval x (w a)
def AffineLieMorphism (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) (h : MvPolynomial ι k) : Prop :=
  ∃ V, valuation_comparison_at_level E O V x m ∧ V.valuation (aeval x h) = 1
def FinitaryPlaceInvolution (E : IntermediateField k Ω) (a : Ω) : Prop := ∃ r : ℕ, a ^ ringExpChar k ^ r ∈ E
def vanishing_of_monomial_relations (E : IntermediateField k Ω) : IntermediateField k Ω := (algebraicClosure E Ω).restrictScalars k
theorem mem_algebraic_closure_iff_2 {E : IntermediateField k Ω} {a : Ω} : a ∈ vanishing_of_monomial_relations E ↔ IsAlgebraic E a := by
  unfold vanishing_of_monomial_relations; rw [mem_restrictScalars]; exact mem_algebraicClosure_iff

structure SymmetricCocycleRelations (R : Type) [CommRing R] where
  φ : R →+* R
  I : Ideal R
  ε : ℕ → Ideal R → ℕ
  dim : Ideal R → ℕ
  B : ℕ
  N : ℕ
  maps : I ≤ I.comap φ
  zero : ∀ D : Ideal R, D.IsPrime → I ≤ D → ε 0 D = 1
  add : ∀ (a b : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε (a + b) D = ε a D * ε b ((Ideal.comap φ)^[a] D)
  pos : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → 0 < ε a D
  le : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε a D ≤ B ^ a
  mono : ∀ (a : ℕ) (D D' : Ideal R), D.IsPrime → D'.IsPrime → I ≤ D → D ≤ D' → ε a D ≤ ε a D'
  exists_finite_valuation_neighborhood : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D →
    ∃ ρ ∉ D, ∀ D' : Ideal R, D'.IsPrime → D ≤ D' → ρ ∉ D' → ε a D' = ε a D
  dim_le : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim D ≤ N
  dim_comap_eq : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim (D.comap φ) = dim D
  invariant_closed_set_comparison : ∀ D D' : Ideal R, D.IsPrime → D'.IsPrime → I ≤ D → D < D' → dim D' < dim D

namespace BigradedVariableIdeal
variable (S : BigradedVariableIdeal k)
def NaturalScalarFamilyCondition (Ω : Type) [Field Ω] [Algebra k Ω] : Prop := ∀ x : S.ι → Ω, S.GeneralPosition_1 x → Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields x) Ω
def exists_column_choice_for_det_product (l : ℕ) (D : Ideal S.R) : ℕ := sInf {e | S.Loc l D e}
def projections_preserve_neg_eigenspace : Set (Ideal S.R) := S.push '' {c | S.is_metric_interpolant c ∧ S.SeparatedCriticalValues c}
def witt_relation_condition (y : ℤ → S.ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) := Subgroup.closure {σ | S.BlockNormalForm y fun b => σ ∘ y b}
def subspace_weight (y : ℤ → S.ι → Ω) : IntermediateField k Ω := fixedField (S.witt_relation_condition y)
def EvenAutomorphicFunctionConditions (y : ℤ → S.ι → Ω) : IntermediateField k Ω := vanishing_of_monomial_relations (S.subspace_weight y)
structure GaloisRigidEquations (y : ℤ → S.ι → Ω) (G : Finset (MvPolynomial S.ι Ω)) : Prop where
  mem : exists_finite_coefficients_of_mem_adjoin G ⊆ S.subspace_weight y
  zero : ∀ g ∈ G, eval (y 0) g = 0
  fix : ∀ τ : Ω ≃ₐ[k] Ω, ∀ g ∈ G, (∀ σ ∈ S.witt_relation_condition y, eval (σ ∘ y 0) (MvPolynomial.map (τ : Ω →+* Ω) g) = 0) →
    ∀ α, τ (g.coeff α) = g.coeff α
  div : polynomial_generation_over_subrings G {P | ChainMatrixConditions P (S.subspace_weight y) ∧ eval (y 0) P = 0}
def ideal_sequence_condition (y : ℤ → S.ι → Ω) (D : Ideal S.R) : Prop := ∃ O : ValuationSubring Ω, valuation_relation_condition O (y 0) D ∧ ∀ a ∈ S.EvenAutomorphicFunctionConditions y, a ∈ O
def valuation_orbit (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : S.ι → Ω) : Set (S.ι → Ω) :=
  {x' | eval_eq_zero_of_mapped_theta_vanishing E x' = eval_eq_zero_of_mapped_theta_vanishing E x ∧ ∃ l, x' ∈ S.mab_100 O l x}
end BigradedVariableIdeal

end
end ValuedFieldExtensions_6
