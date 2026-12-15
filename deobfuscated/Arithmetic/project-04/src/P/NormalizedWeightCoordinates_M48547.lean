import P.Core_M92971
import P.PolynomialSizeBounds_M38102
import P.InterField_ENNReal_M88872
import P.InvariantSiegelFamily_M19391
set_option autoImplicit false
open IntermediateField E291425 PolynomialExtensions_1 WeierstrassCoordinates_1 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open scoped Classical
noncomputable section
namespace FieldCoordinates_2

@[irreducible] def A : ℕ → ℕ → ℕ
  | 0 => fun x => ArithmeticPolynomials_5.T 99 x
  | j + 1 => fun x => (A j)^[x + 99] x
def NormalizedWeightCoordinates (g : ℕ) (a : Alg_100) : Prop := Exceptional_1 g fun _ : Unit => a
def LevelFieldConditions (g : ℕ) : IntermediateField ℚ Alg_100 := adjoin ℚ {a | NormalizedWeightCoordinates g a}
def PolynomialExpressionBound {Ω τ : Type} [Field Ω] [Fintype τ] (y : τ → Ω) (g : ℕ) (u : Ω) : Prop := card τ ≤ g ∧ Alg_102 g y u
def vanishing_of_monomial_relations {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (s : Set Ω) : IntermediateField Alg_100 Ω :=
  (algebraicClosure (adjoin Alg_100 s) Ω).restrictScalars Alg_100
def coefficient_bound_of_algebraic_independence (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u v : Ω) : ℕ := (minpoly K⟮u⟯ v).natDegree

structure dist_le_of_observable_family_close (Ω τ : Type) [Field Ω] [Algebra Alg_100 Ω] (G : ℕ) where
  y : τ → Ω
  ind : AlgebraicIndependent Alg_100 y
  O : ValuationSubring Ω
  algebraic_relation_of_cofinite_specializations : ∀ c, algebraMap Alg_100 Ω c ∈ O
  val : Ω → Alg_100
  spec : ∀ u c, O.valuation (u - algebraMap Alg_100 Ω c) < 1 → val u = c
  pt : ∀ t, O.valuation (y t - algebraMap Alg_100 Ω (val (y t))) < 1
  gen : ¬ Exceptional_1 G fun t => val (y t)
def power_series_evaluation_condition (P : ∀ (Ω τ : Type) [Field Ω] [Algebra Alg_100 Ω] [Fintype τ] (G : ℕ), dist_le_of_observable_family_close Ω τ G → Prop) : Prop :=
  ∀ (Ω τ : Type) [Field Ω] [Algebra Alg_100 Ω] [IsAlgClosed Ω] [Fintype τ] (G : ℕ) (M : dist_le_of_observable_family_close Ω τ G), P Ω τ G M

section
variable {Ω τ : Type} [Field Ω] [Algebra Alg_100 Ω] [Fintype τ] {G : ℕ} (M : dist_le_of_observable_family_close Ω τ G)
def dist_le_of_observable_family_close.BaseChangeCompatibility (u : Ω) : Prop := M.O.valuation (u - algebraMap Alg_100 Ω (M.val u)) < 1
def dist_le_of_observable_family_close.ht (u : Ω) : ℝ := ad_action_eq_commutator (M.val u)
end

end FieldCoordinates_2
