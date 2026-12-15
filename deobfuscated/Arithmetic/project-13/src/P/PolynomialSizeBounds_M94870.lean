import P.Sized_M19029
import P.ExistsAlgClosedValuationExtension_M36356

section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds
open AbcStatement_1 NumberField MvPolynomial Module Matrix w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension)
open Fintype (card)

def ChartedDeformationData {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure AnalyticLocalSection : Type 1 extends FieldWithFinitelyGeneratedSubfield where
  γ : Type
  ι : Type
  [h_arg_10011 : Fintype γ]
  [h_arg_13064 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : FieldValuedPoint K ℚ
  isLocal : ChartedDeformationData z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] AnalyticLocalSection.h_arg_10011 AnalyticLocalSection.h_arg_13064

namespace AnalyticLocalSection
variable (X : AnalyticLocalSection)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def Pol_100 (g : ℕ) : Prop := Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

end AnalyticLocalSection

variable (G G' : ℕ → ℕ)

end w_arith.V.EffectiveHeightBounds

end

end

section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open AbcStatement_1 NumberField MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def section_frame_intermediate_field_condition : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : FieldValuedPoint K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → polynomial_coordinate_family_condition T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : FieldValuedPoint K' F), ChartedDeformationData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

end w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality

end

end
