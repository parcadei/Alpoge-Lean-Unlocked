import P.PolynomialSizeBounds_M58000

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
open AbcStatement_1 NumberField MvPolynomial Module

def CutOutInWeight_1 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), polynomial_coordinate_family_condition T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    polynomial_coordinate_family_condition (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end w_arith.V.EffectiveForm_1.polynomial_relation_condition_1
