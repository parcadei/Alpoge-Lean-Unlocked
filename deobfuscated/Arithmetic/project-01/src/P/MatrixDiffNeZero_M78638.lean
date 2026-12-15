module
public import P.StableUnderBaseChangedEndomorphism_M52789

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial

variable (B : Type*) [CommRing B]

def univariate_free_complex : GradedFreeComplex (Fin 1) B where
  rank j := if j ≤ 1 then 1 else 0
  twist j _ := j
  diff j := Matrix.of fun _ _ => if j = 0 then X 0 else 0
  homogeneous j k l h := by
    by_cases hj : j = 0
    · subst hj
      exact ⟨1, by simp, by simpa using isHomogeneous_X B (0 : Fin 1)⟩
    · exact absurd (by simp [hj]) h
  diff_mul_diff j := Matrix.ext fun k l => by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp

theorem matrix_diff_ne_zero [Nontrivial B] :
    (univariate_free_complex B).diff 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, by simp [univariate_free_complex]⟩)
    ⟨0, by simp [univariate_free_complex]⟩
  simp [univariate_free_complex, X_ne_zero] at this

def singleton_polynomial_family : Finset (Fin 1) → Unit → polynomial_algebra_2 (Fin 1) B :=
  fun J _ => if J = {0} then AddMonoidAlgebra.single (fun _ => -1) 1 else 0

theorem fixed_support_and_nonzero [Nontrivial B] :
    FixedSupportCoefficients 1 (singleton_polynomial_family B) ∧ singleton_polynomial_family B {0} () ≠ 0 := by
  refine ⟨⟨fun J blo_104 => ?_, fun J l a ha i hi => ?_⟩, by simp [singleton_polynomial_family]⟩
  · by_contra hc
    exact blo_104 (funext fun _ => by simp [singleton_polynomial_family, show J ≠ {0} from
      fun h => hc (by simp [h])])
  · have blo_104 : J = {0} := by
      by_contra blo_104
      simp [singleton_polynomial_family, blo_104] at ha
    exact absurd (by fin_cases i; simp [blo_104]) hi

end w_arith.AbelianHeights_1.curve_open_pair_data
