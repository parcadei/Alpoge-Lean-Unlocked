module
public import P.BoundedLinearNoetherNormalization_M44117
public import Mathlib.Combinatorics.Nullstellensatz

public section

namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

theorem polynomial_system_condition_39 : polynomial_integral_condition_1 := by
  intro F σ _ _ _ P D hP hD
  classical
  by_contra h
  push Not at h
  refine hP (eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → F)) (fun i => ?_) (fun x hx => ?_))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans hD)
  · choose n hn hnx using fun i => Finset.mem_image.mp (hx i)
    have hx' : x = fun i => (n i : F) := funext fun i => (hnx i).symm
    subst hx'
    exact h n fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hn i))

end w_arith.V.EffectiveForm_1.Pol_100
