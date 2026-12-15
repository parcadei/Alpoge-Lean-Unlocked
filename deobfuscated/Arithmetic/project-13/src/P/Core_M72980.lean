import P.Jump_M80674
import P.Sized_M19029
import P.ProjectiveImageCriterion_M00680
import P.NumberFieldPolynomialCondition_M06147

section

namespace w_arith.V.EffectiveForm_1
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem StableLiftFamily.at {i : ℕ} (h : StableLiftFamily G^[99 ^ i] P) (hG : Num_100 G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.polynomial_cost_le_iterate hij)

theorem StableLiftFamily.next {i : ℕ} (h : StableLiftFamily G^[99 ^ i] P) (hG : Num_100 G) (hi : i ≤ 99 := by norm_num) :
    StableLiftFamily (jump_1 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.iterate_pow_le_jump hi b).trans (h' b)

end w_arith.V.EffectiveForm_1
