import P.FgAdjoinAndIsTranscendenceBasis_M49544
import P.Core_M85275
import P.FgAdjoinAndIsTranscendenceBasis_M84615
import P.HeightErrorBound_M47004
import P.AbcCoreBound_M88936
import P.AdmissibleErrorBoundSingletonAdd_M19659
import P.Core_M51242

namespace w_arith.ExplicitConstantsForm_1
open AbcStatement_1

def integerConstant_1 (n : ℕ) : ℕ := tower_1 3 (12 * n + 90)

def degree_step_bound (d n : ℕ) : ℕ := tower_1 2 (2500 * 2 ^ d * (n + 2))

def sharpConstant_1 (d n : ℕ) : ℕ := tower_1 (100 * (d + 1)) (d + n)

theorem natural_inequality_at_reciprocal (n : ℕ) : NaturalInequalityAt_1 (1 / (n + 1)) (integerConstant_1 n) := abc_inequality n

theorem etale_solution_of_degree_step (d n : ℕ) : EtaleSolution d (1 / (n + 1)) (degree_step_bound d n) := rational_abc_bound_holds d n

theorem sharp_abc_reciprocal_bound (d n : ℕ) : SharpInequalityAt_1 d (1 / (n + 1)) (sharpConstant_1 d n) := exists_symplectic_action_with_shift.abc_core_estimate d n

theorem primrec_tower : Primrec₂ tower_1 := by
  have e : ∀ h x, (fun y => 2 ^ y)^[h] x = tower_1 h x := fun h x => by
    induction h with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply', ih, tower_1]
  exact (Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) y => 2 ^ y) .fst .snd
    ((ArithmeticGrowth.primrec_tower_1 1).comp .snd).to₂).of_eq fun p => e p.1 p.2

theorem primrec_integer_constant : Primrec integerConstant_1 :=
  primrec_tower.comp (.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 12) .id) (.const 90))

theorem primrec_degree_step_bound : Primrec₂ degree_step_bound :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => tower_1 2 (c * tower_1 1 d * (n + 2)) :=
    primrec_tower.comp (.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c)
      (primrec_tower.comp (.const 1) .fst)) (Primrec.nat_add.comp .snd (.const 2)))
  top 2500

theorem primrec_sharp_constant : Primrec₂ sharpConstant_1 :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => tower_1 (c * (d + 1)) (d + n) :=
    primrec_tower.comp (Primrec.nat_mul.comp (.const c) (Primrec.succ.comp .fst)) Primrec.nat_add
  top 100

end w_arith.ExplicitConstantsForm_1
