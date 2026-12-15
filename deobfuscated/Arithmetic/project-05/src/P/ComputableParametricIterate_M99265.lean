module
public import P.IsDedekindBound_M41487
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

private theorem computable_parametric_iterate {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  refine (Computable.nat_rec (g := Prod.snd) (h := fun _ q => G q.2) Computable.fst
    Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun ⟨n, b⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G n b).symm

theorem partial_recursive_condition_1 : dedekind_extension_condition_89 := by
  intro G hG
  have hI := computable_parametric_iterate hG
  exact ⟨fun k => hI.comp ((Computable.const _).pair Computable.id),
    hI.comp ((hI.comp ((Computable.const 99).pair Computable.id)).pair Computable.id)⟩

end Corollaries_1.NumberFieldPolynomials_4
