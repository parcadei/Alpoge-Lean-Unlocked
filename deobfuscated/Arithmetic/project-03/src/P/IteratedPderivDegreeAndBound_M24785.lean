module
public import P.Core_M77255
public import P.ExistsBoundedMatrixChain_M77909
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace Corollaries_1.DifferentialMatrixModel
open MvPolynomial w_arith.V.EffectiveForm_1

namespace bounded_variable_elimination

theorem iterated_pderiv_degree_and_bound {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (l : List σ) :
    Bounded_1 (2 ^ l.length * g) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using hP
  | cons i l ih =>
    have h := bombieri_lang_height_conjecture_1.bounded_pderiv_3 ih i
    rw [List.length_cons, pow_succ, mul_comm (2 ^ l.length) 2, mul_assoc]
    exact h

end bounded_variable_elimination

open bounded_variable_elimination in
theorem bounded_elimination : bounded_variable_elimination := by
  intro g Z F _ _ _ _ U H z hH hE hX
  obtain ⟨P, hP0, hPb, hPz⟩ := hX
  have hinj : Function.Injective (map (algebraMap ℤ F) : MvPolynomial U ℤ → MvPolynomial U F) :=
    map_injective _ (algebraMap ℤ F).injective_int
  obtain ⟨l, j, hl, hle_121⟩ := w_arith.V.EffectiveForm_1.polynomial_relation_condition_1.mat_100 Z ℤ F U H z P hE
    (fun h0 => hP0 (hinj (by rw [h0, map_zero]))) hPz
  have hg : g ≤ 2 ^ g * g := Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)
  refine ⟨j, j.2, _, fun i => ?_, hle_121⟩
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    refine bombieri_lang_height_conjecture_1.bounded_rename_of_le (bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_ (iterated_pderiv_degree_and_bound hPb l)) _
    exact Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos (hl.trans hPb.1))
  · rw [Function.update_of_ne hi]
    exact bombieri_lang_height_conjecture_1.effective_form_bound_mono hg (hH i)

end Corollaries_1.DifferentialMatrixModel
