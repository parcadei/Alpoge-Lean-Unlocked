module
public import P.ArithmeticProjectorCondition_M22359


@[expose] public section

namespace Corollaries_1

private theorem computable_mul_add (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

private theorem computable_binary_comp {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) {f g : ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable₂ fun d m => f (A d (g m)) :=
  hf.comp (hA.comp Computable.fst (hg.comp Computable.snd))

theorem dedekind_norm_condition_holds : binary_szpiro_bounds_computability := by
  intro A hA
  have hs : Computable szpiroIndex_1 := (computable_mul_add 36 40).of_eq fun _ => rfl
  have hf : Computable szpiro_index_bound := (computable_mul_add 3 7).of_eq fun _ => rfl
  have h1 : Computable₂ (szpiro_bound_of_binary_function A) := by
    have := computable_binary_comp hA (computable_mul_add 7 84) hs
    refine this.of_eq ?_
    intro p
    simp only [szpiro_bound_of_binary_function]
    ring
  have h2 : Computable₂ (szpiroFieldSharpConst_1 A) :=
    computable_binary_comp hA (computable_mul_add 7 72) hs
  have h3 : Computable₂ (szpiro_auxiliary_bound A) := by
    have := computable_binary_comp hA (computable_mul_add 2 24) hf
    refine this.of_eq ?_
    intro p
    simp only [szpiro_auxiliary_bound]
    ring
  have h4 : Computable₂ (szpiro_degree_bound_at_index A) :=
    computable_binary_comp hA (computable_mul_add 2 15) hf
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact ((computable_mul_add 7 84).comp (hA.comp Computable.id (Computable.const 40))).of_eq
    fun d => by simp only [id_eq, szpiro_degree_bound, szpiro_bound_of_binary_function, szpiroIndex_1]; ring

end Corollaries_1
