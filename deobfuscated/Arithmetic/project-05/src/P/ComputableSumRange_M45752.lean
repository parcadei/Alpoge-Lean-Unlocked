module
public import P.PartialRecursiveCondition_M74868

@[expose] public section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

namespace partial_recursive_condition

theorem computable_sum_range {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have exists_square_parameter_configuration : Computable₂ fun (a : ℕ × ℕ) (p : ℕ × ℕ) => p.2 + B a.1 p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hB.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec Computable.snd (Computable.const 0) exists_square_parameter_configuration
  refine (hrec.of_eq fun a => ?_ : Computable fun a : ℕ × ℕ => ∑ d' ∈ Finset.range a.2, B a.1 d')
  obtain ⟨δ, n⟩ := a
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end partial_recursive_condition

open partial_recursive_condition in
theorem finset_partial_recursive : partial_recursive_condition := by
  intro B hB
  have hS := computable_sum_range hB
  have h : Computable₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst) (Computable.const 3))
      (hS.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd))
  exact h.of_eq fun _ => rfl

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
