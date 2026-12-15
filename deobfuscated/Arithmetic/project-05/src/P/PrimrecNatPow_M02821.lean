module
public import P.ComputableBoundCondition_M36100

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

private theorem primrec_nat_pow_3 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem tower_eq_iterate_two_pow (m n : ℕ) : AbcStatement_1.tower_1 m n = (fun y : ℕ => 2 ^ y)^[m] n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem computability_statement : computable_bound_condition := by
  have h : Primrec fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_nat_pow_3.comp (Primrec.const 2) Primrec.snd).to₂
  have h₂ : Primrec₂ AbcStatement_1.tower_1 := h.of_eq fun p => (tower_eq_iterate_two_pow p.1 p.2).symm
  exact h₂.to_comp

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
