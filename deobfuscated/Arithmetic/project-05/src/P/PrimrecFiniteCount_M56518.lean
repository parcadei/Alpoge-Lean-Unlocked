module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

private theorem primrec_finite_count :
    Primrec fun p : ℕ × ℕ × ℕ => computable_cardinality_bound_1 p.1 p.2.1 p.2.2 := by
  unfold computable_cardinality_bound_1
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hκ : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hC : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h4 : Primrec fun p : ℕ × ℕ × ℕ => 4 * p.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) hκ
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hk h4) hC) (Primrec.const 8)

theorem finite_count_computability : finite_computation_condition_1 :=
  primrec_finite_count.to_comp

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
