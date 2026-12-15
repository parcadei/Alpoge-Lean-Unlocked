module
public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

private theorem primrec_nat_pow_1 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_max_one_pow {K : ℕ → ℕ} (hK : Computable K) {a : ℕ → ℕ}
    (ha : Primrec a) (e : ℕ) : Computable fun m => max (K (a m)) 1 ^ e := by
  have hmax : Primrec fun n : ℕ => max n 1 :=
    Primrec.nat_max.comp Primrec.id (Primrec.const 1)
  have ten_101 : Primrec fun n : ℕ => max n 1 ^ e :=
    primrec_nat_pow_1.comp hmax (Primrec.const e)
  exact ten_101.to_comp.comp (hK.comp ha.to_comp)

private theorem primrec_szpiro_index : Primrec szpiroIndex_1 := by
  show Primrec fun m => 36 * m + 40
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

private theorem primrec_szpiro_bound : Primrec szpiro_index_bound := by
  show Primrec fun m => 3 * m + 7
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 7)

private theorem computable_szpiro_bound_1 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (szpiro_bound_of_unary_function K) := by
  show Computable fun m => 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex_1 m)) 1 ^ 7
  exact (Primrec.nat_mul.comp (Primrec.const (6 ^ 12 * 36 ^ 7)) Primrec.id).to_comp.comp
    (computable_max_one_pow hK primrec_szpiro_index 7)

theorem dedekind_ideal_condition_holds_5 : unary_szpiro_bounds_computability := by
  intro K hK
  refine ⟨?_, ?_, computable_szpiro_bound_1 hK, ?_, ?_, ?_, ?_⟩
  · exact computable_max_one_pow hK primrec_szpiro_index 3
  · exact computable_max_one_pow hK primrec_szpiro_index 7
  · show Computable fun X => szpiro_bound_of_unary_function K 0 * X ^ 7
    exact (Primrec.nat_mul.comp (Primrec.const (szpiro_bound_of_unary_function K 0))
      (primrec_nat_pow_1.comp Primrec.id (Primrec.const 7))).to_comp
  · show Computable fun m => 2 * max (K (szpiro_index_bound m)) 1 + 8
    have h := computable_max_one_pow hK primrec_szpiro_bound 1
    simp only [pow_one] at h
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 8)).to_comp.comp h
  · show Computable fun m => 3888 * max (K (szpiro_index_bound m)) 1 ^ 2
    exact (Primrec.nat_mul.comp (Primrec.const 3888) Primrec.id).to_comp.comp
      (computable_max_one_pow hK primrec_szpiro_bound 2)
  · show Computable fun m => (14 * m + 14) ^ 2 ^ (7 * m + 7) * szpiro_bound_of_unary_function K 0
    have hbase : Primrec fun m : ℕ => 14 * m + 14 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) Primrec.id)
        (Primrec.const 14)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Primrec fun m : ℕ => 2 ^ (7 * m + 7) :=
      primrec_nat_pow_1.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id)
          (Primrec.const 7))
    exact (Primrec.nat_mul.comp (primrec_nat_pow_1.comp hbase parabolic_lie_automorphism_exp_of_nilpotent_ad)
      (Primrec.const (szpiro_bound_of_unary_function K 0))).to_comp

end Corollaries_1
