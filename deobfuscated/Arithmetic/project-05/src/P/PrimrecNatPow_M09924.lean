module
public import P.FieldHeightBound_M04249

@[expose] public section

namespace Corollaries_1

private theorem primrec_nat_pow_2 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_number_field_bound_2 : Primrec₂ field_height_bound_2 := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have blo_104 : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hc : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have exists_normalized_moment_derivative : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hd (hc 1)
  have h3 : Primrec fun p : ℕ × ℕ => 3 ^ p.2 := primrec_nat_pow_2.comp (hc 3) blo_104
  have h2 : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) := primrec_nat_pow_2.comp (hc 2) exists_normalized_moment_derivative
  have h_loc_102 : Primrec fun p : ℕ × ℕ => 9 ^ (p.1 * p.2) :=
    primrec_nat_pow_2.comp (hc 9) (Primrec.nat_mul.comp hd blo_104)
  have hbase : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2 h_loc_102) (hc 1)
  have ten_101 : Primrec fun p : ℕ × ℕ => (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1) :=
    primrec_nat_pow_2.comp hbase exists_normalized_moment_derivative
  have szp_100 : Primrec fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) :=
    Primrec.nat_mul.comp h3 (Primrec.nat_mul.comp hd ten_101)
  exact szp_100

theorem natural_computability_condition : number_field_bound_condition_8 :=
  primrec_number_field_bound_2.to_comp

end Corollaries_1
