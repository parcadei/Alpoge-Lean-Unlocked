import P.Kappa28_M80373
import P.ComputableEntryBound_M98533
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computable_dimension_constant (hd : Computable d) : Computable fun a => kappa3_1 (d a) :=
  (coeff_mul_sub_extremes_mem (computable_const_nat 16) (cartier_operator_pow_sub_pow (add_residue_representatives hd (computable_const_nat 1)) (computable_const_nat 2))).of_eq fun _ => rfl

private theorem computable_rank_constant (hN : Computable N) (hd : Computable d) :
    Computable fun a => kappa24_1 (N a) (d a) :=
  have exists_normalized_moment_derivative := add_residue_representatives hd (computable_const_nat 1)
  (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 16) (cartier_operator_pow_sub_pow exists_normalized_moment_derivative (computable_const_nat 2))) (coeff_mul_sub_extremes_mem exists_normalized_moment_derivative (cartier_operator_pow_sub_pow hN (computable_const_nat 2))))
    (coeff_mul_sub_extremes_mem exists_normalized_moment_derivative hN)) (coeff_mul_sub_extremes_mem (computable_const_nat 2) hN)) hd) (computable_const_nat 3)).of_eq fun _ => rfl

private theorem computable_kappa25_comp (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa25_1 (N a) (q a) (d a) (t a) (u a) :=
  (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) (add_residue_representatives hN (computable_const_nat 1))) (add_residue_representatives (computable_polynomial_family_bound hN hq hd ht) (computable_const_nat 1)))
    (computable_rank_constant hN hd)).of_eq fun _ => rfl

private theorem computable_family_bound (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa26_1 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computable_kappa_twenty hN hq ht
  have hg := computable_kappa_fifteen hN hq ht
  have hr := computable_entry_bound hN ht
  (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_dimension_constant hd)
    (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (computable_const_nat 2) (coeff_mul_sub_extremes_mem hn hd)) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives hd (computable_const_nat 2)) hg)
        hn))
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hg hn) hd)) hn) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hr hn) hd)) (coeff_mul_sub_extremes_mem hr hd))) hN) (computable_const_nat
          1)).of_eq fun _ => rfl

private theorem computable_independence_bound_1 (hN : Computable N) (hd : Computable d) (hu :
    Computable u) :
    Computable fun a => kappa27_1 (N a) (q a) (d a) (t a) (u a) :=
  (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (computable_factorial_3 hN))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 64) (cartier_operator_pow_sub_pow (add_residue_representatives hd (computable_const_nat 1)) (computable_const_nat 3))) (add_residue_representatives hu (computable_const_nat 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem computable_bound_spec_1 : kappa28_computability := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (computable_kappa_fifteen hN hq ht) (computable_entry_bound hN ht))
      (coeff_mul_sub_extremes_mem (computable_polynomial_family_bound hN hq hd ht) hd)) hd) (computable_const_nat 4))
    (add_residue_representatives (add_residue_representatives (add_residue_representatives (computable_kappa25_comp (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computable_family_bound (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computable_independence_bound_1 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computable_const_nat
          1))).of_eq
    fun _ => rfl

end ExplicitBounds_1.EffectiveSubspace_1
