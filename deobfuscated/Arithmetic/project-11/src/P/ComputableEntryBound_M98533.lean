import P.ComputableNumberFieldMatrix_M55346
import P.ComputableFactorial_M70091
import P.ComputableNatLogTwo_M40306
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computable_coordinate_cutoff (hN : Computable N) (ht : Computable t) : Computable fun a => kappa4_1 (N a) (t
    a) :=
  (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 24) hN) (add_residue_representatives hN (computable_const_nat 1))) (add_residue_representatives ht (computable_const_nat 1))).of_eq fun _ => rfl

theorem computable_entry_bound (hN : Computable N) (ht : Computable t) : Computable fun a => kappa5_1 (N
    a) (t a) :=
  (cartier_operator_pow_sub_pow (computable_coordinate_cutoff hN ht) (computable_const_nat 2)).of_eq fun _ => rfl

theorem computable_kappa_six (hN : Computable N) (hq : Computable q) : Computable fun a => kappa6_1 (N a) (q
    a) :=
  (add_residue_representatives (PolynomialGrowthBounds.computable_nat_log_two.comp (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) (add_residue_representatives hq (computable_const_nat 1))) hN)) (computable_const_nat
      1)).of_eq
    fun _ => rfl

theorem computable_index_count (hN : Computable N) (hq : Computable q) : Computable fun a => kappa7_1 (N
    a) (q a) :=
  have hb := computable_kappa_six hN hq
  (add_residue_representatives (add_residue_representatives hN (coeff_mul_sub_extremes_mem (add_residue_representatives hb (computable_const_nat 1)) hN)) hb).of_eq fun _ => rfl

theorem computable_kappa_eight (hN : Computable N) (hq : Computable q) : Computable fun a => kappa8_1 (N
    a) (q a) :=
  (add_residue_representatives (add_residue_representatives (computable_kappa_six hN hq) (coeff_mul_sub_extremes_mem (computable_const_nat 2) (computable_index_count hN hq))) (computable_const_nat
      4)).of_eq fun _ => rfl

theorem computable_packing_index_bound (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa9_1 (N a) (q a) (t a) :=
  (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 16) hN) (computable_kappa_eight hN hq)) (add_residue_representatives ht (computable_const_nat 1))).of_eq fun _ => rfl

theorem computable_kappa_ten (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa10_1 (N a) (q a) (t a) :=
  (computable_nat_sub (cartier_operator_pow_sub_pow (computable_const_nat 4) (computable_nat_div (add_residue_representatives (add_residue_representatives (add_residue_representatives (computable_packing_index_bound hN hq ht) (computable_const_nat 3))
    (computable_kappa_six hN hq)) (computable_const_nat 1)) (computable_const_nat 2))) (computable_const_nat 1)).of_eq fun _ => rfl

theorem computable_kappa_eleven (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa11_1 (N a) (q a) (d a) (t a) :=
  (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hd) (cartier_operator_pow_sub_pow hN (computable_const_nat 2)))
    (add_residue_representatives (computable_packing_index_bound hN hq ht) (computable_kappa_eight hN hq))) (computable_const_nat 1)).of_eq fun _ => rfl

theorem computable_kappa_twelve (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa12_1 (N a) (q a) (d a) (t a) :=
  have hm := computable_kappa_ten hN hq ht
  (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 4) hm) (computable_const_nat 4)) (add_residue_representatives hm (computable_const_nat 1)))
    (add_residue_representatives (computable_entry_bound hN ht) (computable_const_nat 1))) (coeff_mul_sub_extremes_mem (computable_const_nat 8) (computable_kappa_eleven hN hq hd ht))) (computable_const_nat
        5)).of_eq
    fun _ => rfl

theorem computable_polynomial_family_bound (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa13_1 (N a) (q a) (d a) (t a) :=
  (coeff_mul_sub_extremes_mem hd (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (add_residue_representatives (computable_kappa_ten hN hq ht) (computable_const_nat 1)) hN)
    (add_residue_representatives (computable_packing_index_bound hN hq ht) (computable_kappa_eight hN hq))) (computable_const_nat 1))).of_eq fun _ => rfl

theorem computable_auxiliary_constant (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa14_1 (N a) (q a) (d a) (t a) :=
  (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hN (add_residue_representatives (computable_packing_index_bound hN hq ht) (computable_kappa_eight hN hq))) (computable_kappa_twelve hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem computable_kappa_fifteen (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa15_1 (N a) (q a) (t a) :=
  (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_packing_index_bound hN hq ht) hN) (computable_entry_bound hN ht)).of_eq fun _ => rfl

theorem computable_kappa_sixteen (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa16_1 (N a) (q a) (d a) (t a) :=
  have hm := computable_kappa_ten hN hq ht
  have hD := computable_auxiliary_constant hN hq hd ht
  (add_residue_representatives (cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives hD (coeff_mul_sub_extremes_mem (computable_const_nat 2) hm)) (computable_const_nat 4)) (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 4) hm) (computable_const_nat 2)))
    (coeff_mul_sub_extremes_mem (add_residue_representatives hm (computable_const_nat 1)) hD)).of_eq
    fun _ => rfl

theorem computable_kappa_seventeen (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa17_1 (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_kappa_twelve hN hq hd ht
  have hA := computable_kappa_eleven hN hq hd ht
  (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hd hN) (add_residue_representatives hu (computable_const_nat 1)))
    (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hT) (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hA) (computable_polynomial_family_bound hN hq hd
        ht))
      (coeff_mul_sub_extremes_mem (computable_const_nat 2) hA))) hT) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (computable_kappa_sixteen hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem computable_kappa_twenty (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa20_1 (N a) (q a) (t a) :=
  (coeff_mul_sub_extremes_mem hq (cartier_operator_pow_sub_pow (add_residue_representatives (computable_entry_bound hN ht) (computable_const_nat 1)) hN)).of_eq fun _ => rfl

theorem computable_linear_degree_bound (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa21_1 (N a) (q a) (d a) (t a) :=
  have hA := computable_kappa_eleven hN hq hd ht
  (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 4) hA) (computable_polynomial_family_bound hN hq hd ht)) (coeff_mul_sub_extremes_mem (computable_const_nat 4) hA))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_kappa_fifteen hN hq ht) (computable_kappa_twenty hN hq ht))
      (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) hd) hN) (computable_const_nat 8)))) (coeff_mul_sub_extremes_mem (computable_const_nat 4) hN)) (computable_const_nat
          4)).of_eq fun _ => rfl

end Constants

theorem recursive_packing_bound_succ (N q d t u j : ℕ) : recursive_packing_bound N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * kappa16_1 N q d t)
      (fun _ x => x + kappa16_1 N q d t + (d - 1) * (4 * (x + kappa16_1 N q d t) + 2 + kappa17_1 N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show recursive_packing_bound N q d t u (j + 1 + 1) = recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t +
      (d - 1) * (4 * (recursive_packing_bound N q d t u (j + 1) + kappa16_1 N q d t) + 2 + kappa17_1 N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computable_recursive_packing_bound (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => recursive_packing_bound (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_kappa_sixteen hN hq hd ht
  have hC := computable_kappa_seventeen hN hq hd ht hu
  have exists_square_parameter_configuration : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + kappa16_1 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + kappa16_1 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          kappa17_1 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    add_residue_representatives (add_residue_representatives e2 (hK.comp f1)) (coeff_mul_sub_extremes_mem (computable_nat_sub (hd.comp f1) (computable_const_nat 1))
      (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 4) (add_residue_representatives e2 (hK.comp f1))) (computable_const_nat 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (coeff_mul_sub_extremes_mem (hd.comp Computable.fst) (hK.comp Computable.fst)) exists_square_parameter_configuration.to₂
  refine (Computable.nat_casesOn hj (computable_const_nat 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (recursive_packing_bound_succ (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_iterated_packing_bound (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa19_1 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 4) (add_residue_representatives (computable_recursive_packing_bound hN hq hd ht hu (computable_nat_sub hj (computable_const_nat 1)))
    (computable_kappa_sixteen hN hq hd ht))) (computable_const_nat 2)) (computable_kappa_seventeen hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_auxiliary_degree_power (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa22_1 (N a) (q a) (d a) (t a) (u a) :=
  (cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives
      (add_residue_representatives
    (add_residue_representatives (add_residue_representatives hN hq) hd) ht) hu) (computable_kappa_ten hN hq ht)) (computable_entry_bound hN ht))
    (computable_kappa_eleven hN hq hd ht)) (computable_kappa_twelve hN hq hd ht)) (computable_polynomial_family_bound hN hq hd ht))
    (computable_kappa_fifteen hN hq ht)) (computable_auxiliary_constant hN hq hd ht)) (computable_kappa_sixteen hN hq hd ht))
    (computable_kappa_seventeen hN hq hd ht hu)) (computable_recursive_packing_bound hN hq hd ht hu (add_residue_representatives hd (computable_const_nat 1))))
    (computable_iterated_packing_bound hN hq hd ht hu (add_residue_representatives hd (computable_const_nat 1)))) (computable_linear_degree_bound hN hq hd ht))
    (computable_kappa_twenty hN hq ht)) (computable_const_nat 10)) (computable_const_nat 8)).of_eq fun _ => rfl

end Degrees

theorem primitive_recursion_condition_holds_1 : primitive_recursion_condition := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_auxiliary_degree_power hN hq hd ht hu
  exact (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (add_residue_representatives (hB.comp (coeff_mul_sub_extremes_mem (computable_const_nat 5) (cartier_operator_pow_sub_pow hk (computable_const_nat 2)))) (computable_const_nat 1)) (add_residue_representatives hcF
      (computable_const_nat 1)))
    (add_residue_representatives hu (computable_const_nat 1))) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 6) (cartier_operator_pow_sub_pow hd (computable_const_nat 2))) (cartier_operator_pow_sub_pow hN (computable_const_nat
        2)))).of_eq fun _ => rfl

end ExplicitBounds_1.EffectiveSubspace_1
