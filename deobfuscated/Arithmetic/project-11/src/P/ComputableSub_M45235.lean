import P.DegreeGrowthBound_M10391
import P.ComputableConstNat_M19983
import P.DimensionBound_M74725

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1

def computable_bound_condition_1 : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => tower_degree_bound_1 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => scaled_degree_growth_bound (tower_degree_bound_1 B) a.1 a.2)

theorem log_two_succ (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem primrec_log_two : Primrec (Nat.log 2) := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (ten_101.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [log_two_succ, ← ih]

theorem com_103 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_dimension_bound_1 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => dimension_bound (n a) (d a) (t a) := by
  have he : Computable fun a => polynomial_degree_bound_three_params (n a) (d a) (t a) :=
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 32) hn) (cartier_operator_pow_sub_pow hd (computable_const_nat 2))) (add_residue_representatives ht (computable_const_nat 1))
  have hK : Computable fun a => polynomial_complexity_bound_5 (n a) (d a) (t a) :=
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (com_103 hd (computable_const_nat 1)) (add_residue_representatives hn (computable_const_nat 2))) (add_residue_representatives he (computable_const_nat 1))
  have hE : Computable fun a => size_bound_3 (2 * (n a - 1)) (polynomial_degree_bound_three_params (n a) (d a) (t a)) :=
    have hS := coeff_mul_sub_extremes_mem (computable_const_nat 2) (com_103 hn (computable_const_nat 1))
    cartier_operator_pow_sub_pow (add_residue_representatives (add_residue_representatives he hS) (computable_const_nat 4)) (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) hS) (computable_const_nat 2))
  have hh : Computable fun a => auxiliary_dimension_bound_2 (n a) (d a) (t a) :=
    add_residue_representatives (add_residue_representatives hE hK) (coeff_mul_sub_extremes_mem (computable_const_nat 4) hn)
  exact add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 6) hh) he) (coeff_mul_sub_extremes_mem (computable_const_nat 8) (add_residue_representatives hd (computable_const_nat 2)))

theorem computable_specialization_bound {α : Type} [Primcodable α] {B : ℕ → ℕ} (coordinate_transform : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => tower_degree_bound_1 B (n a) (d a) (t a) := by
  have hk := computable_dimension_bound_1 hn hd ht
  have hB : Computable fun a => B (dimension_bound (n a) (d a) (t a)) := coordinate_transform.comp hk
  have hL : Computable fun a =>
      auxiliary_degree_bound (B (dimension_bound (n a) (d a) (t a))) (B (dimension_bound (n a) (d a) (t a))) (dimension_bound (n a) (d a)
          (t a)) :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives hB hB) (computable_const_nat 1)) (cartier_operator_pow_sub_pow (add_residue_representatives hk (computable_const_nat 1)) (computable_const_nat 2))
  exact coeff_mul_sub_extremes_mem (add_residue_representatives hL (computable_const_nat 1)) (cartier_operator_pow_sub_pow (add_residue_representatives hd (computable_const_nat 2)) (computable_const_nat 2))

theorem computable_parameter_bound : computable_bound_condition_1 := by
  intro B coordinate_transform
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_specialization_bound coordinate_transform h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => degree_growth_bound_3 a.1 a.2 :=
    add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 12) (add_residue_representatives (primrec_log_two.to_comp.comp hd) (computable_const_nat 1)))
      (cartier_operator_pow_sub_pow (add_residue_representatives ht (computable_const_nat 1)) (computable_const_nat 2))) (computable_const_nat 2)
  have hT : Computable fun a : ℕ × ℕ => unary_polynomial_degree_bound a.2 := add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 12) ht) (computable_const_nat 11)
  exact coeff_mul_sub_extremes_mem (add_residue_representatives hd (computable_const_nat 4)) (add_residue_representatives (computable_specialization_bound coordinate_transform hN hd hT)
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 8) (add_residue_representatives hd (computable_const_nat 2))) (add_residue_representatives ht (computable_const_nat 1))))

end ExplicitBounds_1.PolynomialGrowthBounds
