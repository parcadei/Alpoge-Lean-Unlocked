module

public import P.ResiduePairingComm_M18736
public import P.CardReciprocalQuadruplesLe_M96949

@[expose] public section

namespace ZMod

private lemma conj_residue_pairing (n : ℕ) [NeZero n] (a b : ZMod n) :
    (starRingEnd ℂ) (residue_pairing n a b) =
      ∑ x : (ZMod n)ˣ, stdAddChar (-(a * (x : ZMod n) + b * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) := by
  rw [residue_pairing, map_sum]
  simp_rw [← AddChar.map_neg_eq_conj]

private lemma residue_pairing_fourth_power_expansion (n : ℕ) [NeZero n] (a b : ZMod n) :
    ((‖residue_pairing n a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ x : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ,
        stdAddChar (a * (((x.1 : ZMod n) + (x.2.1 : ZMod n)) -
          ((x.2.2.1 : ZMod n) + (x.2.2.2 : ZMod n)))) *
        stdAddChar (b * ((((x.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.1⁻¹ : (ZMod n)ˣ) : ZMod n)) -
          (((x.2.2.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.2.2⁻¹ : (ZMod n)ˣ) : ZMod n)))) := by
  have h4 : ((‖residue_pairing n a b‖ ^ 4 : ℝ) : ℂ) =
      (residue_pairing n a b * residue_pairing n a b) *
        ((starRingEnd ℂ) (residue_pairing n a b) * (starRingEnd ℂ) (residue_pairing n a b)) := by
    have h := Complex.mul_conj' (residue_pairing n a b)
    push_cast
    linear_combination (-(residue_pairing n a b * (starRingEnd ℂ) (residue_pairing n a b)) -
      (‖residue_pairing n a b‖ : ℂ) ^ 2) * h
  rw [h4, conj_residue_pairing, residue_pairing]
  simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ =>
    Finset.sum_congr rfl fun x₄ _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring


theorem residue_pairing_fourth_moment (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ∑ b : ZMod n, ‖residue_pairing n a b‖ ^ 4 =
      (n : ℝ) ^ 2 * (unit_quadruples (ZMod n)).card := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, residue_pairing_fourth_power_expansion]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar n), ZMod.card]
  rw [unit_quadruples, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sub_eq_zero]
  split_ifs <;> simp_all [sq]

end ZMod
