module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace ZMod

noncomputable def residue_pairing (n : ℕ) [NeZero n] (h k : ZMod n) : ℂ :=
  ∑ x : (ZMod n)ˣ, stdAddChar (h * (x : ZMod n) + k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))

theorem residue_pairing_comm (n : ℕ) [NeZero n] (h k : ZMod n) :
    residue_pairing n h k = residue_pairing n k h :=
  Fintype.sum_equiv (Equiv.inv _) _ _ fun x => by
    simp only [Equiv.inv_apply, inv_inv]
    rw [add_comm]

theorem residue_pairing_mul_unit (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (h k : ZMod n) :
    residue_pairing n (u * h) k = residue_pairing n h (u * k) :=
  Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => by
    congr 1
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    linear_combination (-(k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) * u.mul_inv

end ZMod
