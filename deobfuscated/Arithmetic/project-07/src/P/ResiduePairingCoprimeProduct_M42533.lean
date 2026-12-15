module

public import P.ResiduePairingComm_M18736
public import P.StandardCharacterCastCoprimeProduct_M82518


@[expose] public section

namespace ZMod

private noncomputable def units_chinese_remainder {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (chineseRemainder hmn).toMulEquiv).trans MulEquiv.prodUnits

private lemma crt_units_fst {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((units_chinese_remainder hmn x).1 : (ZMod m)ˣ) : ZMod m) =
      castHom (dvd_mul_right m n) (ZMod m) (x : ZMod (m * n)) := by
  simp [units_chinese_remainder, MulEquiv.prodUnits, chineseRemainder, Prod.fst_zmod_cast]

private lemma crt_units_snd {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((units_chinese_remainder hmn x).2 : (ZMod n)ˣ) : ZMod n) =
      castHom (dvd_mul_left n m) (ZMod n) (x : ZMod (m * n)) := by
  simp [units_chinese_remainder, MulEquiv.prodUnits, chineseRemainder, Prod.snd_zmod_cast]

private lemma standard_character_chinese_remainder {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (y : ZMod (m * n)) :
    stdAddChar y =
      stdAddChar (castHom (dvd_mul_right m n) (ZMod m) y * (n : ZMod m)⁻¹) *
        stdAddChar (castHom (dvd_mul_left n m) (ZMod n) y * (m : ZMod n)⁻¹) := by
  have key := standard_character_cast_coprime_product hmn (y.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at key
  rw [key, castHom_apply, castHom_apply, cast_eq_val, cast_eq_val]

theorem residue_pairing_coprime_product {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (h k : ℤ) :
    residue_pairing (m * n) h k =
      residue_pairing m (h * (n : ZMod m)⁻¹) (k * (n : ZMod m)⁻¹) *
        residue_pairing n (h * (m : ZMod n)⁻¹) (k * (m : ZMod n)⁻¹) := by
  rw [residue_pairing, residue_pairing, residue_pairing, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (units_chinese_remainder hmn).toEquiv _ _ fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [standard_character_chinese_remainder hmn, ← Prod.fst_inv, ← Prod.snd_inv, ← map_inv,
    crt_units_fst, crt_units_fst, crt_units_snd,
    crt_units_snd]
  simp only [map_add, map_mul, map_intCast]
  congr 2 <;> ring

end ZMod
