module
public import P.FgAdjoinAndIsTranscendenceBasis_M74337
public import P.IsIntegralOfMemGeneratedField_M02251

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma zero_is_integral_point : is_integral_point val (0 : W.toAffine.Point) := Or.inl rfl

private lemma is_integral_point.neg' (hW : ShortWeierstrassForm val W) {T : W.toAffine.Point}
    (hT : is_integral_point val T) : is_integral_point val (-T) := by
  classical
  simpa using is_integral_point.fg_adjoin_and_is_transcendence_basis hW zero_is_integral_point hT

open Classical in
private lemma is_integral_point.add' (hW : ShortWeierstrassForm val W) {S T : W.toAffine.Point}
    (hS : is_integral_point val S) (hT : is_integral_point val T) :
    is_integral_point val (S + T) := by
  simpa using is_integral_point.fg_adjoin_and_is_transcendence_basis hW hS (is_integral_point.neg' hW hT)

open Classical in
private lemma is_integral_point.integral_point_nsmul (hW : ShortWeierstrassForm val W) {T : W.toAffine.Point}
    (hT : is_integral_point val T) (n : ℕ) : is_integral_point val (n • T) := by
  induction n with
  | zero => simpa using (zero_is_integral_point : is_integral_point val (0 : W.toAffine.Point))
  | succ n ih => simpa [succ_nsmul] using is_integral_point.add' hW ih hT

open Classical in
private lemma integral_point_of_scalar_multiple (hW : ShortWeierstrassForm val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) {d : ZMod p} (hd : d ≠ 0) {a : Fin 2 → ZMod p}
    (h : is_integral_point val (e (d • a))) : is_integral_point val (e a) := by
  have hk := is_integral_point.integral_point_nsmul hW h (d⁻¹).val
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hk
  exact hk
open Classical in
theorem torsion_scalar_integrality_constraint (hW : ShortWeierstrassForm val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (he : Function.Injective e) (c : ZMod p)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (nor_101 : c ≠ -1)
    (h_loc_24305 : ∀ a, val ((e a).xRep 0) ≤ 1 → val ((e (c • a)).xRep 0 - (e a).xRep 0) < 1) :
    ∀ a, a ≠ 0 → is_integral_point val (e a) := by
  intro a ha
  by_contra hk
  have hk' := hk
  simp only [is_integral_point, not_or, not_lt] at hk'
  obtain ⟨h_loc_7203, hx1⟩ := hk'
  have eva_108 : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans e.map_zero.symm))
  have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
  have hx2 : val ((e (c • a)).xRep 0) ≤ 1 := by
    have h : (e (c • a)).xRep 0 = ((e (c • a)).xRep 0 - (e a).xRep 0) + (e a).xRep 0 := by ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (h_loc_24305 a hx1).le hx1)
  have h_ne_zero_1003 : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have h_le_6513 : c + 1 ≠ 0 := fun h => nor_101 (eq_neg_of_add_eq_zero_left h)
  rcases integral_add_or_sub hW (eva_108 _ hca) h_loc_7203 hx2 hx1 (h_loc_24305 a hx1) with h | h
  · rw [← map_add, ← one_smul (ZMod p) a, smul_smul, mul_one, ← add_smul] at h
    exact hk (integral_point_of_scalar_multiple hW e h_le_6513 h)
  · rw [← map_sub, ← one_smul (ZMod p) a, smul_smul, mul_one, ← sub_smul] at h
    exact hk (integral_point_of_scalar_multiple hW e h_ne_zero_1003 h)

end Corollaries_1
