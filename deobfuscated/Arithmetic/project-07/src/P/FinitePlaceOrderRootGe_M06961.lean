module
public import P.NumberFieldBoundParameters_M94702

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma finite_place_order_zero {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    finite_place_order w (0 : L) = 0 := by
  simp [finite_place_order]

private lemma finite_place_order_mul_2 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : finite_place_order w (a * b) = finite_place_order w a + finite_place_order w b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  simp only [finite_place_order, map_mul, WithZero.log_mul ha' hb']
  ring

private lemma finite_place_order_pow {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (a : L) (k : ℕ) : finite_place_order w (a ^ k) = k * finite_place_order w a := by
  simp only [finite_place_order, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma valuation_lt_of_order_gt {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : finite_place_order w b < finite_place_order w a) : w.valuation L a < w.valuation L b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [← WithZero.log_lt_log ha' hb']
  simp only [finite_place_order] at h
  omega

theorem finite_place_order_root_ge {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (P : Polynomial L) (hP : P.Monic) (B : ℝ) (hB : B ≤ 0)
    (hc : ∀ k < P.natDegree, ((P.natDegree - k : ℕ) : ℝ) * B ≤ finite_place_order w (P.coeff k))
    (x : L) (hx : P.eval x = 0) : B ≤ finite_place_order w x := by
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [finite_place_order_zero] at hlt
    push_cast at hlt
    linarith
  have h_ne_zero_302 : x ^ P.natDegree ≠ 0 := pow_ne_zero _ hx0
  have height_cons_one_le_sum : w.valuation L (x ^ P.natDegree) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_302
  have hsum : P.eval x = ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i + x ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
  have hxd : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  have key : w.valuation L (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) <
      w.valuation L (x ^ P.natDegree) := by
    apply Valuation.map_sum_lt _ height_cons_one_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, zero_mul, map_zero]
      exact zero_lt_iff.2 height_cons_one_le_sum
    · apply valuation_lt_of_order_gt w (mul_ne_zero h0 (pow_ne_zero _ hx0)) h_ne_zero_302
      rw [finite_place_order_mul_2 w h0 (pow_ne_zero _ hx0), finite_place_order_pow, finite_place_order_pow]
      have h1 := hc i hi
      rw [Nat.cast_sub hi.le] at h1
      have hi' : (i : ℝ) < P.natDegree := by exact_mod_cast hi
      have hpos : (0 : ℝ) < P.natDegree - i := by linarith
      have h2 : ((P.natDegree : ℝ) - i) * (finite_place_order w x : ℝ) < (P.natDegree - i) * B :=
        mul_lt_mul_of_pos_left hlt hpos
      have h3 : (P.natDegree : ℝ) * (finite_place_order w x : ℝ) <
          (finite_place_order w (P.coeff i) : ℝ) + i * (finite_place_order w x : ℝ) := by
        nlinarith
      exact_mod_cast h3
  rw [hxd, Valuation.map_neg] at key
  exact lt_irrefl _ key

end Corollaries_1
