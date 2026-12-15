import Mathlib.NumberTheory.Height.Basic
import P.AffineRelationSystem_M56484

section

namespace ExplicitBounds_1


def period_map_polynomial {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ :=
  ∏ l, (t l).den

private def cleared_coordinate_numerator {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

private def coordinate_denominator {ι : Type} (t : ι → ℚ) (l : ι) : ℕ :=
  max (t l).num.natAbs (t l).den

private theorem den_le_coordinate_bound {ι : Type} (t : ι → ℚ) (l : ι) : (t l).den ≤ coordinate_denominator t l :=
  le_max_right _ _

private theorem integer_contribution_le_log {a : ℤ} {P : ℕ} (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    w_arith.derivation_finset_prod a ≤ Real.log P := by
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h
  exact Real.log_le_log (by positivity) (max_le (by exact_mod_cast hP) ha)

private theorem log_prod_denominators_le {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log (∏ l, coordinate_denominator t l : ℕ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (coordinate_denominator t l : ℝ) ≠ 0 := fun l ↦ by
    have := (t l).den_pos.trans_le (den_le_coordinate_bound t l)
    positivity
  push_cast
  rw [Real.log_prod fun l _ ↦ hpos l]
  calc ∑ l, Real.log (coordinate_denominator t l) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ ↦ (Rat.logHeight₁_eq_log_max (t l)).ge.trans (hB l)
    _ = Fintype.card ι * B := by simp

private theorem one_le_prod_denominators {ι : Type} [Fintype ι] (t : ι → ℚ) :
    1 ≤ ∏ l, coordinate_denominator t l :=
  Finset.one_le_prod fun l _ ↦ (t l).den_pos.trans_le (den_le_coordinate_bound t l)

private theorem cast_cleared_coordinate {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (cleared_coordinate_numerator t l : ℚ) = (period_map_polynomial t : ℤ) * t l := by
  rw [cleared_coordinate_numerator, period_map_polynomial]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Rat.mul_den_eq_num (t l)]
  ring

private theorem padic_val_neg_of_dvd_den {q : ℕ} (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  have := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := fun hn ↦ hq.one_lt.ne' <| Nat.dvd_one.mp <|
    r.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hn) h
  have h1 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd hnum]
  omega

theorem exists_common_denominator_of_log_height {ι : Type} [Fintype ι] (t : ι → ℚ) {B : ℝ}
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) (hB₀ : 0 ≤ B) :
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ w_arith.derivation_finset_prod N ≤ Fintype.card ι * B ∧
      (∀ l, w_arith.derivation_finset_prod (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N := by
  classical
  have hsize {a : ℤ} (h : a.natAbs ≤ ∏ l, coordinate_denominator t l) : w_arith.derivation_finset_prod a ≤ Fintype.card ι * B :=
    (integer_contribution_le_log (one_le_prod_denominators t) h).trans (log_prod_denominators_le t hB)
  refine ⟨period_map_polynomial t, cleared_coordinate_numerator t, ?_, cast_cleared_coordinate t, hsize ?_, fun l ↦ hsize ?_, ?_⟩
  · exact_mod_cast Finset.prod_pos fun l _ ↦ (t l).den_pos
  · rw [Int.natAbs_natCast, period_map_polynomial]
    exact Finset.prod_le_prod fun l _ ↦ den_le_coordinate_bound t l
  · rw [cleared_coordinate_numerator, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod fun l' _ ↦ den_le_coordinate_bound t l')
  · intro q hq wed_100 hdvd
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp (Int.natCast_dvd_natCast.mp hdvd)
    exact (padic_val_neg_of_dvd_den hq (t l) hl).not_ge (wed_100 l)

end ExplicitBounds_1
