module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open scoped BigOperators

namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

def period_map_polynomial {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den

def cleared_coordinate_numerator {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

def coordinate_denominator {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den

theorem log_rational_height {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (coordinate_denominator t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm

theorem integer_contribution_le_log (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    derivation_finset_prod a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)

theorem log_prod_denominators_le {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, coordinate_denominator t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (coordinate_denominator t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ coordinate_denominator t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (coordinate_denominator t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (log_rational_height t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp

theorem one_le_prod_denominators {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, coordinate_denominator t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)

theorem cast_cleared_coordinate {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (cleared_coordinate_numerator t l : ℚ) = (period_map_polynomial t : ℤ) * t l := by
  rw [cleared_coordinate_numerator, period_map_polynomial]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring

theorem padic_val_neg_of_dvd_den (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  haveI := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := by
    intro hn
    have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h
    rw [r.reduced] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have h0 : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
  have h3 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, h0]
  omega

theorem integral_model_arithmetic_polynomial_condition : multivariate_polynomial_condition_1 := by
  intro ι _ t B hB _
  classical
  refine ⟨(period_map_polynomial t : ℤ), cleared_coordinate_numerator t, ?_, fun l => cast_cleared_coordinate t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < period_map_polynomial t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (integer_contribution_le_log _ _ (one_le_prod_denominators t) ?_).trans (log_prod_denominators_le t B hB)
    rw [Int.natAbs_natCast, period_map_polynomial]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (integer_contribution_le_log _ _ (one_le_prod_denominators t) ?_).trans (log_prod_denominators_le t B hB)
    rw [cleared_coordinate_numerator, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq wed_100 height_ratio_le
    have h_loc_16767 : q ∣ period_map_polynomial t := by exact_mod_cast height_ratio_le
    rw [period_map_polynomial] at h_loc_16767
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h_loc_16767
    exact absurd (wed_100 l) (not_le.mpr (padic_val_neg_of_dvd_den q hq (t l) hl))

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
