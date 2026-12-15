module

public import P.MatrixBoundsOfEntrywiseApprox_M48802
public import P.ReduceConstantEqResidue_M85709

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open Polynomial
open scoped NNReal

namespace GaussValuation

variable {N : Type*} [Field N] {w : Valuation N ℝ≥0}

theorem nat_cast_le_one_of_nonarchimedean_2 (n : ℕ) : w (n : N) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih w.map_one.le)

theorem valuation_eval_lt_one_1 {R : N[X]} (h : ∀ i, w (R.coeff i) < 1) {y : N} (hy : w y ≤ 1) :
    w (R.eval y) < 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  calc w (R.coeff i) * w y ^ i ≤ w (R.coeff i) * 1 := by
        gcongr
        exact pow_le_one₀ zero_le hy
    _ < 1 := by rw [mul_one]; exact h i

theorem valuation_derivative_coeff_lt_one {R : N[X]} (h : ∀ i, w (R.coeff i) < 1) (i : ℕ) :
    w (R.derivative.coeff i) < 1 := by
  rw [coeff_derivative, map_mul]
  calc w (R.coeff (i + 1)) * w ((i : N) + 1) ≤ w (R.coeff (i + 1)) * 1 := by
        gcongr
        rw [← Nat.cast_succ]
        exact nat_cast_le_one_of_nonarchimedean_2 _
    _ < 1 := by rw [mul_one]; exact h _

end GaussValuation

open GaussValuation in
public theorem dedekind_condition_of_absolute_comparison : absolute_value_comparison_1 → valuation_subfield_of_inertia_fixed := by
  intro hD
  unfold valuation_subfield_of_inertia_fixed extension_valuation_test
  intro E N _ _ _ _ _ w y hy
  have hyI : ∀ ι ∈ valuation_congruence_of_fixed_coordinates E w, ι y = y := fun ι hι => hy ι hι.2
  have dense : ∀ z, (∀ ρ ∈ exists_sum_variables_mul E w, ρ z = z) → ∀ ε > 0, ∃ c, w (z - algebraMap E N c) < ε :=
    fun z hz => hD E N w z fun τ hτ => hz τ hτ
  refine ⟨?_, fun hy1 => ?_⟩
  · by_cases h0 : y = 0
    · exact ⟨0, zero_mem _, by rw [h0]⟩
    obtain ⟨z, h_loc_5154, hzw⟩ := exists_fixed_element_same_valuation hyI
    have hpos : 0 < w z := by
      rw [hzw]
      exact pos_iff_ne_zero.2 ((w.ne_zero_iff).2 h0)
    obtain ⟨c, hc⟩ := dense z h_loc_5154 (w z) hpos
    refine ⟨algebraMap E N c, RingHom.mem_fieldRange_self _ _, ?_⟩
    rw [← hzw]
    rw [w.map_sub_swap] at hc
    exact (w.map_eq_of_sub_lt hc).symm
  · obtain ⟨P, hP, h_loc_15097, h_ne_zero_824⟩ := exists_approximate_root hy1 hyI
    have lift : ∀ i, ∃ e : E, w (algebraMap E N e - P.coeff i) < 1 := by
      intro i
      obtain ⟨z, h_loc_5154, hz⟩ := exists_weighted_orbit_point (hP i).2.1 (hP i).2.2
      obtain ⟨e, he⟩ := dense z h_loc_5154 1 one_pos
      refine ⟨e, ?_⟩
      have : algebraMap E N e - P.coeff i = (z - P.coeff i) - (z - algebraMap E N e) := by ring
      rw [this]
      exact w.map_sub_lt hz he
    choose e he using lift
    let h_loc_19501 : E[X] := ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (e i)
    let q : N[X] := h_loc_19501.map (algebraMap E N)
    have close : ∀ i, w ((q - P).coeff i) < 1 := by
      intro i
      rw [coeff_sub, coeff_map, finsetSum_coeff]
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with hi
      · exact he i
      · rw [Finset.mem_range] at hi
        rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, map_zero]
        exact one_pos
    refine ⟨q, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coeff_map]
      exact RingHom.mem_fieldRange_self _ _
    · have : q.coeff i = (q - P).coeff i + P.coeff i := by rw [coeff_sub]; ring
      rw [this]
      exact (w.map_add _ _).trans (max_le (close i).le (hP i).1)
    · have : q.eval y = (q - P).eval y + P.eval y := by rw [eval_sub]; ring
      rw [this]
      exact w.map_add_lt (valuation_eval_lt_one_1 close hy1) h_loc_15097
    · have : q.derivative.eval y = (q - P).derivative.eval y + P.derivative.eval y := by
        rw [derivative_sub, eval_sub]; ring
      rw [this, w.map_add_eq_of_lt_right, h_ne_zero_824]
      rw [h_ne_zero_824]
      exact valuation_eval_lt_one_1 (valuation_derivative_coeff_lt_one close) hy1

end w_arith.AbelianHeights_1.RelativeForm_1
