module
public import P.IntegralPolynomialSystemCondition_M61311

@[expose] public section

noncomputable section

namespace Corollaries_1

open Finset

private lemma exists_ne_zero_of_system {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : integral_polynomial_system_condition_1 G) : ∃ j, G j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : IsUnit (0 : MvPolynomial (Fin n) ℚ) := hG 0 fun i => by simp [h i]
  exact not_isUnit_zero h0

private lemma polynomial_condition_zero : polynomial_system_box_sieve_bound 0 := by
  intro s G hG η _
  obtain ⟨j, hj⟩ := exists_ne_zero_of_system hG
  set c : ℤ := (G j).coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply hj
    rw [MvPolynomial.eq_C_of_isEmpty (G j), ← hc, h, map_zero]
  have heval : ∀ x : Fin 0 → ℤ, MvPolynomial.eval x (G j) = c := by
    intro x
    rw [MvPolynomial.eq_C_of_isEmpty (G j), MvPolynomial.eval_C]
  refine ⟨(c.natAbs : ℝ) + 1, fun z hz => ⟨0, fun X _ a b _ => ?_⟩⟩
  have h_loc_8439 : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  by_cases h_loc_18314 : integer_specialization_size G z a b = 0
  · rw [h_loc_18314, Nat.cast_zero]
    positivity
  · classical
    have eva_108 : (filter (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
        ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)) (Icc a b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply h_loc_18314
      unfold integer_specialization_size
      convert congrArg Finset.card h
      simp
    obtain ⟨x, hx⟩ := eva_108
    obtain ⟨_, p, _, h_lt_49, hdvd⟩ := Finset.mem_filter.1 hx
    have hpc : (p : ℤ) ∣ c := heval x ▸ hdvd j
    have h_loc_22142 : p ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 hpc)
    have bounded_integral_weighted_coeff : (z : ℝ) ≤ c.natAbs := by exact_mod_cast (h_lt_49.trans_le h_loc_22142).le
    have h_loc_12721 : 1 ≤ ((c.natAbs : ℝ) + 1) / z := by
      rw [le_div_iff₀ h_loc_8439]
      linarith
    have hle : (integer_specialization_size G z a b : ℝ) ≤ #(Icc a b) := by
      unfold integer_specialization_size
      exact_mod_cast Finset.card_filter_le _ _
    calc (integer_specialization_size G z a b : ℝ) ≤ #(Icc a b) := hle
      _ = 1 * #(Icc a b) := (one_mul _).symm
      _ ≤ ((c.natAbs : ℝ) + 1) / z * #(Icc a b) :=
        mul_le_mul_of_nonneg_right h_loc_12721 hcard0

theorem dedekind_multivariate_estimate : height_upper_bound_of_comparison := by
  intro exists_square_parameter_configuration n
  induction n with
  | zero => exact polynomial_condition_zero
  | succ n ih => exact exists_square_parameter_configuration n ih

end Corollaries_1
