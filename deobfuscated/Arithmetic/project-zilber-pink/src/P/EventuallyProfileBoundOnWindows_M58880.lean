module

public import P.FinitePlaceLeOneOfMem_M45845

@[expose] public section

namespace com_125

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem shift_density_condition.eventually_profile_bound_on_windows [Nonempty Γ] (h_loc_20222 : measure_profile_condition sh) {𝒬 : Set ℕ} {δ : ℝ}
    (prime_measure_eq_3 : δ ≤ 1) (h : shift_density_condition sh 𝒬 δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → ∀ c : Γ,
        real_sequence_profile (sh c) (1 / Fintype.card Γ) (t + Real.log q) -
          real_sequence_profile (sh c) (1 / Fintype.card Γ) t ≤ C * rexp (-δ * t) := by
  obtain ⟨A, hA1, hCB⟩ := h
  refine ⟨A, hA1, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hCB B
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  choose K hK using fun c => profile_log_prime_series_error (h_loc_20222.1 c) (h_loc_20222.finite_place_le_one_of_mem c) hα hα'
  refine ⟨C + ∑ c, |K c|, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht exc_101 q h_arg_6641
    hlo_100 h_loc_18040 c
  set x := rexp t with hx
  have hx1 : 1 ≤ x := Real.one_le_exp exc_101
  have hx0 : 0 < x := Real.exp_pos t
  have hxA : x ^ A = rexp (A * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have hxB : x ^ B = rexp (B * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have h_lt_401 : x ^ (-δ) = rexp (-δ * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := le_trans (by rw [← hxA]; exact Real.one_le_rpow hx1 (by linarith)) hlo_100
  have tan_101 : (0 : ℝ) < q := by linarith
  have hxx : x ≤ q * x := by nlinarith
  have hbound := ht q h_arg_6641 (by rw [hxA]; exact hlo_100) (by rw [hxB]; exact h_loc_18040) c
  have exists_square_parameter_configuration := hK c x (q * x) hx1 hxx
  have h_loc_12726 : Real.log x = t := Real.log_exp t
  have h_loc_5194 : Real.log (q * x) = t + Real.log q := by
    rw [Real.log_mul tan_101.ne' hx0.ne', h_loc_12726, add_comm]
  have h_le_2791 : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [h_loc_12726, h_loc_5194, h_le_2791] at exists_square_parameter_configuration
  have h_loc_23726 : ∑' p : Nat.Primes, sh c p * Real.log p *
      (prime_scale_1 (x / p) / x - prime_scale_1 (q * x / p) / (q * x)) ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
    have h0 : 0 ≤ 4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
      simpa using hbound ∅ (by simp)
    refine tsum_le_of_sum_le' h0 fun s => ?_
    classical
    have is_unit_of_matrix_base_change := hbound (s.image Subtype.val) (by
      intro p hp
      obtain ⟨p', _, rfl⟩ := Finset.mem_image.1 hp
      exact p'.2)
    refine (le_of_eq ?_).trans is_unit_of_matrix_base_change
    have e := Finset.sum_image (s := s) (g := (Subtype.val : Nat.Primes → ℕ))
      (f := fun p : ℕ => sh c p * Real.log p *
        (prime_scale_1 (x / p) / x - prime_scale_1 (q * x / p) / (q * x)))
      fun a _ b _ hab => Subtype.val_injective hab
    exact e.symm
  have h_le_1590 : K c / x ≤ (∑ c, |K c|) * x ^ (-δ) := by
    have h1 : K c ≤ ∑ c, |K c| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun c _ => abs_nonneg (K c)) (Finset.mem_univ c))
    have h2 : 1 / x ≤ x ^ (-δ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : 0 ≤ ∑ c, |K c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    calc K c / x ≤ (∑ c, |K c|) / x := div_le_div_of_nonneg_right h1 hx0.le
      _ = (∑ c, |K c|) * (1 / x) := by ring
      _ ≤ (∑ c, |K c|) * x ^ (-δ) := mul_le_mul_of_nonneg_left h2 h3
  rw [← h_lt_401]
  have habs := (abs_le.1 exists_square_parameter_configuration).2
  have h4 : 4 * (1 / (Fintype.card Γ : ℝ)) * Real.log q = 4 / Fintype.card Γ * Real.log q := by
    ring
  rw [h4] at habs
  nlinarith [h_loc_23726, h_le_1590, habs]

end com_125
