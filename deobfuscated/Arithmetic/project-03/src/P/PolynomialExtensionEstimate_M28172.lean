module
public import P.SkolemZerosPeriodic_M75280
public import P.CyclotomicFieldProperty_M67970

@[expose] public section

namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

private theorem torsion_bound_mono_1 {a b : ℕ} (h : a ≤ b) : torsionBound_1 a ≤ torsionBound_1 b := by
  unfold torsionBound_1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem term_le_double_sum_range (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

theorem polynomial_extension_estimate : skolem_recurrence_condition_2 := by
  intro A C hInt hH h_loc_667 hA hC K _ _ N M n α P hd hn hinj eva_108 hα hgen exists_weighted_homogeneous_monic_relation co_mul_vec_eq_map_of_real_mul_vec r m hr hm hz m'
  have hL : 0 < skolemPeriod_1 N := Nat.factorial_pos _
  obtain ⟨Lt, h_arg_12396, h_le_7039, h_loc_5765⟩ := cyclotomic_field_property K
  have height_ratio_le : Lt ∣ skolemPeriod_1 N := Nat.dvd_factorial h_arg_12396 (h_le_7039.trans (torsion_bound_mono_1 hd))
  have h_loc_11976 : ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ skolemPeriod_1 N = 1 := by
    intro ζ h
    obtain ⟨q, hq⟩ := height_ratio_le
    rw [hq, pow_mul, h_loc_5765 ζ h, one_pow]
  obtain ⟨n', β, Q, hn', hβ, h_ne_zero_368, h_loc_7783, h_loc_12144, hQb, heq⟩ :=
    h_loc_667 K N M (skolemPeriod_1 N) (recurrence_length_bound N M) n α P hn hinj eva_108 hα exists_weighted_homogeneous_monic_relation co_mul_vec_eq_map_of_real_mul_vec hL h_loc_11976 r hr
  rw [heq] at hz ⊢
  rcases Nat.eq_zero_or_pos n' with rfl | hpos
  · simp [expPolySum_1]
  exfalso
  have hN : 0 < N := by omega
  have hR1 : 1 ≤ recurrence_height_bound N M := by
    unfold recurrence_height_bound auxiliary_dimension recurrence_length_bound
    have := Nat.factorial_pos N
    exact Nat.succ_le_of_lt (by positivity)
  have h_loc_20691 : (1 : ℝ) ≤ recurrence_height_bound N M := by exact_mod_cast hR1
  have h_loc_23855 : (skolem_bound_2 A C N M : ℝ) < m := by exact_mod_cast hm
  unfold skolem_bound_2 at h_loc_23855
  push_cast at h_loc_23855
  by_cases szp_100 : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (recurrence_height_bound N M) (Q ⟨0, hpos⟩) (h_ne_zero_368 _) h_loc_20691 (hQb _) m (szp_100 _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (skolem_factorial_range_sum A N : ℝ) * (1 + skolemPeriod_1 N * (M + 1) + N * recurrence_height_bound N M +
      auxiliary_size_bound_3 C N * (M + 2)) := by positivity
    linarith
  · push Not at szp_100
    have hb := hA n' N _ K rfl β Q hβ (fun i => (h_loc_7783 i).le) m
      (by simpa [expPolySum_1] using hz) szp_100
    have exh_100 : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : formHeight_1 β ≤ skolemPeriod_1 N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) h_loc_12144).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (exh_100 _ (by positivity)) (by positivity)
    have h2 : ∑ i, formHeight_1 (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (recurrence_height_bound N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (recurrence_height_bound N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ h_loc_20691 fun j => hQb i j).trans (exh_100 _ (by linarith))
        _ = n' * (recurrence_height_bound N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ auxiliary_size_bound_3 C N * (M + 2 : ℝ) := by
      have hα' : formHeight_1 α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (exh_100 _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ auxiliary_size_bound_3 C N := by
        exact_mod_cast term_le_double_sum_range C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ skolem_factorial_range_sum A N := by
      exact_mod_cast term_le_double_sum_range (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + abc_polynomial_bound N β Q + Real.log |(discr K : ℝ)|) ≤
        (skolem_factorial_range_sum A N : ℝ) * (1 + skolemPeriod_1 N * (M + 1) + N * recurrence_height_bound N M +
      auxiliary_size_bound_3 C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold abc_polynomial_bound; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith

end w_arith.Roth_1.Subspace_1
