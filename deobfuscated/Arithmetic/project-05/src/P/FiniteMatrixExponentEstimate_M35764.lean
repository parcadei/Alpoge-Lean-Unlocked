module
public import P.PrimeCutoff_M60889

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace exists_squarefree_gap_density_1

def prime_parameter_condition_1 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def prime_real_bound_condition (z g m : ℕ) : Prop :=
  prime_parameter_condition_1 z m ∧ prime_parameter_condition_1 z (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ prime_parameter_condition_1 z (m + i)

theorem small_prime_sieve_periodic (z n : ℕ) :
    prime_parameter_condition_1 z (n + z.factorial ^ 2) ↔ prime_parameter_condition_1 z n := by
  unfold prime_parameter_condition_1
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem sieved_interval_periodic (z g m : ℕ) :
    prime_real_bound_condition z g (m + z.factorial ^ 2) ↔ prime_real_bound_condition z g m := by
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [prime_real_bound_condition, e, small_prime_sieve_periodic]

theorem squarefree_iff_no_prime_square (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem squarefree_iff_small_prime_sieve {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ prime_parameter_condition_1 z (m + i) := by
  rw [squarefree_iff_no_prime_square]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem squarefree_cutoff_iff (weight_difference_bound : finite_prime_set_condition_1) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ prime_cutoff_1 m = g) ↔ prime_real_bound_condition z g m := by
  have e := squarefree_iff_small_prime_sieve H
  have e0 : Squarefree m ↔ prime_parameter_condition_1 z m := by simpa using e 0 (Nat.zero_le g)
  rw [weight_difference_bound m g hg, prime_real_bound_condition, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem finite_matrix_exponent_estimate {g z M N : ℕ} {η : ℝ} (hη : 0 < η) (hz : 2 * ((g : ℝ) + 1) / η < z)
    (hM : 8 * ((g : ℝ) + 1) ^ 2 / η ^ 2 < M) (hN : M + g ≤ N) :
    ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) ≤ η * N := by
  set c : ℝ := (g : ℝ) + 1 with h_arg_3144
  have hc : 0 < c := by positivity
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hzpos : (0 : ℝ) < z := lt_trans (by positivity) hz
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have h_loc_11898 : (g : ℝ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
  rw [div_lt_iff₀ hη] at hz
  rw [div_lt_iff₀ (by positivity)] at hM
  have h1 : c * ((N : ℝ) / z) ≤ η * N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hzpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hz.le) lie_103]
  have h3 : 8 * c ^ 2 ≤ η ^ 2 * N := by nlinarith [mul_le_mul_of_nonneg_left hMN (sq_nonneg η)]
  have h4 : c ^ 2 * (N + g) ≤ (η * N / 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 lie_103, mul_le_mul_of_nonneg_left h_loc_11898 (sq_nonneg c)]
  have h2 : c * Real.sqrt (N + g) ≤ η * N / 2 := by
    calc c * Real.sqrt (N + g) = Real.sqrt (c ^ 2 * (N + g)) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      _ ≤ Real.sqrt ((η * N / 2) ^ 2) := Real.sqrt_le_sqrt h4
      _ = η * N / 2 := Real.sqrt_sq (by positivity)
  rw [mul_add]
  linarith

end exists_squarefree_gap_density_1

open exists_squarefree_gap_density_1 in
theorem exists_squarefree_gap_density : exists_squarefree_gap_density_1 := by
  intro weight_difference_bound hper h_loc_466 h_loc_16619 g hg
  refine h_loc_466 (fun m => Squarefree m ∧ prime_cutoff_1 m = g) fun η hη => ?_
  obtain ⟨z, hz⟩ := exists_nat_gt (2 * ((g : ℝ) + 1) / η)
  have coordinate_height_bound_one : 1 ≤ z := by
    have h0 : (0 : ℝ) < z := lt_trans (by positivity) hz
    have : 0 < z := by exact_mod_cast h0
    omega
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * ((g : ℝ) + 1) ^ 2 / η ^ 2)
  refine ⟨prime_real_bound_condition z g, _, hper _ _ (by positivity) (sieved_interval_periodic z g), M + g,
    fun N hN => ?_⟩
  calc ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ ((Squarefree m ∧ prime_cutoff_1 m = g) ↔ prime_real_bound_condition z g m)}.ncard : ℝ)
      ≤ ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((Set.finite_Iic N).subset fun m hm => hm.2.1))
        rintro m ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        by_contra H
        exact h3 (squarefree_cutoff_iff weight_difference_bound hg H)
    _ ≤ (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) := h_loc_16619 z g N coordinate_height_bound_one
    _ ≤ η * N := finite_matrix_exponent_estimate hη hz hM hN

end w_arith.FiniteIndexFilters
