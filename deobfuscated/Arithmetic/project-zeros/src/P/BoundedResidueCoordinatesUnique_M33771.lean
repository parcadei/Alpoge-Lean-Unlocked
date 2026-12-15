module

public import P.PairingIncrementsNonneg_M34854

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.IntegerResidueSets

open ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

theorem bounded_residue_coordinates_unique (S : rational_scale_bound) (x y : ℕ → ℤ)
    (hx0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.weighted_residue_transform ∧ x 0 = S.Ω * v) (hy0 : ∃ v : ℤ, 0 ≤ v ∧ v < S.weighted_residue_transform ∧ y 0 = S.Ω * v)
    (hx : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ x j ∧ x j < S.N j) (hy : ∀ j, 1 ≤ j → j ≤ S.r → 0 ≤ y j ∧ y j < S.N j)
    (hH : ∀ j < S.r, ((x j / S.P + x (j + 1) : ℤ) : ZMod (S.residue_specialization_index j)) = ((y j / S.P + y (j + 1) : ℤ) : ZMod (S.residue_specialization_index j)))
    (hC : x S.r / S.w = y S.r / S.w) :
    ∀ j ≤ S.r, x j = y j := by
  have hP : (0 : ℤ) < S.P := by have := S.two_le_modulus; omega
  have hw : (0 : ℤ) < S.w := by exact_mod_cast S.weight_pos_1
  have hr := S.one_le_rank
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (S.P : ℤ) ^ (S.r - 1) * S.w := ⟨_, rfl⟩
  have first_period_eq : 0 < M := by rw [hM]; positivity
  have h_mem_2487 : (S.Ω : ℤ) = S.P * M := by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [rational_scale_bound.Ω, hM]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have h_loc_24563 : ∀ j, M ∣ (S.residue_specialization_index j : ℤ) := fun j =>
    ⟨(S.P : ℤ) ^ (S.a + (S.r - j) * (S.υ + 1)), by simp only [rational_scale_bound.residue_specialization_index, hM]; push_cast; ring⟩
  have h_loc_12996 : (S.residue_specialization_index 0 : ℤ) = M * S.weighted_residue_transform := by
    simp only [rational_scale_bound.residue_specialization_index, rational_scale_bound.weighted_residue_transform, hM, Nat.sub_zero]
    push_cast
    ring
  have hN : ∀ j, (S.N j : ℤ) = S.P * S.residue_specialization_index j := fun j => by
    have e : S.r = S.r - 1 + 1 := by omega
    simp only [rational_scale_bound.N, rational_scale_bound.residue_specialization_index, rational_scale_bound.Ω]
    push_cast
    rw [e, pow_succ, Nat.add_sub_cancel]
    ring
  have h_le_7456 : ∀ j < S.r, (S.residue_specialization_index j : ℤ) ∣ (y j / S.P + y (j + 1)) - (x j / S.P + x (j + 1)) := fun j hj =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hH j hj)
  obtain ⟨level_coordinate_comparison, h_arg_757, h_loc_21671, hvx⟩ := hx0
  obtain ⟨valuation_bound_of_total_degree, h_ne_zero_377, h_lt_671, hvy⟩ := hy0
  have tan_101 : x 0 / S.P = M * level_coordinate_comparison ∧ y 0 / S.P = M * valuation_bound_of_total_degree :=
    ⟨by rw [hvx, h_mem_2487, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne',
      by rw [hvy, h_mem_2487, mul_assoc]; exact Int.mul_ediv_cancel_left _ hP.ne'⟩
  have h_loc_874 : ∀ a b : ℤ, |a % S.P - b % S.P| < S.P := fun a b => by
    have h1 := Int.emod_nonneg a hP.ne'
    have h2 := Int.emod_lt_of_pos a hP
    have h3 := Int.emod_nonneg b hP.ne'
    have h4 := Int.emod_lt_of_pos b hP
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have height_linear_forms_le : ∀ k, 1 ≤ k → k ≤ S.r → ((S.P : ℤ) ^ (S.r - k) * S.w ∣ x k - y k) ∧
      ∀ i, 1 ≤ i → i < k → x i % S.P = y i % S.P := by
    intro k val_151
    induction k, val_151 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨?_, fun i hi hi' => absurd hi' (by omega)⟩
      have h := (h_loc_24563 0).trans (h_le_7456 0 (by omega))
      rw [tan_101.1, tan_101.2] at h
      have e : x 1 - y 1 = M * (valuation_bound_of_total_degree - level_coordinate_comparison) - ((M * valuation_bound_of_total_degree + y (0 + 1)) - (M * level_coordinate_comparison + x (0 + 1))) := by ring
      rw [← hM, e]
      exact dvd_sub (dvd_mul_right _ _) h
    | succ k hk ih =>
      intro h_le_3296
      obtain ⟨h_arg_1482, ihr⟩ := ih (by omega)
      obtain ⟨t, ht⟩ : ∃ t, S.r = k + 1 + t := ⟨S.r - (k + 1), by omega⟩
      have e1 : S.r - k = t + 1 := by omega
      have e2 : S.r - (k + 1) = t := by omega
      have spe_100 : S.r - 1 = k + t := by omega
      rw [e1] at h_arg_1482
      rw [e2]
      have hh := h_le_7456 k (by omega)
      have ex := Int.emod_def (x k) S.P
      have specialize_coefficients := Int.emod_def (y k) S.P
      have key : (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) =
          (x k - y k) + S.P * ((y k / S.P + y (k + 1)) - (x k / S.P + x (k + 1))) := by
        linear_combination ex - specialize_coefficients
      have hQ : (S.P : ℤ) ^ (t + 1) * S.w ∣ (x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1)) := by
        rw [key]
        refine dvd_add h_arg_1482 ?_
        have h_loc_14038 : (S.P : ℤ) ^ (t + 1) * S.w ∣ S.P * M :=
          ⟨(S.P : ℤ) ^ k, by rw [hM, spe_100]; ring⟩
        exact h_loc_14038.trans (mul_dvd_mul_left _ ((h_loc_24563 k).trans hh))
      have hPQ : (S.P : ℤ) ∣ (S.P : ℤ) ^ (t + 1) * S.w := ⟨(S.P : ℤ) ^ t * S.w, by ring⟩
      have he : x k % S.P - y k % S.P = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd ?_ (h_loc_874 _ _)
        have h := hPQ.trans hQ
        have e : x k % S.P - y k % S.P =
            ((x k % S.P - y k % S.P) - S.P * (x (k + 1) - y (k + 1))) + S.P * (x (k + 1) - y (k + 1)) := by
          ring
        rw [e]
        exact dvd_add h (dvd_mul_right _ _)
      refine ⟨?_, fun i hi hi' => ?_⟩
      · rw [he, zero_sub] at hQ
        have e : (S.P : ℤ) ^ (t + 1) * S.w = S.P * ((S.P : ℤ) ^ t * S.w) := by ring
        rw [e, dvd_neg] at hQ
        exact (mul_dvd_mul_iff_left hP.ne').1 hQ
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact ihr i hi h
        · subst h
          linarith
  obtain ⟨hdr, hres⟩ := height_linear_forms_le S.r hr le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hdr
  have htop : x S.r = y S.r := by
    have ex := Int.emod_def (x S.r) S.w
    have specialize_coefficients := Int.emod_def (y S.r) S.w
    have h1 := Int.emod_nonneg (x S.r) hw.ne'
    have h2 := Int.emod_lt_of_pos (x S.r) hw
    have h3 := Int.emod_nonneg (y S.r) hw.ne'
    have h4 := Int.emod_lt_of_pos (y S.r) hw
    have e : x S.r - y S.r = x S.r % S.w - y S.r % S.w := by
      rw [hC] at ex
      linarith
    have h0 := Int.eq_zero_of_abs_lt_dvd hdr (by rw [e]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith
  have h_loc_3218 : ∀ k ≤ S.r, x (S.r - k) = y (S.r - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using htop
    | succ k ih =>
      intro hk
      obtain ⟨j, hj⟩ : ∃ j, S.r - (k + 1) = j := ⟨_, rfl⟩
      have hj1 : S.r - k = j + 1 := by omega
      rw [hj]
      have hnext := ih (by omega)
      rw [hj1] at hnext
      have hh := h_le_7456 j (by omega)
      rw [hnext, add_sub_add_right_eq_sub] at hh
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [tan_101.1, tan_101.2, h_loc_12996, ← mul_sub] at hh
        have wed_100 := Int.eq_zero_of_abs_lt_dvd ((mul_dvd_mul_iff_left first_period_eq.ne').1 hh)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [hvx, hvy]
        have : level_coordinate_comparison = valuation_bound_of_total_degree := by linarith
        rw [this]
      · obtain ⟨hx1, hx2⟩ := hx j hpos (by omega)
        obtain ⟨hy1, hy2⟩ := hy j hpos (by omega)
        have h_loc_1383 : (0 : ℤ) < S.residue_specialization_index j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (S.residue_specialization_index j))
        have uniform_arithmetic_bounds : x j / S.P < S.residue_specialization_index j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hx2)
        have h_loc_18709 : y j / S.P < S.residue_specialization_index j := Int.ediv_lt_of_lt_mul hP (by rw [mul_comm, ← hN]; exact hy2)
        have h_loc_24153 := Int.ediv_nonneg hx1 hP.le
        have h_loc_7883 := Int.ediv_nonneg hy1 hP.le
        have hq := Int.eq_zero_of_abs_lt_dvd hh (abs_lt.2 ⟨by linarith, by linarith⟩)
        have hr' := hres j hpos (by omega)
        have ex := Int.emod_def (x j) S.P
        have specialize_coefficients := Int.emod_def (y j) S.P
        have hq' : x j / S.P = y j / S.P := by linarith
        rw [hq'] at ex
        linarith
  intro j hj
  have h := h_loc_3218 (S.r - j) (by omega)
  rwa [Nat.sub_sub_self hj] at h

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.IntegerResidueSets
