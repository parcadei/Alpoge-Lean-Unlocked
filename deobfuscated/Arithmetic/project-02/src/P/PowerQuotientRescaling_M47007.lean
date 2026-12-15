import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



theorem power_quotient_rescaling {K : Type} [Field K] (s r u exists_residue_unit_generator prime_dvd_of_deriv_eq_zero_of_residue_eq_zero η : K) (m k : ℕ)
    (hu : u ≠ 0) (hr : r ≠ 0) (h_mem_2362 : exists_residue_unit_generator ≠ 0) (hcz : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ≠ 0) (hη : η ≠ 0) :
    s ^ m / (r ^ m * η ^ k) =
      (u * s) ^ m * ((u * exists_residue_unit_generator ^ k * r) ^ m)⁻¹ * ((exists_residue_unit_generator / prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) ^ m * (η / prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ^ m)⁻¹) ^ k := by
  rw [inv_div, div_pow, div_mul_div_comm, mul_comm (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ^ m) η,
    mul_div_mul_right _ _ (pow_ne_zero m hcz), div_pow, ← pow_mul]
  field_simp
  ring

theorem integer_field_criterion : compatibility_hypothesis := by
  intro _ hU X _ n n' c s r k hc hP y
  obtain ⟨u, ⟨hs, -⟩, ⟨-, j, hj⟩⟩ := hP y
  obtain ⟨t, ht, hto, field_condition_of_dehomogenization_1⟩ := eventually_nhds_iff.mp (hc y)
  set v := u * c y ^ k * r j with wed_100
  let O : X.Opens := ⟨t ∩ {z | is_unit_at z v} ∩ ⋂ i, {z | u * s i ∈ localRing_1 z},
    (hto.inter ((hU X).1 v).2.1).inter (isOpen_iInter_of_finite fun i => ((hU X).1 _).1)⟩
  have height_cons_one_le_sum : v ≠ 0 := hj.1
  have hu0 : u ≠ 0 := by rintro rfl; simp [wed_100] at height_cons_one_le_sum
  have hr0 : r j ≠ 0 := by rintro h; simp [wed_100, h] at height_cons_one_le_sum
  have h_mem_2362 : c y ≠ 0 := by
    intro h; have := (ht y field_condition_of_dehomogenization_1).1; simp [h] at this
  refine ⟨O, j, ⟨⟨field_condition_of_dehomogenization_1, ?_⟩, ?_⟩, hr0, ?_⟩
  · simpa [wed_100, mul_assoc, mul_comm, mul_left_comm] using hj
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hs
  · rintro z ⟨⟨hzt, bounded_specialize_integer_variables⟩, hzs⟩ m η i hη
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hzs
    have hcz : c z ≠ 0 := by
      intro h; have := (ht z hzt).1; simp [h] at this
    have hlt_103 : η ≠ 0 := by rintro rfl; simp at hη; exact hη.1 rfl
    rw [power_quotient_rescaling (s i) (r j) u (c y) (c z) η m k hu0 hr0 h_mem_2362 hcz hlt_103]
    refine mul_mem (mul_mem (pow_mem (hzs i) _) ?_)
      (pow_mem (mul_mem (pow_mem (ht z hzt).2.1 _) hη.2.2) _)
    rw [← inv_pow]
    exact pow_mem bounded_specialize_integer_variables.2.2 _

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
