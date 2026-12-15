import P.ExistsBoundedCounterexampleCondition_M67839

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield
open Matrix finite_scale_index.L finite_scale_index.fib_100

theorem exists_uniform_lattice_bound_1 : even_theta_compatibility_of_general_position := fun ap cl S transfer_invariant_valuation_predicate la D ℓ _ y m s c => by
  classical
  obtain ⟨g1, g2, -⟩ := transfer_invariant_valuation_predicate D ℓ y m
  obtain ⟨s', f⟩ := g2 _ (derivation_finset_prod (ℓ := ℓ) c)
  obtain ⟨𝒟, d1, d2⟩ := cl D.n (scaled_mul_mem_filtration D.L ℤ).det
  choose! N n0 n1 using la D y m (s ∪ s')
  obtain ⟨B, hB⟩ := (d1.image fun p => ‖((N p.1 p.2 : ℚ_[ℓ]))⁻¹‖).bddAbove
  refine ⟨B, fun g a t x w => ?_⟩
  obtain ⟨L', J, j, e, A, A', α, i, k, a1, a2, a3, le_one_sub_inv_mul⟩ := ap ℓ D g a
  obtain ⟨q, bracket_quadratic_form_le, j', κ, i'⟩ := d2 L' J j k
  have u := (isUnit_iff_isUnit_det _).1 a.1
  have valuation_int_eq_one_of_not_dvd_1 := abs_val_eq_one_of_valuation_eq_one i.1
  obtain ⟨b, r⟩ := n1 _ _ j' (ℓ ^ e) (κ.1 * A) (A' * κ⁻¹.1) (inv_height_bound_iff_mul_mem κ * α) (derivation_finset_prod e) ⟨(rank_mul_eq_left_of_isUnit_det _ _ valuation_int_eq_one_of_not_dvd_1).trans i'.1, rfl,
    fun z => by rw [mul_assoc, i.2.2.1, ← mul_assoc, i'.2.2.1, mulVec_mulVec, mul_assoc], fun z o => (congrArg (· ∈ _)
      ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ z) (matrix_transform_mul_1 _ _).symm))).mp (i'.2.2.2 _ (i.2.2.2 z o))⟩
    ((coordinate_map_mul_vec _ _).trans ((congrArg _ a1).trans (by rw [mul_smul_comm, Nat.cast_pow]; rfl)))
    ((coordinate_map_mul_vec _ _).trans ((congrArg (· * _) a2).trans (by
      rw [smul_mul_assoc, Nat.cast_pow, Matrix.mul_inv_rev, inv_eq_right_inv (A := inv_height_bound_iff_mul_mem κ) (lift_mul_inv_and_inv_mul κ).1]))) (fun σ o => by
    obtain ⟨v, v1, v2⟩ := f σ fun z w => o z (Finset.mem_union_right _ w)
    obtain ⟨h, h1, -⟩ := (g1 σ v v1).1
    refine ⟨v, v1, ?_⟩
    rw [← pow_mul, mul_assoc κ.1, mul_assoc κ.1, ← mul_assoc _ A', ← mul_zero κ.1, ← zero_mul κ⁻¹.1]
    refine conjugate_period_lattice_mul conjugate_period_lattice_refl (conjugate_period_lattice_mul (integer_matrix_entry_relative_derivation.2 ?_) conjugate_period_lattice_refl)
    have := ((((a3.smul e).mul (t h ⟨σ, v, fun z w => o z (Finset.mem_union_left _ w), v1, h1⟩ (relative_derivation_of_sub_one h1 v2))).mul (le_one_sub_inv_mul.smul e)).mono
      (b := (e * 2 : ℕ)) (by omega)).add ((((frobenius_lift_relative_derivation A).mul (frobenius_difference_derivation h1 (e * 2))).mul (frobenius_lift_relative_derivation A')).mono (by omega)).exi_106
    refine (congrArg (Isr_100 ℓ _) ?_).mp this
    rw [← smul_mul_assoc, ← mul_smul_comm]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    rw [show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map Rat.cast = homogeneous_frobenius_lift ℓ A from (frobenius_lift_eq_scaled_map a1).symm,
      show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α⁻¹.map Rat.cast = homogeneous_frobenius_lift ℓ A' from (frobenius_lift_eq_scaled_map a2).symm]
    noncomm_ring) x w
  have is_compatible_lie_extension : (N q.1 q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n0 _ _ j').ne'
  have z : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x = (N q.1 q.2 : ℚ)⁻¹ • α⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (κ⁻¹.1 *ᵥ b) := by
    rw [int_mul_vec_cast_rat, ← r, mulVec_smul, mulVec_smul, inv_smul_smul₀ is_compatible_lie_extension, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← mul_assoc (pairing_condition_of_abs_det_le _),
      show pairing_condition_of_abs_det_le κ⁻¹.1 * inv_height_bound_iff_mul_mem κ = 1 from (lift_mul_inv_and_inv_mul κ).2, one_mul, nonsing_inv_mul _ valuation_int_eq_one_of_not_dvd_1, one_mulVec]
  rw [show (fun i => (x i : ℚ_[ℓ])) = (N q.1 q.2 : ℚ_[ℓ])⁻¹ • α⁻¹.map Rat.cast *ᵥ fun i => (((κ⁻¹.1 *ᵥ b) i : ℤ) : ℚ_[ℓ]) from
    funext fun i => by
      generalize κ⁻¹.1 *ᵥ b = b' at z
      simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun z i), mulVec_smul, mulVec_mulVec, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((le_one_sub_inv_mul.exi_110 _).trans (by
    simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _))).trans (hB ⟨q, bracket_quadratic_form_le, rfl⟩)

end finite_scale_index.cross_ratios_in_subfield
