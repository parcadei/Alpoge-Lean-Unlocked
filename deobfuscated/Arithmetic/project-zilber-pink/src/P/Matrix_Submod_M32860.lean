import P.NotCountableImageBall_M88619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.MatrixAction
open Matrix L
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le)
open W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
theorem set : signed_level_valuation_size := fun D D₁ F ε q b _ Γ M n R X hn lv hR deformed_anticommutator coordinate_field_condition_var mem_span_variables_of_constant_coeff_zero representation_comp_vars => by
  obtain ⟨s, q0, ⟨⟨d, d0, d1, d2⟩, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩, -, ce⟩ := b.eval_eq_zero_of_aeval_eq_zero_of_indep
  refine ⟨s, hn, lv, deformed_anticommutator, mem_span_variables_of_constant_coeff_zero, ?_, _, q, ⟨⟨d, d0, d1.trans q0, d2⟩, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩, coordinate_field_condition_var, fun α h => ?_⟩
  · obtain e | e := (b.trdeg_of_independent_coordinate_polynomials R).card.eq_zero_or_pos
    · rw [e, Nat.cast_zero, Real.log_zero]; exact zero_le_two.trans deformed_anticommutator
    · exact (Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 Finset.card_image_le)).trans representation_comp_vars
  obtain ⟨a, h', rfl⟩ := Finset.mem_image.1 h
  obtain ⟨a1, m, -, A, B, p, p'⟩ := hR a h'
  obtain ⟨u, v⟩ := mem_weight_space_iff.1 (inv_mem a1).1
  have exi_145 : ∀ i j, ((a⁻¹.1 * finite_type_countable_fibre_relations ℚ b.ι) i j).den ∣ M := fun i j => by
    have : (a⁻¹.1 * finite_type_countable_fibre_relations ℚ b.ι) i j = Rat.divInt ((B * b.ι) i j) M := by
      have := congrFun₂ ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans ((congrArg (· * finite_type_countable_fibre_relations ℚ b.ι) p').trans (Matrix.smul_mul _ _ _))) i j
      rw [Rat.divInt_eq_div, eq_div_iff (by positivity), coe_units_inv, mul_comm]
      exact this.symm
    exact_mod_cast this ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨M, m, le_rfl, exi_145⟩, (rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a⁻¹.isUnit)).trans blm_100, fun x => ?_,
    fun y c => rational_action_mul _ _ y ▸ action_mem_domain_1 (inv_mem a1) (par_102 y c), auxiliary_height_bound, fun x _ => ?_⟩, exi_145, fun ω c => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, def_100, ← Matrix.mul_assoc, u, Matrix.mul_assoc, mulVec_mulVec]
  · rw [← one_mulVec x, ← a.inv_mul, ← mulVec_mulVec]
    refine Submodule.mem_comap (f := a⁻¹.1.mulVecLin).1 (Submodule.span_le.2 ?_ (polynomial_matrix_data_1 trivial))
    rintro _ ⟨ω, y, c, rfl⟩
    exact Submodule.subset_span ⟨ω, y, c, by
      rw [mulVecLin_apply, mulVec_mulVec _ _ ω, ← v ω c, ← mulVec_mulVec, mulVec_mulVec _ a⁻¹.1]⟩
  · obtain ⟨ω', c', e⟩ := ce ω c
    exact ⟨ω', c', by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← v ω' c', Matrix.mul_assoc], e⟩
  · have z : ∀ {k k'} (A : Matrix (Fin k) (Fin k') ℤ) x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ x) = finite_type_countable_fibre_relations ℚ A *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x := map_matrix_mul_vec (Int.castRingHom ℚ)
    have : (M : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x = a⁻¹.1 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((∑ i, b.O i * b.ι * b.X i) *ᵥ A *ᵥ x) := by
      rw [b.one.1, one_mulVec, z, show finite_type_countable_fibre_relations ℚ A = _ from p, smul_mulVec, mulVec_smul, mulVec_mulVec, a.inv_mul, one_mulVec]
    rw [this, sum_mulVec, show ∀ f : Fin b.m → complex_coordinate_condition D₁.n ℤ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (∑ i, f i) = ∑ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (f i) from
      fun f => funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], mulVec_sum]
    refine sum_mem fun i _ => Submodule.subset_span ⟨b.O i, b.X i *ᵥ A *ᵥ x, b.one.2 i, ?_⟩
    have c : finite_type_countable_fibre_relations ℚ (b.O i) ∈ exists_common_valuation_denominator D₁.L ℚ := period_growth_of_dual_coordinates (Int.castRingHom ℚ) fun x => exists_endomorphism_of_transcendence_basis fun u y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (b.one.2 i x trivial).2 y trivial]
    rw [← mulVec_mulVec _ _ (b.X i), ← mulVec_mulVec _ (b.O i), z, z, mulVec_mulVec _ a⁻¹.1, ← v _ c, ← mulVec_mulVec _ _ a⁻¹.1,
      mulVec_mulVec _ a⁻¹.1]
    rfl
end finite_scale_index.finitary_prime_condition.MatrixAction
