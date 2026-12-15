import P.AutomorphicNormComparison_M64402

namespace w_arith.AbelianHeights_1.Dual

theorem continuous_polynomial_criterion_2 : core_condition_tau := by
  intro _ g M hM τ hE hτ g' M' τ' J _ T hM' hle_121 hτ' hT σ z w hzw
  have t := number_field_fractional_ideal_condition.tor hM hE hτ
  have t' := number_field_fractional_ideal_condition.tor hM' hle_121 hτ'
  have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap base_field ℂ) = algebraMap base_field ℂ := RingHom.ext fun a => σ.commutes a
  obtain ⟨p, d, hhom, eva_108, hp⟩ := t.exists_bihomogeneous_coordinates t' (LinearMap.toContinuousLinearMap T)
    (fun z hz => (number_field_fractional_ideal_condition.mem_period_subgroup_iff_2 _).2 (hT z fun j => (number_field_fractional_ideal_condition.mem_period_subgroup_iff_2 _).1 (hz j))) w
  choose κ hκ using hzw
  have infinite_place_bounds_1 : ∀ j, κ j ≠ 0 := fun j h0 => t.ne (z j) (funext fun i => by
    have e := congrFun (hκ j) i
    rw [h0, zero_smul] at e
    exact (map_eq_zero_iff σ σ.injective).1 e)
  obtain ⟨s, s₀, hs⟩ := is_dependent_over_set.WeightedHomogeneity.exists_weighted_scaling_factor (ι := fun _ : J => Der_100 g M) (algebraMap base_field ℂ) infinite_place_bounds_1 d
  beta_reduce at eva_108 hp
  obtain ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, hcz⟩ := hp z
  obtain ⟨bounded_weighted_family_estimate, h_loc_8932⟩ := hp w
  have key : ∀ k, σ (MvPolynomial.eval₂ (algebraMap base_field ℂ) (fun s => the_102 M τ (z s.1) s.2) (p k)) =
      s * MvPolynomial.eval₂ (algebraMap base_field ℂ) (fun s => the_102 M τ (w s.1) s.2) (p k) := fun k => by
    have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap base_field ℂ)
      (fun s : (Σ _ : J, Der_100 g M) => the_102 M τ (z s.1) s.2) (p k)
    rw [hcomp] at e
    refine e.trans ((congrArg (fun x => MvPolynomial.eval₂ (algebraMap base_field ℂ) x (p k)) (funext fun s => ?_)).trans
      (hs _ _ (hhom k)))
    exact congrFun (hκ s.1) s.2
  have h_ne_zero_931 : σ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff σ σ.injective] at h0
    apply eva_108
    funext k
    have e := key k
    rw [congrFun hcz k, h0, zero_smul, Pi.zero_apply, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left s₀
  refine ⟨(σ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero)⁻¹ * (s * bounded_weighted_family_estimate), funext fun k => ?_⟩
  have e := key k
  rw [congrFun hcz k, congrFun h_loc_8932 k] at e
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, LinearMap.coe_toContinuousLinearMap'] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

end w_arith.AbelianHeights_1.Dual
