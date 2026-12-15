import P.Core_M74913
import P.TorsionActionOfFixedPoints_M99828
import P.CountableSectionsAffineOpen_M87841

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set finite_place_sum finite_place_sum.ControlledFiberMap Matrix Filter Topology w_arith.AbelianHeights_1 AlgebraicGeometry

theorem number_field_extension_criterion : period_point_number_field_extension_condition := by
  intro M hM h_loc_9582 K _ A σ Ω U t u N s ⟨x, hN, ker⟩ L _ _ _ ι i y hi hy exists_intertwining_endomorphism c
  obtain ⟨e, he⟩ : ∃ e : Alg_100 →+* ℂ, ∀ z, e (ι z) = i z := by
    let _ := i.toAlgebra
    let _ := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    have : IsScalarTower ℚ L Alg_100 := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic L Alg_100 := .tower_top (K := ℚ) L
    exact ⟨_, (IsAlgClosed.lift : Alg_100 →ₐ[L] ℂ).commutes⟩
  obtain rfl : e.comp (algebraMap K Alg_100) = σ :=
    hi ▸ RingHom.ext fun z => (congrArg e (ι.commutes z)).symm.trans (he _)
  let B : Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : AbelianUniformizationCondition (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : Adj_101 Ω := s
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  let j : V (Fin A.dim) →+ BoundedCoefficientFamily B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ eve_101 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (exists_kernel_vector_or_bounded_multiplier l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, period_map_eq_mul_vec Ω (Sum.elim l.1 l.2)⟩)
  have tr : PeriodUniformization B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← period_map_eq_mul_vec, ← hP] at q
    exact mem_lattice_iff_exists_embedding.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_exists_embedding.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := theta_value_ne_zero_2 s (standard_derivation_conditions hM)
  have diff := differentiable_theta_value (M := M) s
  obtain ⟨n, a, O, f, h_loc_21430, h⟩ := abelian_uniformization_base_change x i ((diff c).comp T.symm.differentiable)
    ((diff (standard_derivation_conditions hM)).comp T.symm.differentiable)
    (fun q => ne (funext fun z => by simpa using congrFun q (T z))) fun τ z hτ q => by
      rcases eq_or_ne A.dim 0 with g₀ | g₀
      · obtain rfl : c = standard_derivation_conditions hM := by ext k <;> exact absurd k.2 (by omega)
        rcases eq_or_ne (((the_102 M Ω · (standard_derivation_conditions hM)) ∘ T.symm) z) 0 with o | o
        exacts [by rw [o, div_zero, map_zero], by rw [div_self o, map_one]]
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := by
        rw [show z = ι (algebraMap K L ⟨z, m⟩) from (ι.commutes ⟨z, m⟩).symm, he, hτ]
      have fixed (Q) (o : (4 * M ^ 2) • Q = 0) : exists_alg_equiv_of_fixed_values B hσ Q = Q := by
        obtain ⟨γ, hγ⟩ := exists_compatible_action_of_fixes e hσ
        obtain ⟨Q, rfl⟩ := exists_lift_of_torsion (field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl (by positivity) o
        exact ((ThetaLevelHypotheses.ring_hom_comp_compatible rfl _ _ (embedding_comp_fixed hσ) Q).trans (ThetaLevelHypotheses.ring_hom_comp_compatible (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (show γ • Q = Q from exists_intertwining_endomorphism (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
            (fun z => e.injective ((hγ _).symm.trans (by rw [he, hτ]))) Q
            (point_map_injective B e rfl (((WittCoordinateLift.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨r, hr⟩ := exists_preimage_complex_i g₀ s hM.ne' (.trans (by decide) h_loc_9582) hy
      obtain ⟨phase, k⟩ := torsion_action_of_fixed_points tr principal hM.ne' h_loc_9582 (theta_uniformization_automorphism_condition g₀ tr principal hσ (hr ▸ hτ r) fun Q o =>
        fixed Q (h_loc_9582.elim fun k q => by rw [q, show 4 * (8 * k) ^ 2 = 256 * k ^ 2 by ring, mul_nsmul, o, nsmul_zero])) fixed
      obtain ⟨z, rfl⟩ := T.surjective z
      obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
      rw [hP] at hb
      obtain ⟨d, hd⟩ := k b b (PairedCoreHypotheses.WittCoordinateLift.ext (by rw [hj, hb]; exact q))
      obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := normalized_point_identity (M := M) s ((M : ℝ) • b)
      have v (c) : the_102 M Ω z c = κ * complex_relation_coefficient c * exi_110 M Ω b c := by
        rw [ComplexArithmetic.K.exi_110, ← generic_point_eq_orbit_eval s, ← hκ, scale_estimate_real_smul, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
      have d₀ : d ≠ 0 := fun o => (exists_projective_torus_embedding s (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) hM.ne').2
        (eve_101 Ω b) (funext fun c => by simpa [o] using congrFun hd c)
      simp only [Function.comp, T.symm_apply_apply, v, s.four_tuple_congr, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ infinite_place_bounds_1, mul_left_comm (complex_relation_coefficient _), mul_div_mul_left _ _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), map_div₀, map_mul,
        phase, congrFun hd, mul_div_mul_left _ _ d₀]
  refine ⟨n, a, fun k => (A.toOver.left.germToFunctionField O).hom (f k), fun V₀ o ⟨z₀, m⟩ =>
    ⟨fun k z => ev (WittCoordinateLift.derivation_compatibility_of_realizations (A := B) (u (T z))) O (f k),
      V₀ ∩ {z | the_102 M Ω z (standard_derivation_conditions hM) ≠ 0} ∩
      T ⁻¹' {w | ⊤ ≤ WittCoordinateLift.derivation_compatibility_of_realizations (A := B) (u w) ⁻¹ᵁ O}, fun _ q => q.1.1, ?_, ?_,
      fun k => ⟨O, h_loc_21430, f k, rfl, fun z q => ⟨q.2, rfl⟩⟩,
      fun z q => ?_⟩⟩
  · exact (o.inter (isOpen_ne_fun (diff _).continuous continuous_const)).inter ((x.integral_of_derivation_valuation_bounds O 0).1.preimage T.continuous)
  · obtain ⟨z, q⟩ : ∃ z, z ∈ V₀ ∧ the_102 M Ω z (standard_derivation_conditions hM) ≠ 0 := by
      by_contra! q
      exact ne ((AnalyticAsymptotics.analytic_comp_along_curve isOpen_univ (diff _).differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m) q))
    obtain ⟨w, p, q⟩ := ((frequently_preimage_top x (h_loc_21430.elim fun v => ⟨v.1, v.2⟩) (T z)).and_eventually
      (((o.inter (isOpen_ne_fun (diff (standard_derivation_conditions hM)).continuous
        (continuous_const (y := 0)))).preimage T.symm.continuous).mem_nhds
        (by rw [Set.mem_preimage, T.symm_apply_apply]; exact q))).exists
    exact ⟨T.symm w, q, by rw [Set.mem_preimage, T.apply_symm_apply]; exact p⟩
  · have := h (T z) q.2
    simp only [Function.comp, T.symm_apply_apply] at this
    rw [theta_coordinate_of_period_matrix, this, mul_div_cancel_left₀ _ q.1.2]
    rfl

end NumberFieldEmbeddings_1
