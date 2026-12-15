import P.IntegralThetaFamily_M09421
import P.EvalWeightedHomogeneousScale_M32016
import P.IntegralPeriodPairing_M95260
import P.EquivariantPeriodAction_M79231
import P.ExistsIntegralProjectiveFamily_M94629
import P.ProjectiveMatrixDescent_M33288

namespace NumberFieldEmbeddings_1

open Eff_100 ComplexArithmetic.K CategoryTheory AlgebraicGeometry Matrix

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g k : ℕ} {ι : Type} {F : Com_100 A e g}
  {X : SeparatingFormFamily g k (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (Eff_100.bou_100 (e '' K))}

private theorem Com_100.Isc_100.torsion_action_fixed (cover : F.Isc_100 X) {σ : Eff_100.bou_100 (e '' K)} {s : compatible_group_actions K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : TranslatedThresholdFamily A, n • P = 0 → s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, WittCoordinateLift.map A e rfl P = y :=
    PairedCoreHypotheses.exists_lift_of_torsion (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (PairedCoreHypotheses.field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl n₀ hy
  refine WittCoordinateLift.ext ?_
  conv_rhs => rw [← h P (PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e rfl
    ((map_nsmul (WittCoordinateLift.map A e rfl) n P).trans (hy.trans (map_zero (WittCoordinateLift.map A e rfl)).symm)))]
  rw [cover.2]
  change specMap_1 (σ.1 : ℂ →+* ℂ) ≫ specMap_1 e ≫ P.derivation_compatibility_of_realizations = specMap_1 e ≫ specMap_1 (s.1 : Alg_100 →+* Alg_100) ≫ P.derivation_compatibility_of_realizations
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMap_1 · ≫ P.derivation_compatibility_of_realizations) (RingHom.ext hs)

private theorem Com_100.Isc_100.exists_surjective_chart_isomorphism [Fintype ι] (cover : F.Isc_100 X) {ψ : ι → V (Fin g) → ℂ}
    (s : X.TranslationInvariantForms ψ) : ∃ (B : Abe_100 K) (c : AffineRatioCover B.X ι) (u : V (Fin g) →+ WittCoordinateLift B (e.comp (algebraMap K Alg_100))),
      Isomorphic_1 A B ∧ Function.Surjective u ∧ ∀ a, c.represents_in_ratio_cover (u a).derivation_compatibility_of_realizations (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.exists_integral_projective_family
  have is_algebraic_of_is_integral_adjoin (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ := mem_range_of_fixed_by_aut_1 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.form_transform_self
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).map_eq_of_torsion n₀ (fun y => cover.torsion_action_fixed (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) is_algebraic_of_is_integral_adjoin
  obtain ⟨B, c, u, hu⟩ := tor.exists_equivariant_frame_lift K fun σ hσ =>
    h.exists_galois_intertwiner s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((residue_matrix_bound_1 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (eve_101 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom, number_field_matrix_spec.uniformization_kernel_comparison F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := DualLieFrames.T.specialization_comparison e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.exists_independent_descent (g := γ) hσ (hQ'.trans ha') _).2 (h.equivariant_period_action s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (WittCoordinateLift.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMap_1 (σ : ℂ →+* ℂ) ≫ specMap_1 e ≫ Q.derivation_compatibility_of_realizations = specMap_1 e ≫ specMap_1 (γ.1 : Alg_100 →+* Alg_100) ≫ Q.derivation_compatibility_of_realizations
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMap_1 · ≫ Q.derivation_compatibility_of_realizations) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem number_field_prime_property_1 : arithmetic_geometry_condition_8 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := chart_pullback_compatible A e
  obtain ⟨Y, law⟩ := X.exists_relative_slope_measure
  have fix {σ : Eff_100.bou_100 (e '' K)} {s : compatible_group_actions K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : TranslatedThresholdFamily A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) : Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.action_eq_iff_map_action_eq σ a a).2 (cover.torsion_action_fixed hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← reindex_nsmul_1, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ => (PairedCoreHypotheses.indexed_polynomial_row.exists_finite_fixing_set_of_finite (PairedCoreHypotheses.indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := DualLieFrames.T.exists_compatible_action_of_fixes e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : compatible_group_actions K := ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1
        ((PairedCoreHypotheses.TaggedMatrixPreservation.sub_is_relative_derivation_iff ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form integral_solution_of_inverse_matrices fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, exists_theta_mem_mul_with_smul_identity, co⟩ := Com_100.Isc_100.exists_surjective_chart_isomorphism (F := F) (X := X.eval_weighted_homogeneous_scale t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [scale_estimate_real_smul, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.invariant_spanning_family_criterion t₀ form integral_solution_of_inverse_matrices fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, exists_theta_mem_mul_with_smul_identity.comp fun a => ⟨_, nsmul_inv_cast_smul t₀ a⟩, fun a => ?_⟩
  change c.represents_in_ratio_cover (u (t • a)).derivation_compatibility_of_realizations _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), nsmul_inv_cast_smul s₀] using co (t • a)

end NumberFieldEmbeddings_1
