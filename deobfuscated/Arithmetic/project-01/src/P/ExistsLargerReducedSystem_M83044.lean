import P.ExistsDerivationTestFamily_M49330
import P.ExistsLatticeMatrixBasis_M90278
import P.UniformBoundOnCompactFlats_M52092
import P.SubmoduleGroupProperty_M32229

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Eff_100

open CategoryTheory in
private theorem realization_map_equivariant {K : Equ_100} (A : Abe_100 K) (e : Alg_100 →+* ℂ) :
    ∃ φ : Eff_100.bou_100 (e '' K) →* Module.End ℤ (WittCoordinateLift A (e.comp (algebraMap K Alg_100))),
      ∀ σ P, (φ σ P).derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations :=
  ⟨{ toFun σ := (WittCoordinateLift.map A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (by
       change PairedCoreHypotheses.specMap_1 (RingHom.id ℂ) ≫ P.derivation_compatibility_of_realizations = _
       simp [PairedCoreHypotheses.specMap_1]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) (by
       change PairedCoreHypotheses.specMap_1 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.derivation_compatibility_of_realizations =
         PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 (τ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations
       simp [PairedCoreHypotheses.specMap_1]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem bounded_parameters_preserve_projective_orbit (K : Equ_100) [NumberField K] {e : Alg_100 →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : is_dependent_over_set.Gal_100 e Λ f) (der_100 : ∀ σ : Eff_100.bou_100 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : Abe_100 K) (F : Com_100 A e g) (c : AffineRatioCover A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, is_etale_polynomial_presentation e y (f z) → ∃ P, WittCoordinateLift.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : TranslatedThresholdFamily A) y z, WittCoordinateLift.map A e rfl P = F.exp (T z) → (c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y ↔ is_etale_polynomial_presentation e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z', (F.exp (T z')).derivation_compatibility_of_realizations = specMap_1 σ ≫ (F.exp (T z)).derivation_compatibility_of_realizations →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.exists_equivariant_frame_lift K fun σ hσ => by
    let τ : Eff_100.bou_100 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_quotient_hom_of_conjugate tor (der_100 τ).2 (fun w => ?_) (der_100 τ).1
    obtain ⟨z, a, q⟩ := (der_100 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (is_dependent_over_set.scalar_ne_zero_of_conjugate_eq_smul tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.exists_iterate_stable_prime_subset z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction c (algebraMap K Alg_100) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := is_dependent_over_set.tensor_map_left_injective B e ((PairedCoreHypotheses.WittCoordinateLift.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map c σ (hu.co z)
    obtain ⟨a, ha⟩ := (hu.co z').smul.1 (show c.EtaleSolution (u z').derivation_compatibility_of_realizations _ from (congrArg (c.EtaleSolution · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem The_100.theta_value_entry_nonvanishing.exists_larger_reduced_system {K : Equ_100} [NumberField K] {g k m n q R : ℕ} {c : The_100 g k m} {ζ : Alg_100}
    (v : c.theta_value_entry_nonvanishing K n) (exists_integral_tuple_of_valuation_bound : c.InvariantPairApproximation ζ q R) {e : Alg_100 →+* ℂ} (he : e ζ = ex (1 / (extension_degree_bound g k : ℂ) ^ 2)) :
    ∃ (A : Abe_100 K) (F : Com_100 A e g) (Y : EquivariantAnalyticCover g q m _ _),
      c.Isw_100 A ∧ F.TranslationInvariantForms Y ∧ Y.theta_table_compatible e c := by
  have k₀ := v.ne_zero
  have M₀ : extension_degree_bound g k ≠ 0 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  obtain ⟨Ω, κ, h_mem_2487, infinite_place_bounds_1, table⟩ := exists_integral_tuple_of_valuation_bound.table.exists_lattice_matrix_basis M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : torsion_card_le_degree_pow (extension_degree_bound g k) (up (0 : FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k))) = 0 :=
    (congrArg _ lattice_embedding_zero).trans (smul_zero _)
  have hy (b) : NumberFieldEmbeddings_1.theta_coefficient 8 Ω b = κ * e (c.theta_coefficient b) := by
    obtain ⟨b', q⟩ := exists_scaled_relation_witness (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, generic_point_eq_orbit_eval h_mem_2487, trdeg_of_independent_coordinate_polynomials, sym_zero_1, zero_add, integral_generator_mod_prime b', q,
      show exists_kernel_vector_or_bounded_multiplier ((2 * k) • up b) = (2 * k) • exists_kernel_vector_or_bounded_multiplier (up b) from map_nsmul (period_lattice_hom g) _ _, NumberFieldEmbeddings_1.theta_coefficient, integral_generator_mod_prime]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero_2, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_invariant_family h_mem_2487 k₀ (L := c.dis_101) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_generic_torsion_point infinite_place_bounds_1 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show NumberFieldEmbeddings_1.theta_coefficient 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_bounds_1]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.integral_solution_of_inverse_matrices.trans (by
      simp only [c.period_lattice_scaled_coordinates k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_integral_projective_family
  have cone := @h.torsion_relation_evaluation _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  have vanishing_of_opposite_linear_forms : is_etale_polynomial_presentation e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : Eff_100.bou_100 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, exists_iterate_stable_prime_subset, coord, conj⟩ := bounded_parameters_preserve_projective_orbit K tor
    fun σ => ⟨vanishing_of_opposite_linear_forms.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.exists_bounded_rational_representation.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.exists_bounded_rational_representation.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective j := F.exp_parameter_spec.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans exists_integral_tuple_of_valuation_bound.dvd
  have exponent (l) : j (q • exists_kernel_vector_or_bounded_multiplier l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := dist_le_of_rare_residue_error (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show up (0 : FiniteRelationWitnesses (Fin g) k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, exists_integral_tuple_of_valuation_bound.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (period_lattice_hom g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := SeparatingFormFamily.trivial_invariant_family h_mem_2487 (left_ne_zero_of_mul (hr ▸ k₀)) j exists_theta_mem_mul_with_smul_identity (fun a ha => X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.LatticeThetaFunction G ↔ X.LatticeThetaFunction G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := realization_map_equivariant A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i => (theta.2 (s.isTheta i)).form_transform_self σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.integral_solution_of_inverse_matrices)
      (submodule_group_property _ _ _ _ X _ (theta.1 (SeparatingFormFamily.base_estimate_is_theta_function b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 vanishing_of_opposite_linear_forms, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ := conj σ.1 (P a) (P a') ((congrArg WittCoordinateLift.derivation_compatibility_of_realizations q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (eve_101 Ω a) = _ from hb, show f (eve_101 Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have filtered_piece_le_homogeneous_image (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := exists_theta_mem_mul_with_smul_identity (WittCoordinateLift.map A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (filtered_piece_le_homogeneous_image y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (filtered_piece_le_homogeneous_image y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : is_etale_polynomial_presentation e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (exists_iterate_stable_prime_subset _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end NumberFieldEmbeddings_1
