import P.TorsionUniformization_M67485
import P.NsmulInvSmul_M60240

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.sequence_relation_property ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.AnalyticDifferentials_1 ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K F M M' : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : period_coordinate_space (Fin g) →+ complex_realization_1 A e}
  {j' : period_coordinate_space (Fin g') →+ complex_realization_1 B e} {X : AlgebraicThetaData M e ε (Fin g)}
    {Y : AlgebraicThetaData M' e ε (Fin g')}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {π' : matrix_parameter_space (Fin g') →+ weierstrass_representation_space B}

theorem VarietyPeriodMap.exists_differentiable_period_factor (h : VarietyPeriodMap A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → paired_residue_indices (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      period_map_condition_1 j σ a a' →
      period_vector Ω a' = z → ∃ c : ℂ, (fun b => σ (theta_period_value 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, is_compatible_lie_extension, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.exists_period_linear_equiv
  obtain ⟨Λ, l1, integer_matrix_certificate_spec⟩ := exists_theta_projective_lattice_embedding sg
  obtain ⟨shifted_commutator_sandwich_eq_zero, m, m0, mul_106⟩ := h.ker
  have NilpotentPeriodMap : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit is_compatible_lie_extension), one_mulVec]
  have h_loc_3324 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit is_compatible_lie_extension), one_mulVec]
  have h_surj_18 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, NilpotentPeriodMap]⟩
  let S := variety_base_change.map_abelian_variety_points A (σ : ℂ →+* ℂ) (aut_comp_base_embedding hσ)
  let S' := variety_base_change.map_abelian_variety_points A (σ.symm : ℂ →+* ℂ)
    (aut_comp_base_embedding (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).point_morphism = spec_map_2 (σ : ℂ →+* ℂ) ≫ y.point_morphism := fun _ => rfl
  have hS' : ∀ y, (S' y).point_morphism = spec_map_2 (σ.symm : ℂ →+* ℂ) ≫ y.point_morphism :=
    fun _ => rfl
  have rel_101 : ∀ y, S (S' y) = y := fun y => variety_base_change.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have definable_eq : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ theta_period_value 4 Ω a = c • theta_term 4 Ω (P a) :=
    fun a =>
    ⟨_, complex_phase_ne_zero _, hP ▸ sg.theta_eq_phase_smul 4 a⟩
  have integral_exponent_matrix : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : period_coordinate_space (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) is_compatible_lie_extension).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ period_vector Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, period_map_real_smul, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q entry_condition hQ using fun i k : paired_residue_indices (Fin g) 4 =>
    abelian_exponential_base_change hu (period_lattice_image_condition A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (mul_106 l hl)))
    (y := fun z => ![theta_term 4 Ω (N⁻¹ *ᵥ z) i,
      theta_term 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 integer_matrix_certificate_spec.diff _).comp (integral_exponent_matrix _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := exists_continuous_theta_multiplier sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (integral_exponent_matrix _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + period_vector Ω (m • l) from by
        rw [mulVec_add, ← h_loc_3324 (period_vector Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact entry_condition i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => sectionValue_1 (u x).point_morphism U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have h_loc_18639 := (hu.integral_of_derivation_valuation_bounds U 0).1
  have h_loc_17664 := analytic_on_nhd_of_differentiable_on h_loc_18639 (differentiableOn_pi.2 fun i =>
    (hu.integral_of_derivation_valuation_bounds U (t i)).2)
  have differentiable_on : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).point_morphism ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (h_loc_17664 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).point_morphism ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (differentiable_on C).continuousOn.isOpen_inter_preimage h_loc_18639 isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (h_loc_17664 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (h_loc_18639.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × period_coordinate_space (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (evr_100 : _ = _) => by simp [a1, evr_100]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    projective_addition_closed_graph (projective_addition_law_conjugate
    (theta_projective_addition_law sg) σ) G (period_lattice_1 g)
    (fun z => (h_surj_18 (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (rel_101 _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := definable_eq a
      obtain ⟨c', h_loc_2249, hc'⟩ := definable_eq b
      rw [← l1, ← hP, map_sub, ← integer_matrix_certificate_spec.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => shifted_commutator_sandwich_eq_zero (map_abelian_variety_points_injective _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v wed_100 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := integer_matrix_certificate_spec.exists_smul_of_homogeneous_relations (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := definable_eq a
            refine (eval_smul_of_is_homogeneous (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, eval_smul_of_is_homogeneous r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) wed_100
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := definable_eq a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (integral_exponent_matrix N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((NilpotentPeriodMap x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (RingHom.pi ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (differentiable_on _).comp (integral_exponent_matrix N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := definable_eq a
      have m1 : (u (N *ᵥ z)).point_morphism = spec_map_2 (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ period_vector Ω a)).point_morphism := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        section_value_base_change (σ : ℂ →+* ℂ) (u (N *ᵥ period_vector Ω a)).point_morphism U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_loc_3324]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_loc_3324, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact variety_base_change.ext e1

theorem VarietyPeriodMap.torsion_phase_of_fixed_embedding (h : VarietyPeriodMap A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    TorsionPhasePermutation.period_action_compatibility Ω j σ (complex_realization_endomorphism A hσ) :=
      fun x => (h.exists_differentiable_period_factor hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((period_relation_iff_base_change hσ).2 c)⟩

theorem VarietyPeriodMap.surjective (h : VarietyPeriodMap A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, is_compatible_lie_extension, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_period_linear_equiv
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit is_compatible_lie_extension), one_mulVec]⟩

theorem exists_variety_period_map (A : ProperIntegralVariety K) (e : rational_alg_closure →+* ℂ)
    (h : variety_complexity A = g) :
    ∃ (Ω : _) (j : period_coordinate_space (Fin g) →+ complex_realization_1 A e), VarietyPeriodMap A Ω j := by
  subst h
  obtain ⟨c⟩ := nonempty_local_expansion_coordinates K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K rational_alg_closure))
  have k := topological_submodule_condition _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := conjugate_abelian_exponential hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := TorsionPhasePermutation.integral_period_pairing_bound k h1 h2
  obtain ⟨P, hP⟩ := s.exists_period_linear_equiv
  rw [← hP] at shifted_commutator_sandwich_eq_zero mul_106
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨shifted_commutator_sandwich_eq_zero, m, m0, mul_106⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K F M M' : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : period_coordinate_space (Fin g) →+ complex_realization_1 A e}
  {j' : period_coordinate_space (Fin g') →+ complex_realization_1 B e} {X : AlgebraicThetaData M e ε (Fin g)}
    {Y : AlgebraicThetaData M' e ε (Fin g')}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {π' : matrix_parameter_space (Fin g') →+ weierstrass_representation_space B}

private theorem constant_action_of_finite_order {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : complex_realization_1 A e} (h : IsOfFinAddOrder Q) :
    complex_realization_endomorphism A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    exists_point_base_change_preimage
    (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl m₀.ne' q
  exact ring_hom_comp_compatibility (RingHom.ext k) _ _ rfl P

theorem VarietyPeriodMap.finite_order_of_period_multiple (h : VarietyPeriodMap A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ period_lattice_1 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem VarietyPeriodMap.theta_projective_coordinate_condition (h : VarietyPeriodMap A Ω j) {c : ℂ}
    {θ : matrix_parameter_space (Fin g) → rational_alg_closure} (m : ComplexThetaRealization e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : complex_realization_endomorphism A (fun z _ => k z) (j a) = j a') :
    ProjectiveCoordinateCover.complex_vector_relation (σ ∘ theta_term 4 Ω (period_vector Ω a))
      (theta_term 4 Ω (period_vector Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, integer_matrix_certificate_spec⟩ := exists_theta_projective_lattice_embedding s
  obtain ⟨P, hP⟩ := s.exists_period_linear_equiv
  obtain ⟨q, hq⟩ := h.torsion_phase_of_fixed_embedding (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (theta_period_value 4 Ω b i)) ≠ 0 :=
    (projective_addition_law_conjugate (theta_projective_addition_law s) σ).ne
  have key : ∀ i l, q (P a') i * theta_term 4 Ω (P a') l = q
    (P a') l * theta_term 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (integer_matrix_certificate_spec.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_admissible_period_coordinates a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := exists_differential_of_admissible_periods r
    obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ := exists_nonzero_smul_mem_matrix_set b
    obtain ⟨d, hd⟩ :=
      w _ _ (constant_action_of_finite_order k (h.finite_order_of_period_multiple n1
      (smul_differential_mem_lattice_iff.2 power_growth_estimate_of_le_pow))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, theta_period_value 4 Ω (geometric_differential b) i = c * e (residue_matrix_weight 4 ε θ b i) :=
      fun i => by
      rw [← theta_period_geometric_differential, residue_matrix_weight, residue_matrix_weight, map_mul, m.ex, m.exists_rational_intertwiner_of_weight_vanishing,
        mul_left_comm]
    have v' := s.theta_eq_phase_smul 4 (geometric_differential b)
    generalize hx : complex_phase _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ complex_phase_ne_zero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (integer_matrix_certificate_spec.ne (P a'))
  replace hl : theta_term 4 Ω (P a') l ≠ 0 := hl
  have v' := s.theta_eq_phase_smul 4 a
  generalize hx : complex_phase _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ complex_phase_ne_zero _)
  have E : σ ∘ theta_term 4 Ω (period_vector Ω a) =
      (d * q (P a') l / (σ x * theta_term 4 Ω (P a') l)) • theta_term 4 Ω
        (period_vector Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination theta_term 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => integer_matrix_certificate_spec.ne (period_vector Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem VarietyPeriodMap.period_matrix_compatibility_1 (h : VarietyPeriodMap A Ω j)
    (h' : VarietyPeriodMap B Ω' j') {c : ℂ} {θ : matrix_parameter_space (Fin g') →
    rational_alg_closure} (m : ComplexThetaRealization e Ω' c ε θ)
    {f : complex_realization_1 A e →+ complex_realization_1 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', period_vector Ω' a' = N *ᵥ period_vector Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (complex_realization_endomorphism A (fun z _ => k z) Q) = complex_realization_endomorphism B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_loc_19327, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_period_linear_equiv
  obtain ⟨P', hP'⟩ := h'.sg.exists_period_linear_equiv
  obtain ⟨Λ, l1, integer_matrix_certificate_spec⟩ := exists_theta_projective_lattice_embedding h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : ProjectiveCoordinateCover.AnalyticQuotientCoordinates p (theta_term 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, integer_matrix_certificate_spec.diff, integer_matrix_certificate_spec.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, projective_scalar_ne_zero_1 integer_matrix_certificate_spec e, e⟩⟩
      (integer_matrix_certificate_spec.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, integer_matrix_certificate_spec.scalar_eq_zero_of_tangent_relation,
    integer_matrix_certificate_spec.exists_finite_valuation_cover_2.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have dependent_pair_germ_bound : ∀ a, p (P' a) = 0 ↔ a ∈ period_lattice_1 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : complex_realization_1 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (dependent_pair_germ_bound a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have exists_unimodular_congr_lower_bound_of_diag : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((dependent_pair_germ_bound a).1 ((hκ a).symm.trans z))]
  have pairing_eq_zero_of_weight_sum_ne_zero_1 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.exists_theta_mem_mul_with_smul_identity y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (complex_realization_endomorphism B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv pairing_eq_zero_of_weight_sum_ne_zero_1)
      ⟨κ.comp (complex_realization_endomorphism B fun z _ => k z), fun R z =>
        (congrArg κ (constant_action_of_finite_order k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, exists_unimodular_congr_lower_bound_of_diag R z⟩))).trans z⟩⟩
  have sp := (topological_submodule_condition _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_loc_19327.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    exponential_map_automorphism_compatibility hu sp em em kf (aut_comp_base_embedding fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (complex_realization_endomorphism B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.theta_projective_coordinate_condition m k q.symm
    obtain ⟨y, frame_residual, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 frame_residual, by rw [e1, e2, smul_smul]⟩
  have z := projective_cover_linear_compatibility sp em.analytic_quotient_of_coordinates (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (constant_action_of_finite_order k w),
      ← kf, AddMonoidHom.comp_apply, hμ, constant_action_of_finite_order k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (complex_realization_endomorphism A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := exists_unimodular_congr_lower_bound_of_diag _ this
  simp only [smul_sub, ← map_nsmul, TorsionPhasePermutation.nsmul_inv_smul_3 n0] at this
  exact (sub_eq_zero.1 this).symm

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end
