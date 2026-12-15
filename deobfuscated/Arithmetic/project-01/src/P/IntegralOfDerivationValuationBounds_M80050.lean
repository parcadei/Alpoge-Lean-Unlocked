import P.ExistsBihomogeneousCoordinates_M23913
import P.EvalFrobeniusScaling_M21518
import P.ExistsSubstHomPreservingConstant_M26175
import P.AdditionLawMap_M88787
import P.BiquadraticAdditionFormula_M40919
import P.ExistsLatticeReprOfMem_M83603
import P.LocalSectionDifferential_M13208
import P.UniformizationPreimageContainsTop_M15890
import P.ConjugatePeriodLattice_M35184
import P.AlgebraicIndependentOfAdjoinEqTop_M06556
import P.SubmoduleTopologyProperty_M42673
import P.PointMapInjective_M26732
import P.ExistsAlgEquivOfFixedValues_M19504

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K F M M' : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e}
  {j' : V (Fin g') →+ BoundedCoefficientFamily B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {π' : auxiliary_index_type (Fin g') →+ PairedCoreHypotheses.TranslatedThresholdFamily B}

theorem PeriodUniformization.integral_of_derivation_valuation_bounds (h : PeriodUniformization A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → FiniteRelationWitnesses (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', FiniteEvaluationScheme j σ a a' →
      eve_101 Ω a' = z → ∃ c : ℂ, (fun b => σ (exi_110 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, is_compatible_lie_extension, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨Λ, l1, integer_matrix_certificate_spec⟩ := projective_lattice_embedding_weierstrass sg
  obtain ⟨shifted_commutator_sandwich_eq_zero, m, m0, mul_106⟩ := h.ker
  have NilpotentPeriodMap : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit is_compatible_lie_extension), one_mulVec]
  have h_loc_3324 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit is_compatible_lie_extension), one_mulVec]
  have h_surj_18 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, NilpotentPeriodMap]⟩
  let S := PairedCoreHypotheses.WittCoordinateLift.map A (σ : ℂ →+* ℂ) (embedding_comp_fixed hσ)
  let S' := PairedCoreHypotheses.WittCoordinateLift.map A (σ.symm : ℂ →+* ℂ)
    (embedding_comp_fixed (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).derivation_compatibility_of_realizations = PairedCoreHypotheses.specMap_1 (σ : ℂ →+* ℂ) ≫ y.derivation_compatibility_of_realizations := fun _ => rfl
  have hS' : ∀ y, (S' y).derivation_compatibility_of_realizations = PairedCoreHypotheses.specMap_1 (σ.symm : ℂ →+* ℂ) ≫ y.derivation_compatibility_of_realizations := fun _ => rfl
  have rel_101 : ∀ y, S (S' y) = y := fun y => PairedCoreHypotheses.WittCoordinateLift.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have definable_eq : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ exi_110 4 Ω a = c • weierstrass_root_parameters 4 Ω (P a) := fun a =>
    ⟨_, ex_ne_zero_2 _, hP ▸ sg.four_tuple_congr 4 a⟩
  have integral_exponent_matrix : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) is_compatible_lie_extension).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ eve_101 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, scale_estimate_real_smul, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q entry_condition hQ using fun i k : FiniteRelationWitnesses (Fin g) 4 => abelian_uniformization_compatibility hu (correspondence_map_linear A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (mul_106 l hl)))
    (y := fun z => ![weierstrass_root_parameters 4 Ω (N⁻¹ *ᵥ z) i, weierstrass_root_parameters 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 integer_matrix_certificate_spec.diff _).comp (integral_exponent_matrix _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := root_parameters_period_shift sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (integral_exponent_matrix _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + eve_101 Ω (m • l) from by
        rw [mulVec_add, ← h_loc_3324 (eve_101 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact entry_condition i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => PairedCoreHypotheses.ev (u x).derivation_compatibility_of_realizations U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have h_loc_18639 := (hu.integral_of_derivation_valuation_bounds U 0).1
  have h_loc_17664 := analytic_on_nhd_of_differentiable_on_1 h_loc_18639 (differentiableOn_pi.2 fun i => (hu.integral_of_derivation_valuation_bounds U (t i)).2)
  have differentiable_on : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).derivation_compatibility_of_realizations ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (h_loc_17664 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).derivation_compatibility_of_realizations ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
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
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (evr_100 : _ = _) => by simp [a1, evr_100]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := projective_addition_graph (addition_law_map (bihomogeneous_addition_of_orbit_approximation sg) σ) G (BranchedFiberData g)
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
    (fun a (ha : _ = _) => shifted_commutator_sandwich_eq_zero (PairedCoreHypotheses.point_map_injective _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v wed_100 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := integer_matrix_certificate_spec.ofl_100 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := definable_eq a
            refine (Adj_101.eval_smul_of_homogeneous (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, Adj_101.eval_smul_of_homogeneous r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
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
    (fun i k => (p i k).map (Pi.ringHom ev))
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
      have m1 : (u (N *ᵥ z)).derivation_compatibility_of_realizations = PairedCoreHypotheses.specMap_1 (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ eve_101 Ω a)).derivation_compatibility_of_realizations := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := SchemePointTransport.eval_frobenius_scaling (σ : ℂ →+* ℂ) (u (N *ᵥ eve_101 Ω a)).derivation_compatibility_of_realizations U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_loc_3324]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_loc_3324, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact PairedCoreHypotheses.WittCoordinateLift.ext e1

theorem PeriodUniformization.height_bound_of_local_estimates (h : PeriodUniformization A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.period_action_compatible Ω j σ (exists_alg_equiv_of_fixed_values A hσ) := fun x => (h.integral_of_derivation_valuation_bounds hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((GeometricMatrix.finite_evaluation_iff_lift_map_eq hσ).2 c)⟩

theorem PeriodUniformization.exists_theta_mem_mul_with_smul_identity (h : PeriodUniformization A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, is_compatible_lie_extension, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit is_compatible_lie_extension), one_mulVec]⟩

theorem exists_transcendental_element_1 (A : Abe_100 K) (e : Alg_100 →+* ℂ) (h : PairedCoreHypotheses.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ BoundedCoefficientFamily A e), PeriodUniformization A Ω j := by
  subst h
  obtain ⟨c⟩ := dedekind_field_geometry K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K Alg_100))
  have k := submodule_topology_property _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := local_section_differential hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := J.exists_lattice_period_matrix k h1 h2
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  rw [← hP] at shifted_commutator_sandwich_eq_zero mul_106
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨shifted_commutator_sandwich_eq_zero, m, m0, mul_106⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end finite_place_sum.ControlledFiberMap

end
