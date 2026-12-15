import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.EncardGeOfShortVector_M94952
import P.MemLatticeIffExistsEmbedding_M39338
import P.NsmulInvSmul_M37019
import P.IntegralOfDerivationValuationBounds_M80050
import P.PositiveCoordinateScaling_M49395

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K F M M' : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e}
  {j' : V (Fin g') →+ BoundedCoefficientFamily B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {π' : auxiliary_index_type (Fin g') →+ PairedCoreHypotheses.TranslatedThresholdFamily B}

theorem constant_action_fixes_torsion {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : BoundedCoefficientFamily A e} (h : IsOfFinAddOrder Q) :
    exists_alg_equiv_of_fixed_values A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := exists_lift_of_torsion (field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl m₀.ne' q
  exact ThetaLevelHypotheses.ring_hom_comp_compatible (RingHom.ext k) _ _ rfl P

theorem PeriodUniformization.tor (h : PeriodUniformization A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ BranchedFiberData g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem PeriodUniformization.weierstrass_parameters_map (h : PeriodUniformization A Ω j) {c : ℂ} {θ : auxiliary_index_type (Fin g) → Alg_100} (m : PadicComplexRealization e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : exists_alg_equiv_of_fixed_values A (fun z _ => k z) (j a) = j a') :
    TupleClosureAxioms.complex_coordinate_relation (σ ∘ weierstrass_root_parameters 4 Ω (eve_101 Ω a)) (weierstrass_root_parameters 4 Ω (eve_101 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, integer_matrix_certificate_spec⟩ := projective_lattice_embedding_weierstrass s
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  obtain ⟨q, hq⟩ := h.height_bound_of_local_estimates (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (exi_110 4 Ω b i)) ≠ 0 := (addition_law_map (bihomogeneous_addition_of_orbit_approximation s) σ).ne
  have key : ∀ i l, q (P a') i * weierstrass_root_parameters 4 Ω (P a') l = q (P a') l * weierstrass_root_parameters 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (integer_matrix_certificate_spec.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_rat a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat r
    obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    obtain ⟨d, hd⟩ := w _ _ (constant_action_fixes_torsion k (h.tor n1 (mem_branched_fiber_iff.2 power_growth_estimate_of_le_pow))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, exi_110 4 Ω (chain_of_injective_reindexing b) i = c * e (exists_homogeneous_polynomial_over_algebra 4 ε θ b i) := fun i => by
      rw [← SchemeDifferentials.reindex_reduction_eq, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, map_mul, m.ex, m.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]
    have v' := s.four_tuple_congr 4 (chain_of_injective_reindexing b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ AdjointGeneratingTriple.ex_pow_succ_ne_zero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (integer_matrix_certificate_spec.ne (P a'))
  replace hl : weierstrass_root_parameters 4 Ω (P a') l ≠ 0 := hl
  have v' := s.four_tuple_congr 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ AdjointGeneratingTriple.ex_pow_succ_ne_zero _)
  have E : σ ∘ weierstrass_root_parameters 4 Ω (eve_101 Ω a) =
      (d * q (P a') l / (σ x * weierstrass_root_parameters 4 Ω (P a') l)) • weierstrass_root_parameters 4 Ω (eve_101 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination weierstrass_root_parameters 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => integer_matrix_certificate_spec.ne (eve_101 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem PeriodUniformization.map_sub_sum_zsmul (h : PeriodUniformization A Ω j) (h' : PeriodUniformization B Ω' j') {c : ℂ} {θ : auxiliary_index_type (Fin g') → Alg_100} (m : PadicComplexRealization e Ω' c ε θ)
    {f : BoundedCoefficientFamily A e →+ BoundedCoefficientFamily B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', eve_101 Ω' a' = N *ᵥ eve_101 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (exists_alg_equiv_of_fixed_values A (fun z _ => k z) Q) = exists_alg_equiv_of_fixed_values B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_loc_19327, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := h'.sg.exists_continuous_linear_equiv_uniformization
  obtain ⟨Λ, l1, integer_matrix_certificate_spec⟩ := projective_lattice_embedding_weierstrass h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : complex_coordinate_families_condition.TaylorCoefficient.TaggedMatrixPreservation p (weierstrass_root_parameters 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, integer_matrix_certificate_spec.diff, integer_matrix_certificate_spec.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, projective_scalar_ne_zero integer_matrix_certificate_spec e, e⟩⟩
      (integer_matrix_certificate_spec.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, integer_matrix_certificate_spec.scalar_eq_zero_of_tangent_relation,
    integer_matrix_certificate_spec.exists_finite_valuation_cover_2.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have dependent_pair_germ_bound : ∀ a, p (P' a) = 0 ↔ a ∈ BranchedFiberData g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : BoundedCoefficientFamily B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.exists_theta_mem_mul_with_smul_identity)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (dependent_pair_germ_bound a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have exists_unimodular_congr_lower_bound_of_diag : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.exists_theta_mem_mul_with_smul_identity R
    rw [← map_nsmul, hn a ((dependent_pair_germ_bound a).1 ((hκ a).symm.trans z))]
  have pairing_eq_zero_of_weight_sum_ne_zero_1 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.exists_theta_mem_mul_with_smul_identity y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (exists_alg_equiv_of_fixed_values B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv pairing_eq_zero_of_weight_sum_ne_zero_1)
      ⟨κ.comp (exists_alg_equiv_of_fixed_values B fun z _ => k z), fun R z => (congrArg κ (constant_action_fixes_torsion k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, exists_unimodular_congr_lower_bound_of_diag R z⟩))).trans z⟩⟩
  have sp := (submodule_topology_property _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_loc_19327.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := ThetaLevelHypotheses.uniformization_compatibility_of_spanning_kernel hu sp em em kf (embedding_comp_fixed fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.exists_theta_mem_mul_with_smul_identity (exists_alg_equiv_of_fixed_values B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.weierstrass_parameters_map m k q.symm
    obtain ⟨y, frame_residual, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 frame_residual, by rw [e1, e2, smul_smul]⟩
  have z := ThetaLevelHypotheses.linear_map_of_spanning_kernel sp em.geometric_reduction_of_scalar_tower (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (constant_action_fixes_torsion k w),
      ← kf, AddMonoidHom.comp_apply, hμ, constant_action_fixes_torsion k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.exists_theta_mem_mul_with_smul_identity Q
  obtain ⟨x, hx⟩ := hu.surj (exists_alg_equiv_of_fixed_values A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := exists_unimodular_congr_lower_bound_of_diag _ this
  simp only [smul_sub, ← map_nsmul, J.nsmul_inv_smul_1 n0] at this
  exact (sub_eq_zero.1 this).symm

end finite_place_sum.ControlledFiberMap

end
