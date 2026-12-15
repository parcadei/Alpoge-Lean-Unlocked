import P.RationalBoxApproximation_M48317
import P.MapBilinearExpression_M99624
import P.ExistsIntermediateFieldWithIndepGenera_M09937
import P.TangentMinorCrossIdentity_M68913
import P.ExistsLatticeReprOfMem_M83603
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open DualLieFrames.T ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple is_dependent_over_set PlaneCurveParametrizationData Matrix

theorem NormedSubspaces.integer_matrix_certificate_spec {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] {Λ : AddSubgroup E} {X : E → I → ℂ}
    (t : ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ X) (L : (I → ℂ) ≃L[ℂ] J → ℂ) : ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ (L ∘ X) := by
  refine ⟨L.differentiable.comp t.diff, fun z q => t.ne z (L.injective (q.trans (map_zero L).symm)),
    fun z w => (exists_congr fun c => ?_).trans (t.inj z w), fun z v c q => ?_, t.exists_finite_valuation_cover_2, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_smul, L.injective.eq_iff]
  · rw [L.comp_fderiv] at q
    exact t.scalar_eq_zero_of_tangent_relation z v c (L.injective (q.trans (map_smul L _ _).symm))

theorem NormedSubspaces.is_unit_of_specialized_block_matrix {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : Adj_101 W) {r : (Fin h → ℂ) → ℂ} (r1 : Differentiable ℂ r) {R : V (Fin h) → ℂ}
    (hR : ∀ v, R v = ex ((4 : ℕ) ^ 2 * (complex_of_rooted_direction_system v.1 ⬝ᵥ eve_101 W v)) * r (eve_101 W v))
    (has_prescribed_valuation_weights_1 : ∀ l v, R (v + exists_kernel_vector_or_bounded_multiplier l) = ex ((4 : ℕ) ^ 2 * sym v (exists_kernel_vector_or_bounded_multiplier l)) * R v) : ∃ γ : FiniteRelationWitnesses (Fin h) 4 → ℂ, ∀ v, R v = γ ⬝ᵥ exi_110 4 W v := by
  obtain ⟨π, hπ⟩ := s.exists_continuous_linear_equiv_uniformization
  have definable_exists_finite_coefficient_data : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.is_unit_of_specialized_block_matrix (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : eve_101 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • eve_101 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : complex_of_rooted_direction_system (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • complex_of_rooted_direction_system a.1 := funext fun i => by simp [complex_of_rooted_direction_system]
      beta_reduce
      rw [hR, e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ definable_exists_finite_coefficient_data, has_prescribed_valuation_weights_1, ← mul_assoc, ← determinant_product_equations_add, sym_smul_left, sym_smul_left, sym_skew a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, ex_zero_2, one_mul]) _ _ ?_
      push_cast
      ring
  refine ⟨γ, fun v => ?_⟩
  have := congrFun hγ (((4 : ℕ) : ℝ) • v)
  rw [inv_smul_smul₀ definable_exists_finite_coefficient_data, Finset.sum_apply] at this
  exact this

theorem canonical_height_group_property_1 : CanonicalHeights_1.arithmetic_scheme_condition_2 := by
  intro h e W c₀ ε θ dyadic_quadratic_valuation_bound T _ x τ ρ homogeneous_system_of_integral_extension
  have s := dyadic_quadratic_valuation_bound.sg
  obtain ⟨H, hH, k⟩ := FiniteMatrixSums_2.period_matrix_dot_product s.1 s.2
  replace k (a b) : (weighted_product_bound H (eve_101 W a) (eve_101 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, lie_generators_eq_smul⟩ := SmoothMorphisms.integral_of_derivation_valuation_bounds s hH k
  obtain ⟨Λ, hΛ, t⟩ := projective_lattice_embedding_weierstrass s
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  have exists_injective_matrix_extension : ∀ z, ∃ a, eve_101 W a = z := fun z => hP ▸ P.surjective z
  have v (a) : Complex.exp (Real.pi / 2 * f (eve_101 W a)) • weierstrass_root_parameters 4 W (eve_101 W a) =
      Complex.exp (Real.pi / 2 * weighted_product_bound H (eve_101 W a) (eve_101 W a)) • exi_110 4 W a := by
    rw [lie_generators_eq_smul, FiniteMatrixSums_2.map_bilinear_expression, s.four_tuple_congr, smul_smul, ex]
  obtain ⟨u, hu⟩ : ∃ u : AddSubgroup ((Fin h → ℂ) × T), ∀ a b, (eve_101 W a, b) ∈ u ↔ ρ b = a :=
    ⟨(ρ.comp (AddMonoidHom.snd _ _)).eqLocus ((QuotientAddGroup.mk' (BranchedFiberData h)).comp
      (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _))), fun a b => by
        show ρ b = ((P.symm (eve_101 W a) : V (Fin h)) : V (Fin h) ⧸ BranchedFiberData h) ↔ _
        rw [← hP, P.symm_apply_apply]⟩
  have p0 : eve_101 W 0 = 0 := (congrFun hP 0).symm.trans (map_zero P)
  refine ⟨Λ, u, H, fun z => Complex.exp (Real.pi / 2 * f z) • weierstrass_root_parameters 4 W z, ⟨⟨NormedSubspaces.dis_101 P Λ fun a => ?_,
    ⟨Fintype.card (FiniteRelationWitnesses (Fin h) 4), Λ, _, le_rfl, NormedSubspaces.integer_matrix_certificate_spec t (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩, fun a => ?_,
    ⟨fun z => ?_, fun a m => ?_⟩, fun z n n0 m => ?_⟩, ⟨hH, (d.const_mul _).cexp.smul t.diff, fun l m => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z => smul_ne_zero (Complex.exp_ne_zero _) (t.ne z), fun z a m => ?_, fun z w c q => (t.inj z w).1 ?_, fun z c η q => ?_⟩,
    ⟨s, hΛ, hu, k⟩, fun F pri_104 hF => ?_⟩
  · rw [hP]
    exact (hΛ a).trans SchemeDifferentials.exists_lattice_repr_of_mem
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ρ a)
    exact ⟨_, (hu b a).2 hb.symm⟩
  · obtain ⟨a, rfl⟩ := exists_injective_matrix_extension z
    rw [hu, hΛ, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
  · rw [← p0, hu] at m
    exact homogeneous_system_of_integral_extension.inj (m.trans (map_zero ρ).symm)
  · obtain ⟨a, rfl⟩ := exists_injective_matrix_extension z
    rw [← hP, ← map_nsmul, hP, hΛ] at m
    obtain ⟨l, hl⟩ := SmoothMorphisms.exists_lattice_repr_of_mem m
    obtain ⟨q, rfl⟩ := NormedSubspaces.exists_intermediate_field_with_indep_generators n0 hl
    exact ⟨τ q, (hu _ _).2 (homogeneous_system_of_integral_extension.tor q)⟩
  · obtain ⟨b, rfl⟩ := exists_injective_matrix_extension l
    obtain ⟨l', rfl⟩ := SmoothMorphisms.exists_lattice_repr_of_mem ((hΛ b).1 m)
    obtain ⟨a, rfl⟩ := exists_injective_matrix_extension z
    beta_reduce
    rw [v a, ← scale_estimate_add, v, s.even_theta_lattice_translate (by decide), scale_estimate_add, SmoothMorphisms.real_weighted_product_add, SmoothMorphisms.hermitian_pairing_swap_2 hH (eve_101 W a) (eve_101 W (exists_kernel_vector_or_bounded_multiplier l')),
      smul_smul, smul_smul, ex, FiniteMatrixSums_2.e2 _ _ _ (k _ _)]
  · obtain ⟨b, rfl⟩ := exists_injective_matrix_extension z
    obtain ⟨c, hc⟩ := homogeneous_system_of_integral_extension.val a b ((hu b a).1 m)
    exact ⟨_, (v b).trans ((congrArg _ hc).trans (smul_smul _ _ _))⟩
  · exact ⟨_, ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 (q.trans (smul_smul _ _ _))).trans (smul_smul _ _ _)⟩
  · obtain ⟨b, rfl⟩ := exists_injective_matrix_extension z
    exact (homogeneous_system_of_integral_extension.all b _ η (((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((v b).symm.trans q)).trans (smul_smul _ _ _))).imp
      fun a => (hu b a).2
  · obtain ⟨γ, hγ⟩ := NormedSubspaces.is_unit_of_specialized_block_matrix s (r := fun z => (Complex.exp (Real.pi / 2 * f z))⁻¹ * F z)
      (((d.const_mul _).cexp.inv fun _ => Complex.exp_ne_zero _).mul pri_104)
      (R := fun a => (Complex.exp (Real.pi / 2 * weighted_product_bound H (eve_101 W a) (eve_101 W a)))⁻¹ * F (eve_101 W a))
      (fun a => by
        beta_reduce
        rw [lie_generators_eq_smul, FiniteMatrixSums_2.map_bilinear_expression]
        exact (NormedSubspaces.mul_inv_mul_cancel_1 _ (Complex.exp_ne_zero _)).symm) fun l a => by
        beta_reduce
        rw [scale_estimate_add, hF _ ((hΛ _).2 (SchemeDifferentials.exists_lattice_repr_of_mem.2 ⟨l, rfl⟩)), SmoothMorphisms.real_weighted_product_add, SmoothMorphisms.hermitian_pairing_swap_2 hH (eve_101 W a) (eve_101 W (exists_kernel_vector_or_bounded_multiplier l))]
        exact NormedSubspaces.hypersurface_bound_of_jacobian _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (FiniteMatrixSums_2.e2 _ _ _ (k _ _))
    refine ⟨γ, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := exists_injective_matrix_extension z
    beta_reduce
    rw [v a, dotProduct_smul, ← hγ, smul_eq_mul, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end CanonicalHeights_1.P
