import P.FieldRangeLeOfRatiosGenerate_M36557
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.ContinuousMatrix_1
open Matrix holds_after_finite_extension holds_after_finite_extension.NaturalScalarFamilyCondition holds_after_finite_extension.AnalyticContinuation_1 W

theorem dimension_eq_cone_rank (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) : differential_anticommutes_with_action D = c.N := by
  let R := real_coordinate_map D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ
  have inj : Function.Injective R := fun v w e => c.op.2.2.2.1 (by
    rw [← (exists_positive_component_lift (complex_structure_basis_mul_vec c v)).2, ← (exists_positive_component_lift (complex_structure_basis_mul_vec c w)).2]
    exact congrArg _ e)
  have weierstrass_invariants_and_torsion_mem : LinearMap.range R = Lie.pp D.L D.y₀ := le_antisymm (by rintro _ ⟨v, rfl⟩; exact (exists_positive_component_lift (complex_structure_basis_mul_vec c v)).1) fun b hb => by
    obtain ⟨w, hw⟩ := AnalyticContinuation_1.is_unit_of_specialized_block_matrix c hc ce (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ b)
    exact ⟨w, by show real_coordinate_map _ (c.B *ᵥ w) = b; rw [hw, negative_eigenvector_fixed_by_projection (hermitian_vector_neg_eigenvalue hb), Lie.hermitian_pairing_eq_twice_norm_sq, real_part_complex_decomposition]⟩
  have := LinearMap.finrank_range_of_inj inj
  rw [weierstrass_invariants_and_torsion_mem, (hc _ D.L D.y₀ D.mem).2.2.2.2.1, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact Nat.eq_of_mul_eq_mul_left two_pos this

theorem valuation_criterion_of_auxiliary_hypotheses (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_36) : unit_valuation_locus_realization := by
  intro D
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have hN := dimension_eq_cone_rank hc ce c
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  refine ⟨⟨fun i => c.B *ᵥ Pi.basisFun ℂ _ (i.cast hN), ((Pi.basisFun ℂ _).linearIndependent.comp _ (Fin.cast_injective hN)).map'
    c.B.mulVecLin (LinearMap.ker_eq_bot.2 c.op.2.2.2.1), fun i => negative_eigenvector_fixed_by_projection (complex_structure_basis_mul_vec c _)⟩, inj, fun β hβ => ?_⟩
  choose w hw using fun i => AnalyticContinuation_1.is_unit_of_specialized_block_matrix c hc ce (β i)
  have h_mem_113 : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ i, v i • β i := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, hβ.2]
  let T := (LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' e =>
    hβ.1.fintypeLinearCombination_injective (((h_mem_113 v).symm.trans (congrArg _ e)).trans (h_mem_113 v'))) (by simp [hN])).toContinuousLinearEquiv
  have h_loc_21047 : ∀ v, c.B *ᵥ T v = ∑ i, v i • β i := h_mem_113
  have e1 : ∀ v, T v ∈ c.Ω → D.co D.y₀ (c.pt (T v)) = ∑ i, v i • β i := fun v wed_100 => by
    rw [← (c.bij.2 _ (c.bij.1 _ wed_100).1).2.2, (c.bij.1 _ wed_100).2, h_loc_21047]
  have hO : characteristic_locus D β = T ⁻¹' c.Ω := Set.ext fun v => ⟨fun ⟨y, hy, e⟩ => by
    rw [Set.mem_preimage, ← c.op.2.2.2.1 ((c.bij.2 y hy).2.2.trans (e.trans (h_loc_21047 v).symm))]
    exact (c.bij.2 y hy).1, fun wed_100 => ⟨_, (c.bij.1 _ wed_100).1, e1 v wed_100⟩⟩
  rw [hO]
  refine ⟨c.op.1.preimage T.continuous, c.op.2.1.linear_preimage (T.toLinearMap.restrictScalars ℝ),
    T.antilipschitz.isBounded_preimage c.op.2.2.1, (c.ana_103.1.continuousOn.comp T.continuous.continuousOn fun _ h => h).congr
      fun v wed_100 => ?_, fun y => T.symm (c.cd y), T.symm.continuous.comp_continuousOn c.ana_103.2, fun y hy => ?_⟩
  · rw [field_range_le_of_ratios_generate, ← e1 v wed_100]
    exact inj.leftInvOn_invFunOn (c.bij.1 _ wed_100).1
  · rw [← h_loc_21047, T.apply_symm_apply, (c.bij.2 y hy).2.2]

end finite_scale_index.polynomial_differential_condition_15.ContinuousMatrix_1
