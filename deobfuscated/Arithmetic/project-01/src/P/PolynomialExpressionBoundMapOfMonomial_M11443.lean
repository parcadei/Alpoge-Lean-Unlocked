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
import P.PeriodMatrixCompatibility_M53693
import P.SubstitutionReindex_M10951
import P.ExistsAlgEquivOfFixedValues_M19504
import P.ExistsFinitePointwiseStabilizerWitness_M16361

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K F M M' : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e}
  {j' : V (Fin g') →+ BoundedCoefficientFamily B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {π' : auxiliary_index_type (Fin g') →+ PairedCoreHypotheses.TranslatedThresholdFamily B}

theorem TorsionUniformization_1.polynomial_expression_bound_map_of_monomials (h : TorsionUniformization_1 A X π) (h' : TorsionUniformization_1 B Y π') {φ : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily B} (k : CommutingLefschetzData φ) :
    ∃ ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g'), period_matrix_compatibility X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.ana_103
  obtain ⟨j', ⟨rfl, h_loc_10991, ⟨k', -⟩, U', t', u', N', hu', is_compatible_lie_extension, hj'⟩, hπ'⟩ := h'.ana_103
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, blo_104⟩ := ThetaLevelHypotheses.abelian_variety_embedding_compatibility k ⟨U, t, fun σ => finite_geometric_result _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => finite_geometric_result _ _ _ _ _ σ _ hu'⟩
  replace blo_104 := blo_104 e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := h_loc_10991.exists_continuous_linear_equiv_uniformization
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ eve_101 X.Ω (chain_of_injective_reindexing a))) = WittCoordinateLift.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit is_compatible_lie_extension), Matrix.one_mul, ← mulVec_mulVec, ← blo_104, ← hj, ← hπ]
    exact maximal_valuation_difference.ext_map_witt_lift k rfl rfl _
  choose f hf using fun a => show ∃ b, chain_of_injective_reindexing b = P.symm (T *ᵥ eve_101 X.Ω (chain_of_injective_reindexing a)) by
    obtain ⟨n, n0, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    refine exists_preimage_of_multiple_mem (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => IntegralPolynomials_4.chain_reindex_injective ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => point_map_injective B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.exists_continuous_linear_equiv_uniformization
    simp only [reindex_add_1, hf, ← hP₀, map_add, mulVec_add]
  · change eve_101 _ (chain_of_injective_reindexing (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = WittCoordinateLift.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem algebraic_of_adjoin_empty {φ : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily B} (k : CommutingLefschetzData φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := dedekind_field_geometry K A
  obtain ⟨b⟩ := dedekind_field_geometry F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K Alg_100))
  obtain ⟨v, wed_100⟩ := b.exp (e.comp (algebraMap F Alg_100))
  obtain ⟨J, blo_104⟩ := ThetaLevelHypotheses.abelian_variety_embedding_compatibility k a b
  replace blo_104 := blo_104 e _ _ rfl rfl u v hu wed_100
  have d := (submodule_topology_property _ _ _ _ _ _ wed_100).1
  have l := ThetaLevelHypotheses.linear_map_of_spanning_kernel (submodule_topology_property _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := exists_lift_of_torsion (field_condition_of_nat_condition is_dependent_over_set.encard_ge_of_short_vector) rfl m₀.ne' q
      rw [mulVecLin_apply, ← blo_104, ← hP, maximal_valuation_difference.ext_map_witt_lift, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, point_map_injective A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => point_map_injective B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (WittCoordinateLift.map A e rfl P)
  rw [← maximal_valuation_difference.ext_map_witt_lift k rfl rfl, ← hx, blo_104, ← mulVecLin_apply, l]
  simp

end finite_place_sum.ControlledFiberMap

end
