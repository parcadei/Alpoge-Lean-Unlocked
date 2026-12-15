import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem local_coordinates_polynomial_valuation_bound.expansion_constant_mul (cl : Bou_101) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (P : Place_1 k F) (N : ℤ) : ∃ J : F →ₗ[k] k, ∀ f, J f = P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction N f := by
  obtain ⟨φ, hφ, -⟩ := cl.extension_algebra_condition_1 k F P P.exists_bounded_homogeneous_reduction (P.rec_101 cl.algebraic_extension_condition_3)
  have e : ∀ f, (φ f).coeff N = P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction N f := fun f => by
    have h : (Function.support fun i => P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, fun i hi => ?_⟩).isPWO
      by_contra h
      exact hi (if_pos (not_le.1 h))
    rw [hφ, Place_1.exists_dual_tangent_expansion, dif_pos h]
  refine ⟨⟨⟨fun f => (φ f).coeff N, fun f g => by simp⟩, fun c f => ?_⟩, e⟩
  simp only [RingHom.id_apply]
  rw [Algebra.smul_def, map_mul, φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]

theorem valued_extension_of_finite_support : valuation_frame_condition_1 := by
  intro cl hm hH hR blo_104 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n m r e hn he on hd
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  choose J hJ' using fun (β : S.monodromy_comparison_condition) (N : ℤ) => local_coordinates_polynomial_valuation_bound.expansion_constant_mul cl β.2 N
  have : Finite {p : S.monodromy_comparison_condition × ℕ // p.1 ∈ S.level_seven_fiber_relations ∧ p.2 ∈ Finset.Icc 1 (m p.1)} := by
    refine Set.Finite.subset (S.level_seven_fiber_relations ×ˢ Finset.range (S.level_seven_fiber_relations.sup m + 1)).finite_toSet fun p hp => ?_
    have h1 := Finset.le_sup (f := m) hp.1
    have h2 := (Finset.mem_Icc.1 hp.2).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, Finset.mem_range.2 (by omega)⟩)
  obtain ⟨φ, hφ, eva_108⟩ := hH L (∀ i, S.K i) {p : S.monodromy_comparison_condition × ℕ // p.1 ∈ S.level_seven_fiber_relations ∧ p.2 ∈ Finset.Icc 1 (m p.1)} r
    (fun l => M.cusp_norm_bounds X n (e l))
    (fun p => J p.1.1 p.1.2 ∘ₗ LinearMap.mulRight L (S.gen p.1.1 ^ n) ∘ₗ LinearMap.proj p.1.1.1) fun τ => by
      obtain ⟨y, hy, hc⟩ := blo_104 L S n m (fun β N => if h : _ then τ ⟨(β, N), h⟩ else 0) hd
      refine ⟨y, ?_, fun p => ?_⟩
      · obtain ⟨q, hq, h1, rfl⟩ := hm.exists_theta_mem_mul_with_smul_identity L Ω F t ht hg X b S M hM hB n hn y hy
        obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hq)
        choose x' hx' using fun l => res _ ((unit_norm_and_coeff_le on x l).trans h1)
        refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x', funext fun v => ?_⟩
        rw [((red n v).2.2.2.2 r e).2 x x' (fun l => ?_) hx', Finset.sum_apply]
        · rfl
        · exact (((red n v).2.2.2.1 (by omega)).2 _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)).trans (valuation_basis_eq_one on l).le
      · have := hc _ p.2.1 _ p.2.2
        rw [dif_pos p.2] at this
        exact (hJ' _ _ _).trans this
  refine ⟨φ, hφ, fun p => ⟨fun h0 => eva_108 p ?_, ?_⟩⟩
  · simp [h0]
  · by_contra h
    exact eva_108 p ((hJ' _ _ _).trans (if_pos (not_le.1 h)))

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
