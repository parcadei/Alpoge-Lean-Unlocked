import P.GaloisDimensionEq_M04669
import P.ExistsFiniteIterateRepresentatives_M08185
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem integral_matrix_span_bound_1 : integral_matrix_condition_16 := by
  intro cl scaled_det_eq_of_mem_span definable_of_prime_presentations co lo exterior_operator_local_estimate kl partial_derivative_relations rc pow_100 cusp_norm_bounds rel_index_eq_map_mul_ker L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a₀ hd ha₀
  obtain ⟨θ, hθ⟩ := kl Ω F X
  obtain ⟨-, -, -, -, -, -, par, -, -, mk⟩ := partial_derivative_relations L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, -⟩ := mk ∅
  obtain ⟨a, N, hI⟩ := rel_index_eq_map_mul_ker L Ω F t ht hg X b S M hM d D hd hD
  have le := fun i => hM.aev_100 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have mab_100 : ∀ q ∈ X.R 2 0, frame_valuation X 2 b.1 q ≤ 1 → SquareCornerBounds b.1 (translated_coordinate_estimate X a₀ q) (∑ x ∈ D, (M.sp x).2.exists_nonzero_coeff_expansion
      (monodromy_field_element M (M.sp x)) (-1) (M.cusp_norm_bounds X 2 q _ / (S.X _).D (monodromy_field_element M (M.sp x)) ^ (2 : ℤ) * M.red _ (a (exists_common_valuation_denominator M x)))) := by
    intro q hq h1
    rw [hθ d a₀ ha₀ ⟨q, hq⟩, ← hθ d a hI.lift, exterior_operator_local_estimate Ω F X d a D _ N hI.lift hI.evaluation_at_injective_places q hq]
    refine square_corner_bounds_sum_2 _ fun x hx => ?_
    obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses, -, curve_point_bound_of_auxiliary_bounds, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
    have wed_100 := (finite_places_bound hM definable_of_prime_presentations ht hg (by omega) hq 1).1 h1 (M.sp x).1
    have v1 := (par (M.sp x) 2 q).1.trans_le wed_100
    rw [← (par _ 2 q).2 wed_100, ← hM.reduce_prime_pow_mul _ _ _ v1 ((le _ _).trans curve_point_vanishing_of_fiber_hypotheses.le), c2, ← zpow_ofNat]
    refine curve_point_bound_of_auxiliary_bounds _ (hM.toCompatibleValuationReductions.valuation_mul_le_one_1 v1 ((le _ _).trans curve_point_vanishing_of_fiber_hypotheses.le)) (fun y hy e => ?_) _
    have r1 := ((co Ω F X y _ ((scaled_det_eq_of_mem_span.coord L Ω F t ht X b S M hM.pre (M.sp x)).1 y (Or.inl e)).2).2.2.2.2.2.2.2.2.1
      2 0 q).1 (by simpa using (mem_place_ring_iff cl).1 hq y)
    have r2 := (((lo Ω F X d a hI.lift).2 y _ (y.rec_101 cl.algebraic_extension_condition_3)).2.1
      (hI.evaluation_at_injective_places.2 y fun h => hy (hD.1 h hx e)) (exists_common_valuation_denominator M x)).1
      (y.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 ((hM.par _).1.1 y (Or.inl e)) (y.constant_regular_at_place cl.field_algebra_condition _))
    simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 r1 r2
  intro q hq
  refine ⟨?_, fun hf hS h1 => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.complex_differentiable_iff_antilinear_zero X 2 i q
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
    have e : frame_valuation X 2 b.1 q = b.1 c := by rw [(definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.1 2 (by omega) q hq, hi, ← hc]; rfl
    by_cases c0 : c = 0
    · obtain rfl : q = 0 := by simpa [c0, (scaled_det_eq_of_mem_span.vertex L Ω F t ht X b S M hM.pre i).2.2] using hc
      rw [show translated_coordinate_estimate X a₀ 0 = _ from hθ d a₀ ha₀ 0]
      simp
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := (mab_100 _ (Submodule.smul_mem _ c⁻¹ hq) ((finite_places_bound hM definable_of_prime_presentations ht hg (by omega) (Submodule.smul_mem _ _ hq) 1).2
      fun i => by
        rw [coordinate_functional_smul hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
        exact (finite_places_bound hM definable_of_prime_presentations ht hg (by omega) hq _).1 e.le i)).le
    have e2 := hθ d a₀ ha₀ (c⁻¹ • ⟨q, hq⟩)
    rw [Submodule.coe_smul, map_smul, ← hθ d a₀ ha₀, smul_eq_mul] at e2
    rwa [e2, map_mul, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← e] at this
  · have sp := (cusp_norm_bounds L Ω F t ht hg X b S M hM d a D N hI hf).1
    have sec := (((scaled_det_eq_of_mem_span.skel L S).2.2.2.2.2.1 2 0 _ (by simp)).1 (eventual_estimate_of_galois_measure M ▸
      ((definable_of_prime_presentations L Ω F t ht hg X b S M hM).2.2.2.2 2 0 (by simp)).1 q hq ((finite_places_bound hM definable_of_prime_presentations ht hg (by omega) hq 1).1 h1))).1
    choose T T1 adjoint_translation_formula using fun i => cl.finite_field_subset_condition_1 L _ (S.X i) (M.cusp_norm_bounds X 2 q i * derivation_component M a i)
    have := mab_100 q hq h1
    rw [Finset.sum_congr rfl (g := fun x => (S.X _).exists_residue_specialization (M.sp x).2 (M.cusp_norm_bounds X 2 q _ * derivation_component M a _)),
      ← Finset.sum_image (f := fun β : S.monodromy_comparison_condition => (S.X _).exists_residue_specialization β.2 (M.cusp_norm_bounds X 2 q _ * derivation_component M a _)) hD.1,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.sigma T)),
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_sigma] at this
    · simpa [adjoint_translation_formula, SquareCornerBounds] using this
    · exact fun β _ h => T1 _ _ (by simpa using h)
    · intro β _ h
      have h2 := (sp β).2
      have h3 := (mem_place_ring_iff cl).1 (sec β.1) β.2
      rw [if_neg h, if_neg (by simp [hS]), ← local_condition_shift_iff co (sp β).1] at h2
      refine cl.polynomial_algebra_condition_6 L _ _ _ _ (β.2.place_order_antitone (le_of_eq ?_) (β.2.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h3 h2))
      simp [(scaled_det_eq_of_mem_span.skel L S).2.1, hS]
      ring
    · intro x hx
      obtain ⟨-, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
      have z0 := (S.X _).deriv_ne_zero_of_order_one_1 cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 _ (sp (M.sp x)).1
      rw [(pow_100 L Ω F t ht hg X b S M hM d a _ hd hf hI.lift (hI.size _)).1 _ curve_point_vanishing_of_fiber_hypotheses.le, integer_ring_criterion_of_saturation,
        (co L _ (S.X _) _ _ (sp (M.sp x)).1).2.2.2.2.2.2.2.2.2, zpow_ofNat]
      congr 1
      field_simp

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
