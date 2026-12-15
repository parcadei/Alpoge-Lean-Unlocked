import P.UniformBoundOfProjectiveGenerators_M44600

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
open SmoothHypersurfaces_1.centralizes_rational_vector

theorem degree_of_chain_completeness : ExtendedDifferentialHypotheses → continuous_measure_hypothesis_1 → product_measure_condition → analytic_comparison_condition → interval_filtration_condition → analytic_domain_condition_2 := by
  intro h option_equiv_left_rename_some ol am matrix_map_mul_1 n V _ _ _ G
  obtain ⟨C, hC⟩ := ol n V G
  refine ⟨max C 1, le_max_right _ _, fun Z X K ψ F r b l a hψ hb hl => ?_⟩
  obtain ⟨ht, coefficient_linear_map_3, hc, -⟩ := option_equiv_left_rename_some n V G Z X ψ F hψ
  obtain ⟨hk, hd⟩ := am n Z X ψ F hψ
  haveI := K.compact_chart_density_gluing.1
  have hu : Continuous fun q : ℝ × Z.M => ‖F q.2‖ ^ 2 / (X.g (ψ q.2)).det.re *
      ((pull (map_prod_det ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re) :=
    (hc.comp continuous_snd).mul hd
  have h1 := (RecursiveMeasure.uniform_bound_of_projective_generators K.μ hu).const_mul (C * (((n : ℝ) * a) ^ 2) ^ l.length)
  have h2 : exists_bounded_radical_certificate (K.exists_multiple_of_eigenvalue_mem b (l.map Prod.fst) fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det) ≤
      C * (((n : ℝ) * a) ^ 2) ^ l.length * ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (map_prod_det ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    refine ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have e0 : 0 < ε := hε
    obtain ⟨⟨K'⟩, hK⟩ := h.finite_witnesses_for_derivation_defect_drop n V G (Z.chain_of_injective_reindexing _ (hk ε e0))
    obtain ⟨-, b', hb'⟩ := hK K'
    obtain ⟨r1, r2⟩ := matrix_map_mul_1 n V G Z K _ (hk ε e0) K'
    have s1 := r2 r _ b b' (l.map Prod.fst) _ hb hb' ht fun μ hμ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hμ
      obtain ⟨⟨-, w, hw⟩, h3, -⟩ := hl q hq
      refine ⟨fun x => ?_, h3⟩
      obtain ⟨c, c', W, W', h4, -⟩ := hw x
      exact ⟨c, W, h4⟩
    have s2 := hC (Z.chain_of_injective_reindexing _ (hk ε e0)) X K' ψ F hψ (fun z w => by
      show transformation_factor (X.g (ψ z)) (map_prod_det (Z := Z) ψ z w) ≤ transformation_factor (pull (map_prod_det (Z := Z) ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) w
      rw [RecursiveMeasure.quadratic_form_add_smul_1, (((h.period_function_space n).1 _ (coefficient_linear_map_3 z)).2.2.2.2.2 _).2.1]
      exact le_add_of_nonneg_right (mul_nonneg e0.le (RecursiveMeasure.quadratic_form_nonneg (Z.pos z).posSemidef w))) _ b' hb' l a
      fun q hq => ⟨(hl q hq).1, (hl q hq).2.2⟩
    refine s1.trans ?_
    rw [← r1 _ hc]
    refine le_trans (le_of_eq ?_) s2
    unfold ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem
    rw [List.map_map]
    rfl
  obtain ⟨-, t1, -, t2, matrix_submodule_bound_combined⟩ := h.DifferentiableMaps_2 n V G Z K _ ht
  obtain ⟨-, -, -, -, -, -, -, m1, -, -, dot_product_singleton_words⟩ := h.number_field_dedekind_domain_condition_1 K.S K.P ((h.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1 r b hb
  have h3 : exists_bounded_radical_certificate (K.exists_multiple_of_eigenvalue_mem b [] fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det) = ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (map_prod_det ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    unfold ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec, (m1 _).2.1 (dot_product_singleton_words _ t1 t2), Completion.norm_coe, matrix_submodule_bound_combined]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨a1, -, -, -, -, a2⟩ := (h.period_function_space n).1 _ (coefficient_linear_map_3 x)
    have a3 := ((h.period_function_space n).2.1 _ (X.pos (ψ x))).1.ne'
    have le_one_sub_inv_mul := ((h.period_function_space n).2.1 _ (Z.pos x)).1.ne'
    show ‖F x * (exists_section_derivative_matrix (map_prod_det ψ x)).det‖ ^ 2 / (Z.g x).det.re = ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (map_prod_det ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re)
    rw [Complex.ofReal_zero, zero_smul, add_zero, (a2 _).2.2.1, Complex.re_ofReal_mul, a1, norm_mul]
    field_simp
  rw [← h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_)
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end ProjectiveVarieties_1.centralizes_rational_vector
