import P.SectionLiftingOfInterpolation_M70741
import P.Core_M40904

namespace w_arith.IntermediateFieldIndependence_2.Variants_1

open Module uniform_ideal_estimate
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem is_unit_ratio_of_specializes : elimination_derivative_condition := number_field_local_condition_holds matrix_independence_condition_holds_2 (matrix_independence_of_group_action matrix_independence_condition_holds_2) matrix_independence_3

theorem exists_surjective_witt_lift : witt_vector_ring := witt_vector_from_coordinates matrix_independence_3 is_unit_ratio_of_specializes

theorem presentation_relations_force_vanishing : polynomial_direction_condition_2 := polynomial_direction_of_matrix_independence matrix_independence_3 is_unit_ratio_of_specializes exists_surjective_witt_lift (matrix_independence_condition_holds_1 matrix_independence_condition_holds_2 matrix_independence_3 number_field_uniformity_holds)

def flat_place_approximation : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ d (D₀ : Finset (Place_1 Ω F))
  (ρ : S.monodromy_comparison_condition → L), valuation_derivation_compatible b d → Flat L b d → (∀ β ∈ S.filtration_data_of_injective_cast, ∃ c, comparison_at_constant M β c ∧ SquareCornerBounds b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (Place_1 Ω F)) (N : ℕ) (σ : L), CompatibleReductionLift d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      derivation_place_condition a D (exists_common_valuation_denominator M) N ∧ ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        valued_family_condition b (frame_valuation X n b) q → ∃ τ, divisor_derivation_matrix_condition X n a D (exists_common_valuation_denominator M) N q τ ∧
          SquareCornerBounds b (4 * τ) ((integer_index_transform n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.filtration_data_of_injective_cast, ρ β)

def finite_submodule_approximation : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (1 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), independent_mod_submodule Ω e (C.X.R n 0) → independent_mod_submodule Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L)
    (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M → S.valuative_submodule_condition → ∃ ρ : ℚ, weighted_value_condition_1 b τ ρ ∧
      (ρ : ℝ) = 13 * eta_100 (compact_chart_density_gluing Ω (C.ν n b) e) - integer_index_transform n * eta_100 (compact_chart_density_gluing Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - integer_index_transform n) * M.lie_word_functional_of_graph_condition

theorem flat_place_approximation_of_coeff_lifts (cl : Bou_101) (ad : ValuationNormMeanHypotheses) (scaled_det_eq_of_mem_span : GaussSumFactorizationData) (definable_of_prime_presentations : DifferentialExactness) (rr : intermediate_valuation_condition_4) (affine_lie_morphism_of_torsion_fixed : finsupp_linear_condition) :
    flat_place_approximation := by
  have co := integral_matrix_condition_holds_1 cl
  have la := integral_matrix_bound cl
  have lo := integral_closure_condition_holds_1 cl co la
  have partial_derivative_relations := integral_matrix_condition_holds cl ad scaled_det_eq_of_mem_span definable_of_prime_presentations
  have rc := integral_matrix_valuation_estimate cl scaled_det_eq_of_mem_span definable_of_prime_presentations co partial_derivative_relations
  have pow_100 := finite_submodule_estimate_2 cl scaled_det_eq_of_mem_span definable_of_prime_presentations la partial_derivative_relations
  have cusp_norm_bounds := integral_matrix_finset_estimate cl scaled_det_eq_of_mem_span co lo partial_derivative_relations rc pow_100
  have rel_index_eq_map_mul_ker := integral_matrix_estimate cl co la lo partial_derivative_relations rc cusp_norm_bounds (integral_matrix_of_valuation_span ad) (integral_matrix_condition_holds_3 cl scaled_det_eq_of_mem_span definable_of_prime_presentations rr co la lo partial_derivative_relations rc)
  have definable_coordinate_bounds := integral_relation_of_finite_bounds cl definable_of_prime_presentations co lo partial_derivative_relations rc pow_100 cusp_norm_bounds
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := partial_derivative_relations L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := rel_index_eq_map_mul_ker L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := cusp_norm_bounds L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := finite_field_family_of_block_diagonal matrix_independence_condition_holds_2 matrix_independence_3 is_unit_ratio_of_specializes exists_surjective_witt_lift cl scaled_det_eq_of_mem_span co la presentation_relations_force_vanishing
    (integral_matrix_support_estimate (integral_matrix_estimate_3 cl co la lo)) (integral_matrix_submodule_bound cl scaled_det_eq_of_mem_span) S hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.evaluation_at_injective_places, fun n hn2 r q hq hon => ?_⟩
  have ex : ∃ (e : Place_1 Ω F → ℕ → F) (τ : Ω), (∀ x ∈ D, GeneratedDegreeBound X n x (exists_common_valuation_denominator M x) (e x) ∧ ∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (e x j) ≤ 1) ∧
      local_approximation_condition_2 X n a D (exists_common_valuation_denominator M) N e q τ ∧ (∀ y ∈ S.FilteredRationalSection n 0, ∃ q ∈ X.R n 0, frame_valuation X n b.1 q ≤ 1 ∧ M.cusp_norm_bounds X n q = y) ∧
      ((∀ x ∈ D, residue_sequence_condition_1 S n (M.sp x) (monodromy_field_element M) fun j => M.cusp_norm_bounds X n (e x j)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        residue_family_value S 1 (monodromy_field_element M) β (polynomial_family_relation_of_det_bound i) (M.cusp_norm_bounds X n (e x (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0) := by
    rcases hn2.eq_or_lt with rfl | h2
    · have io := section_lifting_of_interpolation cl scaled_det_eq_of_mem_span definable_of_prime_presentations co rc affine_lie_morphism_of_torsion_fixed L Ω F t ht hg X b S M hM
      choose! e he using fun x hx => (io x (hD.2.1 x hx)).2
      obtain ⟨τ, hτ⟩ := matrix_of_compatible_reduction_lift X cl co la lo ha.lift ha.evaluation_at_injective_places (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩, hτ, (io x (hD.2.1 x hx)).1,
        Or.inr ⟨rfl, fun x hx => (he x hx).2.2⟩⟩
    · choose! e he using fun x hx => integral_matrix_span_bound cl scaled_det_eq_of_mem_span definable_of_prime_presentations rr co partial_derivative_relations rc L Ω F t ht hg X b S M hM hB n h2 x (hD.2.1 x hx)
      obtain ⟨τ, hτ⟩ := (integral_matrix_normal_form_condition_holds cl co lo Ω F X n).2 d a D _ N e r q ha.lift ha.evaluation_at_injective_places (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨fun j => ⟨((he x hx).1 j).1, Or.inr ((he x hx).1 j).2⟩, (he x hx).2.1⟩, hτ,
        scaled_det_eq_of_mem_span.exists_theta_mem_mul_with_smul_identity L Ω F t ht hg X b S M hM hB n h2, Or.inl fun x hx => (he x hx).2.2⟩
  obtain ⟨e, τ, he, hτ, on, sp⟩ := ex
  obtain ⟨l, hl, hs⟩ := definable_coordinate_bounds L Ω F t ht hg X b S M hM d a D N ha hf n hn2 e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon he hτ
  have h2 := hσ n hn2 _ r _ l (span_of_differential_exactness definable_of_prime_presentations partial_derivative_relations L Ω F t ht hg X b S M hM n hn2 on r q hq hon) sp hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.filtration_data_of_injective_cast, ρ β = 2 * ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S (derivation_component M a) (monodromy_field_element M) β := by
    have : ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S (derivation_component M a) (monodromy_field_element M) (S.adj_100 β) = ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S (derivation_component M a) (monodromy_field_element M) β := by
      have mem : ∀ β ∈ S.filtration_data_of_injective_cast, S.adj_100 β ∈ S.filtration_data_of_injective_cast := fun β hβ => by
        simp only [FiniteFieldFamily.filtration_data_of_injective_cast, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.pointwise_refl_eq_1] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.adj_100 S.adj_100 mem mem (fun β _ => S.pointwise_refl_eq_1 β) (fun β _ => S.pointwise_refl_eq_1 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

theorem finite_bound_of_flat_place_approximation (cl : Bou_101) (ad : ValuationNormMeanHypotheses) (scaled_det_eq_of_mem_span : GaussSumFactorizationData) (bu : differential_exactness_valuation_condition) (evr_100 : finsupp_field_condition_1)
    (lt : flat_place_approximation) : finite_submodule_approximation := by
  have co := integral_matrix_condition_holds_1 cl
  have la := integral_matrix_bound cl
  have lo := integral_closure_condition_holds_1 cl co la
  have cartan_sum_bracket_generators := integral_matrix_normal_form_condition_holds cl co lo
  have cp := finite_matrix_bound_of_two_estimates cl co la (finite_bound_of_integral_matrix cl co lo)
    (finite_bound_of_integral_relations matrix_independence_condition_holds_2 matrix_independence_3 is_unit_ratio_of_specializes exists_surjective_witt_lift cl co la presentation_relations_force_vanishing (integral_matrix_estimate_3 cl co la lo))
  have norm_leading_coeff_mul_le := matrix_bound_of_finite_rank cl co finite_matrix_independence_2
  have al := integral_matrix_valuation_principle cl (integral_matrix_extension_principle cl ad)
  intro L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he lie_bracket_eq_zero_of_ne
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, h_le_6417, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F), independent_mod_submodule Ω e (C.X.R n 0) →
      ∃ τ, divisor_derivation_matrix_condition C.X n a₀ D₀ (fun P => P.exists_bounded_homogeneous_reduction) N₀ e τ := fun n hn r e he => by
    rcases hn.eq_or_lt with rfl | hn
    · choose p hp using fun P : Place_1 Ω F => exists_generated_degree_bound C.X cl co (P.rec_101 cl.algebraic_extension_condition_3)
      exact (matrix_of_compatible_reduction_lift C.X cl co la lo ha₀ hp₀ (fun P _ => hp P) he.2).imp fun τ hτ => ⟨p, fun P _ => hp P, hτ⟩
    choose p hp using fun P : Place_1 Ω F => (cartan_sum_bracket_generators Ω F C.X n).1 hg hn P _ (P.rec_101 cl.algebraic_extension_condition_3)
    obtain ⟨τ, hτ⟩ := (cartan_sum_bracket_generators Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ j => ⟨(hp P j).1, Or.inr (hp P j).2⟩, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 one_le_two r' e' lie_bracket_eq_zero_of_ne
  refine ⟨13 * τ - integer_index_transform n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, exh_100, log_height_rat_cast_le_1, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.filtration_data_of_injective_cast → M.sum_nat_abs_coeff_le β = ρ ∧ ∃ c, comparison_at_constant M β c ∧ SquareCornerBounds b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := log_height_rat_cast_le_1 c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [SquareCornerBounds] using h2⟩⟩
      have h3 := (scaled_det_eq_of_mem_span.coord L Ω F t ht C.X b S M hM.pre (S.adj_100 β)).2.2.1
      rw [← h1, ← hM.ext (S.adj_100 β).1, ← hc, map_mul, h3, mul_one, AnalyticLocalSection.sum_nat_abs_coeff_le]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, eva_108, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) exh_100
    (fun c => by simp [h_le_6417]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis eva_108
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.valuation_algebra_map_le_one (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, independent_mod_submodule Ω e (C.X.R n 0) →
      divisor_derivation_matrix_condition C.X n a₀ D₀ (fun P => P.exists_bounded_homogeneous_reduction) N₀ e τ → ∃ κ : ℚ, eta_100 (compact_chart_density_gluing Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + integer_index_transform n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.filtration_data_of_injective_cast, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := h_arg_13857.change (hn.eq_or_lt.elim (fun h => h ▸ (evr_100 L Ω F t ht hg C).1 b)
      fun h => (bu L Ω F t ht hg C n h).1.1 b : PeriodPairCorrespondence b.1 (C.ν n b) (C.X.R n 0)) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (norm_leading_coeff_mul_le Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := log_height_rat_cast_le_1 _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).log_derivative_eq_derivative_mul_inv_prod _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', ad_inclusion_eq⟩ := key 2 one_le_two r' e' τ' lie_bracket_eq_zero_of_ne hτ'
  refine ⟨13 * κ - integer_index_transform n * κ' + (13 * (n * (n - 1) / 2) - integer_index_transform n) * ((∑ β ∈ S.filtration_data_of_injective_cast, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ mul_106) (small (integer_index_transform n / 4) _ ad_inclusion_eq) using 2
    have : integer_index_transform 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [shifted_commutator_sandwich_eq_zero, k1', AnalyticLocalSection.lie_word_functional_of_graph_condition, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

theorem finsupp_condition_of_reduction (cl : Bou_101) (ad : ValuationNormMeanHypotheses) (scaled_det_eq_of_mem_span : GaussSumFactorizationData) (definable_of_prime_presentations : DifferentialExactness) (rr : intermediate_valuation_condition_4) (bu : differential_exactness_valuation_condition)
    (cont_diff_at_smul_fderiv_apply : exists_integral_projective_local_section) (mu : differential_exactness_valuation_condition_1) (affine_lie_morphism_of_torsion_fixed : finsupp_linear_condition) (evr_100 : finsupp_field_condition_1) : finite_support_field_condition := by
  intro L Ω F _ _ _ _ _ _ t ht hg C
  have m := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨sd, del, matrix_coordinate_polynomial_of_nondegenerate⟩ := mu L Ω F t ht hg C
  obtain ⟨a2, -, ⟨r', e', s2, ite_101, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) ite_101
  have a1 := evr_100 L Ω F t ht hg C
  have : Module.Finite Ω (Submodule.span Ω (C.X.R 1 0 : Set F)) := by
    rw [Submodule.span_eq]
    exact cl.field_algebra_condition_18 _ _ _
  obtain ⟨e, -, s1, ist_101⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (C.X.R 1 0 : Set F)
  replace s1 := s1.trans (Submodule.span_eq _)
  obtain ⟨v1, d1, -⟩ := dl.basis (C.ν 1) _ e (s1.symm ▸ a1) ist_101
  obtain ⟨τ, hτ⟩ := finite_bound_of_flat_place_approximation cl ad scaled_det_eq_of_mem_span bu evr_100 (flat_place_approximation_of_coeff_lifts cl ad scaled_det_eq_of_mem_span definable_of_prime_presentations rr affine_lie_morphism_of_torsion_fixed) L Ω F t ht hg C 1 le_rfl _ r' e e'
    ⟨ist_101, s1⟩ ⟨ite_101, s2⟩
  choose S M hM hB _ using cont_diff_at_smul_fderiv_apply L Ω F t ht hg C
  choose φ h1 h2 using fun b => hτ b (S b) (M b) (hM b) (hB b)
  obtain ⟨-, is_term_sum, mul_idempotent_both⟩ := integral_matrix_restriction_principle cl ad L Ω t ht τ φ h1
  have e1 : (13 : ℝ) • (fun b => eta_100 (compact_chart_density_gluing Ω (C.ν 1 b) e)) =
      (fun b => (φ b : ℝ)) + ((fun b => eta_100 (compact_chart_density_gluing Ω (C.ν 2 b) e')) + fun b : AbsoluteValueExtensionPoint L t => delta L C.X b.1) := by
    funext b
    simp [h2, del b _ _ (hM b) (hB b), integer_index_transform]
    ring
  have e2 := m.valuation_extension_condition_77.smul 13 _ v1
  rw [e1, m.valuation_extension_condition_77.add _ (_ + _) is_term_sum (m.map₂ (· + ·) _ _ (by simp) v2 sd), m.valuation_extension_condition_77.add _ _ v2 sd, mul_idempotent_both, ← d1, ← d2, s1,
    s2] at e2
  have spe_100 : weighted_subspace_height (C.ν 1) (C.X.R 1 0) = C.la := by
    rw [witt_homogeneous_certificate.la, witt_homogeneous_certificate.differential_anticommutes_with_action]
    linarith
  refine ⟨a1, spe_100, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · rw [matrix_coordinate_polynomial_of_nondegenerate n hn, spe_100, witt_homogeneous_certificate.mem_level_three_of_related]
    ring

end w_arith.IntermediateFieldIndependence_2.Variants_1
