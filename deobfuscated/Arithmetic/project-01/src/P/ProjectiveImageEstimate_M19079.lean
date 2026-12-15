import P.ExistsBoundedAnnihilatorOfAeval_M68100
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector
open rational_valuation_subring

theorem projective_image_estimate (H : ExtendedDifferentialHypotheses) (adjoint_translation_formula : differentiable_continuity_condition_3) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z) {r : ℕ} {b : Fin r → Completion K.S}
    (hb : K.P.IntegralDifferentialBasis b) {μ : Z.M → E n →L[ℝ] E n} {Ω : Z.M → ℂ} (h_mem_2487 : NonvanishingThetaIndex (n := n) Ω) (h0 : ∀ x, Ω x ≠ 0)
    (hm : completion_tuple b (K.translated_coordinate_estimate μ) *ᵥ co b (K.top Ω) = 0)
    (loc : ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, ResidueBasisLifts μ c W x ∧ local_matrix_coordinate_condition (local_section_transform_3 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, exists_simple_lie_algebra_realization k φ y = ∑ j, W y j * local_section_transform_3 Z.g c y j k) :
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, differentiable_chart_transitions c → x ∈ c.source → ResidueBasisLifts μ c (local_section_map w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, exists_simple_lie_algebra_realization k (f ∘ c.symm) (c x) = ∑ j, local_section_map w c (c x) j * local_section_transform_3 Z.g c (c x) j k := by
  have translated_coordinate_estimate : continuous_linear_family_condition_1 μ := fun x => let ⟨c, W, _, _, l, _⟩ := loc x; ⟨c, W, l⟩
  obtain ⟨ac, -, cm, -⟩ := H.K1 n V G Z K μ translated_coordinate_estimate
  obtain ⟨h_arg_4790, -, evaluate_at, -⟩ := H.DifferentiableMaps_2 n V G Z K Ω h_mem_2487
  obtain ⟨-, -, image_mem_of_dual_frames, -, -, -, -, mem_iff_mul_vec_eq, -, mem_span_variables_of_constant_coeff_zero, -⟩ := H.number_field_dedekind_domain_condition_1 K.S K.P ((H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1 r b hb
  obtain ⟨operator_relations_of_anticommutation, -, -, -, -, -, -, -, -, -, signed_prime_index, lin, -⟩ := H.assemble_complex_blocks n V G
  obtain ⟨-, -, -, h_lt_1216, h_arg_6184, h_arg_13253, h_arg_2149, -⟩ := H.coordinate_algebra_intermediate_integrality n V G
  have exists_uniform_adjoint_residual_bound := fun w => (operator_relations_of_anticommutation 0 w).2.2.2
  generalize K.top Ω = t at h_arg_4790 evaluate_at hm
  have h_loc_22256 : ∀ x, K.ι t x = Ω x • G.top := congrFun h_arg_4790
  have nb : ∀ {c : AnalyticLocalSection n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} hx =>
    c.open_target.mem_nhds (c.map_source hx)
  have bounded_relation_complexity_of_section_coordinate : ∀ {c : AnalyticLocalSection n Z.M}, differentiable_chart_transitions c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι (K.translated_coordinate_estimate μ t)) c y = G.translated_coordinate_estimate (local_linear_field μ c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [rep_section_operator K H hc hy _ (ac t), (((H.number_field_extension_property n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.1 μ).1]
  have ty1 : ∀ x, thi_100 n 1 (G.N - G.h) (K.ι (K.translated_coordinate_estimate μ t) x) = K.ι (K.translated_coordinate_estimate μ t) x ∧
      thi_100 n 1 (G.N + G.h) (K.ι (K.translated_coordinate_estimate μ t) x) = K.ι (K.translated_coordinate_estimate μ t) x := fun x => by
    have : K.ι (K.translated_coordinate_estimate μ t) x = Ω x • G.translated_coordinate_estimate (μ x) G.top := (ac t x).trans (by rw [h_loc_22256]; exact map_smul _ _ _)
    rw [this, map_smul, map_smul, (h_arg_2149 _).1, (h_arg_2149 _).2.1]
    exact ⟨rfl, rfl⟩
  have projective_image_valuation : ∀ x, ∃ (c : AnalyticLocalSection n Z.M) (f : E n → V), differentiable_chart_transitions c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.extend_finsupp_equiv f y = G.rep (K.ι (K.translated_coordinate_estimate μ t)) c y := fun x => by
    obtain ⟨c, W, hc, hx, ev⟩ := translated_coordinate_estimate x
    refine ⟨c, fun z => G.exists_uniform_adjoint_residual_bound (W z) (G.rep (K.ι t) c z), hc, hx, ?_⟩
    filter_upwards [ev, nb hx] with y ⟨sigma_mem_subring, scale_by_seven_fifths⟩ hy
    refine ⟨smooth_adjoint_apply G exists_uniform_adjoint_residual_bound sigma_mem_subring (cont_diff_at_smul_fderiv_apply K H hc hy t), fun j => ?_, ?_⟩
    · rw [rep_top_eq_smul K H hc hy h_arg_4790, map_smul, map_smul, (h_arg_13253 _ j).2, smul_zero]
    · rw [derivative_translated_representation K H hc hy evaluate_at sigma_mem_subring, bounded_relation_complexity_of_section_coordinate hc hy, exists_translate_same_section_operator G scale_by_seven_fifths]
  obtain ⟨s, residue_fiber_transform, bs, ty⟩ := adjoint_translation_formula n V G Z K 1 (K.translated_coordinate_estimate μ t)
    ((mem_iff_mul_vec_eq _).2.2.1 (((mem_span_variables_of_constant_coeff_zero _ (.tail _ (.tail _ (.head _)))).2.2 _ t cm evaluate_at).trans hm)) ty1 projective_image_valuation
  have ex : ∀ x, ∃ w : E n, K.ι s x = G.exists_uniform_adjoint_residual_bound w (K.ι t x) := fun x => by
    refine ⟨(Ω x)⁻¹ • fun j => G.q G.top (G.a j (K.ι s x)), (h_arg_6184 _ (ty x).1 (ty x).2).trans ?_⟩
    rw [h_loc_22256, map_smul, adjoint_smul_2 G exists_uniform_adjoint_residual_bound]
    exact (smul_inv_smul₀ (h0 x) _).symm
  choose w hw using ex
  have derivation_residue_set : ∀ {c : AnalyticLocalSection n Z.M}, differentiable_chart_transitions c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι s) c y = G.exists_uniform_adjoint_residual_bound (local_section_map w c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [rep_section_operator K H hc hy (fun x => G.exists_uniform_adjoint_residual_bound (w x)) hw, ((H.number_field_extension_property n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.1 w]
  have ope_100 : ∀ {c : AnalyticLocalSection n Z.M}, differentiable_chart_transitions c → ∀ {y}, y ∈ c.target → ContDiffAt ℝ ∞ (local_section_map w c) y := fun {c} hc {y} hy =>
    contDiffAt_pi.2 fun j => exists_nonzero_coeff_expansion K H hc hy h_arg_4790 h0 (G.a j) s fun z hz => by
      rw [derivation_residue_set hc hz, rep_top_eq_smul K H hc hz h_arg_4790, map_smul, map_smul, (h_arg_13253 _ j).1, smul_comm]
  have localize_at_element : ∀ {c : AnalyticLocalSection n Z.M}, differentiable_chart_transitions c → ∀ {y}, y ∈ c.target →
      dist_le_of_approximates_linear (local_linear_field μ c y) = dist_le_of_approximates_linear (fderiv ℝ (local_section_map w c) y) := fun {c} hc {y} hy => by
    have e : G.translated_coordinate_estimate (local_linear_field μ c y) (G.rep (K.ι t) c y) = G.translated_coordinate_estimate (fderiv ℝ (local_section_map w c) y) (G.rep (K.ι t) c y) := by
      rw [← derivative_translated_representation K H hc hy evaluate_at (ope_100 hc hy), ← bounded_relation_complexity_of_section_coordinate hc hy, ← bs, ← rep_equiv_apply K H hc hy]
      exact local_submodule_congr_eventually_eq G (Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => derivation_residue_set hc hz)
    rw [rep_top_eq_smul K H hc hy h_arg_4790, map_smul, map_smul] at e
    have e' := (Ne.isUnit (local_section_value_ne_zero H hc hy h0)).smul_left_cancel.1 e
    have := (h_arg_2149 (local_linear_field μ c y - fderiv ℝ (local_section_map w c) y)).2.2 (by rw [translated_coordinates_sub]; exact sub_eq_zero.2 e')
    rwa [linear_approximation_sub, sub_eq_zero] at this
  have galois_integral_label : K.ContinuousAutomorphismLift K.P.L fun x => G.L (Z.g x) :=
    (H.ContinuousDifferentiation n V G Z K).1 _ ((H.number_field_extension_property n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  have ι2 : ∀ x, K.ι (I • K.P.L s) x = ∑ k, (∑ j, w x j * Z.g x j k) • G.b k (Ω x • G.top) := fun x => by
    rw [map_smul, ← weighted_adjoint_sum_eq_basis_sum G H.coordinate_algebra_intermediate_integrality, ← h_loc_22256, ← hw]
    exact congrArg (I • ·) (galois_integral_label s x)
  have r2 : ∀ {c : AnalyticLocalSection n Z.M}, differentiable_chart_transitions c → ∀ {y}, y ∈ c.target → G.rep (K.ι (I • K.P.L s)) c y =
      ∑ k, (∑ j, local_section_map w c y j * local_section_transform_3 Z.g c y j k) • G.b k (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    have e : G.rep (K.ι (I • K.P.L s)) c y = I • G.rep (K.ι (K.P.L s)) c y := by
      rw [map_smul]
      exact map_smul (G.Γ _) I _
    rw [e, rep_section_operator K H hc hy _ (galois_integral_label s), ((H.number_field_extension_property n V G Z).2.2.1 c hc y hy).2.2.2.1, derivation_residue_set hc hy, rep_top_eq_smul K H hc hy h_arg_4790, weighted_adjoint_sum_eq_basis_sum G H.coordinate_algebra_intermediate_integrality]
  have H2 : ((I • K.P.L s : K.S) : Completion K.S) ∈ K.P.completion_submoduleᗮ := by
    rw [Completion.coe_smul]
    refine Submodule.smul_mem _ _ ((mem_iff_mul_vec_eq _).2.2.1 ?_)
    have := (image_mem_of_dual_frames K.P.L (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))).2 s
    rw [(mem_iff_mul_vec_eq _).2.2.2 residue_fiber_transform, mulVec_zero] at this
    simpa using this
  have stable_field_bound : ∀ x, ∃ (c : AnalyticLocalSection n Z.M) (f : E n → V), differentiable_chart_transitions c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.extend_finsupp_equiv f y = G.rep (K.ι (I • K.P.L s)) c y := fun x => by
    obtain ⟨c, W, θ, φ, ⟨hc, hx, ev⟩, pt, h_loc_15386⟩ := loc x
    unfold local_matrix_coordinate_condition at pt
    refine ⟨c, fun z => (φ z - ∑ j, θ z j * (W z - local_section_map w c z) j) • G.rep (K.ι t) c z, hc, hx, ?_⟩
    filter_upwards [ev, nb hx, pt, h_loc_15386] with y ⟨sigma_mem_subring, scale_by_seven_fifths⟩ hy ⟨h_loc_2333, h_arg_5911⟩ ⟨h_mem_2181, h_loc_15064⟩
    have exists_injective_matrix_extension : ContDiffAt ℝ ∞ (fun z => W z - local_section_map w c z) y := sigma_mem_subring.sub (ope_100 hc hy)
    have du : DifferentiableAt ℂ (fun z => W z - local_section_map w c z) y := by
      refine ((H.E8 n V G).2.2 _ y (exists_injective_matrix_extension.differentiableAt (by simp))).1.2 ?_
      have : fderiv ℝ (fun z => W z - local_section_map w c z) y = fderiv ℝ W y - fderiv ℝ (local_section_map w c) y :=
        ((sigma_mem_subring.differentiableAt (by simp)).hasFDerivAt.sub ((ope_100 hc hy).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [this, linear_approximation_sub, ← scale_by_seven_fifths, ← localize_at_element hc hy, sub_self]
    have h_loc_3817 : ContDiffAt ℝ ∞ (fun z => φ z - ∑ j, θ z j * (W z - local_section_map w c z) j) y :=
      h_mem_2181.sub (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h_loc_2333 j).mul (contDiffAt_pi.1 exists_injective_matrix_extension j))
    refine ⟨h_loc_3817.smul (cont_diff_at_smul_fderiv_apply K H hc hy t), fun j => ?_, (representation_derivative_basis_sum K H hc hy evaluate_at h_loc_3817).trans ?_⟩
    · rw [rep_top_eq_smul K H hc hy h_arg_4790, map_smul, map_smul, (signed_prime_index j).2, smul_zero, smul_zero]
    rw [r2 hc hy]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    refine (derivative_sub_sum_mul (h_mem_2181.differentiableAt (by simp)) (h_loc_2333.differentiableAt (by simp)) du k).trans ?_
    rw [h_loc_15064, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h_arg_5911 j k).1, Pi.sub_apply]
    ring
  obtain ⟨s₂, -, bs₂, ty₂⟩ := adjoint_translation_formula n V G Z K 0 _ H2 (fun x => by rw [ι2]; exact frame_matrix_linear_combination G H.A1 H.assemble_complex_blocks H.coordinate_algebra_intermediate_integrality _ _) stable_field_bound
  have ex : ∀ x, ∃ a : ℂ, K.ι s₂ x = a • K.ι t x := fun x => by
    obtain ⟨a, ha⟩ := lin _ fun j => ⟨(h_lt_1216 _).1 (ty₂ x).2 j, (ty₂ x).1 j⟩
    exact ⟨a * (Ω x)⁻¹, by rw [ha, h_loc_22256, mul_smul, inv_smul_smul₀ (h0 x)]⟩
  choose f hf using ex
  have cusp_norm_bounds : ∀ c : AnalyticLocalSection n Z.M, G.rep (K.ι s₂) c = fun z => (f ∘ c.symm) z • G.rep (K.ι t) c z := fun c => funext fun z => by
    unfold ExteriorOperatorData.rep
    rw [hf, map_smul]
    rfl
  refine ⟨w, f, fun c x hc hx => ?_⟩
  have hy := c.map_source hx
  have sf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := exists_nonzero_coeff_expansion K H hc hy h_arg_4790 h0 1 s₂ fun z _ => congrFun (cusp_norm_bounds c) z
  refine ⟨⟨hc, hx, (nb hx).mono fun y hy => ⟨ope_100 hc hy, localize_at_element hc hy⟩⟩, sf, fun k => ?_⟩
  have e := rep_equiv_apply K H hc hy s₂
  rw [cusp_norm_bounds, representation_derivative_basis_sum K H hc hy evaluate_at sf, bs₂, r2 hc hy, rep_top_eq_smul K H hc hy h_arg_4790] at e
  exact algebraic_independent_of_adjoin_eq_top G H.assemble_complex_blocks (u := fun k => exists_simple_lie_algebra_realization k (f ∘ c.symm) (c x)) (v := fun k => ∑ j, local_section_map w c (c x) j * local_section_transform_3 Z.g c (c x) j k)
    (local_section_value_ne_zero H hc hy h0) e k

theorem finite_differential_measure : ExtendedDifferentialHypotheses → differentiable_continuity_condition_3 → differential_continuity_condition_11 := fun H adjoint_translation_formula _ _ _ _ _ _ _ K _ _ hb _ _ h_mem_2487 h0 hm loc =>
  projective_image_estimate H adjoint_translation_formula K hb h_mem_2487 h0 (by rw [hm, zero_mulVec]) loc

end ProjectiveVarieties_1.centralizes_rational_vector
