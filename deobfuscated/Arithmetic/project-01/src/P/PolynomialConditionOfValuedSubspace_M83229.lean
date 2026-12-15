import P.IsIntegralOfPrimeLocalTests_M62199
import P.FgAdjoinAndIsTranscendenceBasis_M29503

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem polynomial_condition_of_valued_subspace : AnalyticHypotheses → polynomial_bound_condition_3 → chart_representation_and_extension_laws → continuous_derivative_condition_3 → smooth_continuation_condition → analytic_derivative_condition_3 → ValuedSubspaceAxioms → analytic_section_hypothesis := by
  intro L D1 D2 number_field_extension_property _ NormContinuity_2 MeasureContinuity_1 n V _ _ _ G Z K
  obtain ⟨-, r2, add_le_mul_add_div, -⟩ := D2 n V G Z
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := number_field_extension_property n V G Z
  have hs : ∀ x : Z.M, is_regular_section (chartAt (E n) x) := fun x => ((D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds x)).1
  have cont_diff_at_smul_fderiv_apply : ∀ s, locally_smooth_in_sections (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have def_101 : ∀ a, locally_smooth_in_sections (G.section_operator_1 a) → K.ContinuousAutomorphismLift (K.frobenius_descent_of_stable a) a := fun a h => by
    obtain ⟨ε, e0, b⟩ := ContinuousDifferentiation.exists_finite_valuation_cover_2 (f := fun u : Z.M → V => isi_100 G Z fun x => a x (u x)) (g := isi_100 G Z) (fun _ _ => Real.sqrt_nonneg _) fun x₀ => by
      obtain ⟨A, m, s, k⟩ := local_compact_nhds (chart_target_mem_nhds (E n) x₀)
      obtain ⟨C, C0, hC⟩ := (NormContinuity_2 n V G Z).2 _ A (hs x₀) k s
      obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (f := G.section_operator_1 a (chartAt (E n) x₀)) fun y w =>
        (((t2 _ (hs x₀) y (s w)).1 a).1 h).continuousAt.continuousWithinAt
      refine ⟨C * (B * C), ?_⟩
      filter_upwards [chart_source_mem_nhds (E n) x₀, ((chartAt (E n) x₀).continuousAt (mem_chart_source _ x₀)).preimage_mem_nhds m] with x w v u
      have h1 := ((hC _ v).1 fun x => a x (u x)).2
      have h2 := ((hC _ v).1 u).1
      rw [(chartAt (E n) x₀).left_inv w] at h1 h2
      rw [((t2 _ (hs x₀) _ (s v)).1 a).2.1 u] at h1
      rw [mul_assoc, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ v) h2) C0.le)
    exact ContinuousDifferentiation.continuous_automorphism_lift_descent (ContinuousDifferentiation.mk (fun s => r2 _ (ContinuousDifferentiation.ev (fun c y => G.section_operator_1 a c y (G.rep (K.ι s) c y)) hs fun c w y m =>
      ⟨ContinuousDifferentiation.cont_diff_at_complex_linear_apply (((t2 c w y m).1 a).1 h) ((add_le_mul_add_div _ (cont_diff_at_smul_fderiv_apply s)).2 c w y m).1, ((t2 c w y m).1 a).2.1 _⟩)) fun s s' e => (MeasureContinuity_1 n V G Z K).2.1 s s' ε e0 fun x => by rw [e]; exact b _ x)
  have finite_sequence_average := integral_base_of_positive_level (fun _ => G.N) (by simp)
  have witt_pullback := integral_base_of_positive_level (fun x => G.L (Z.g x)) (by simp)
  have h_loc_2575 := integral_base_of_positive_level (fun x => G.Λ (Z.g x)) (by simp)
  have theta_conjugation_inverse_matrix : K.ContinuousAutomorphismLift K.P.N fun _ => G.N := def_101 _ finite_sequence_average
  have image_mem_target : K.ContinuousAutomorphismLift K.P.T fun x => G.T (Z.g x) := ContinuousDifferentiation.add theta_conjugation_inverse_matrix (ContinuousDifferentiation.smul I (ContinuousDifferentiation.fg_adjoin_and_is_transcendence_basis (def_101 _ witt_pullback) (def_101 _ h_loc_2575)))
  have h_loc_21055 : K.ContinuousAutomorphismLift K.P.σ fun x => G.σ (Z.g x) := ContinuousDifferentiation.extend_frame_evaluation image_mem_target
  refine ⟨def_101, fun X a h => ContinuousDifferentiation.lift_unique_of_jacobian (ContinuousDifferentiation.continuous_automorphism_lift_descent ⟨X, h⟩) h, fun u h => ?_, fun y m => ?_, h_loc_21055, image_mem_target, fun X a f => ContinuousDifferentiation.polynomial_intertwine_of_linear f, fun s s' => ?_, fun c s w y m => ?_⟩
  · rw [ProjectiveImageCriterion.gram_form_eq_quadratic_of_sum, dif_pos ((K.range u).2 h)]
    exact ((K.range u).2 h).choose_spec
  · induction m using Algebra.adjoin_induction with
    | mem y m =>
      rcases m with rfl | rfl | rfl
      exacts [⟨_, finite_sequence_average, theta_conjugation_inverse_matrix⟩, ⟨_, witt_pullback, def_101 _ witt_pullback⟩, ⟨_, h_loc_2575, def_101 _ h_loc_2575⟩]
    | algebraMap r => exact ⟨_, t1 _ (ContinuousDifferentiation.ev (fun _ _ => r • 1) hs fun c w y m => ⟨contDiffAt_const, by rw [ContinuousDifferentiation.residue_map_monomial_mul, (t2 c w y m).2.1]⟩), ContinuousDifferentiation.algebraic_relation_of_cofinite_specializations r⟩
    | add x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, evr_100, blm_100⟩ := v
      exact ⟨_, t1 _ (ContinuousDifferentiation.ev (fun c y => G.section_operator_1 a c y + G.section_operator_1 b c y) hs fun c w y m => ⟨(((t2 c w y m).1 a).1 a1).add (((t2 c w y m).1 b).1 evr_100), ContinuousDifferentiation.section_operator_add_left c y⟩), ContinuousDifferentiation.add a2 blm_100⟩
    | mul x y _ _ u v =>
      obtain ⟨a, a1, a2⟩ := u
      obtain ⟨b, evr_100, blm_100⟩ := v
      exact ⟨_, t1 _ (ContinuousDifferentiation.ev (fun c y => G.section_operator_1 a c y * G.section_operator_1 b c y) hs fun c w y m =>
        ⟨ContinuousDifferentiation.coeff_mul_sub_extremes_mem (((t2 c w y m).1 a).1 a1) (((t2 c w y m).1 b).1 evr_100), ((t2 c w y m).1 a).2.2 b⟩), ContinuousDifferentiation.mul a2 blm_100⟩
  · refine (K.inner s _).trans (congrArg _ (funext fun x => ?_))
    rw [h_loc_21055 s' x]
    exact congrArg (fun v => G.q (K.ι s x) v / _) (DFunLike.congr_fun ((L.A1 _ n (G.T (Z.g x))).2.2.1 (L.bounded_integral_relation_of_rational n V G _ (Z.pos x)).1).2.2.2.2.1 (K.ι s' x))
  · have w' := ((D1 n Z).1 c w).1
    have d : ∀ t, G.rep (K.ι (K.d t)) c y = G.deriv_adjoint_exponential (G.rep (K.ι t) c) y := fun t => by rw [K.d_eq, ((add_le_mul_add_div _ (cont_diff_at_smul_fderiv_apply t)).2 c w' y m).2]
    have e : ∀ t, ∀ z ∈ c.target, G.rep (K.ι (K.P.N t)) c z = G.N (G.rep (K.ι t) c z) := fun t z k => by
      rw [funext (theta_conjugation_inverse_matrix t), ((t2 c w' z k).1 fun _ => G.N).2.1, (matrix_submodule_bound_combined c w z k).2.2.1]
    refine ContinuousDifferentiation.mat_110 c s y (d s) ?_
    rw [e _ y m, d, d]
    exact ContinuousDifferentiation.faithful_killing_representation (fun j => ((L.assemble_complex_blocks n V G).2.2.2.2.2.2.1 j).imp id And.left) (((add_le_mul_add_div _ (cont_diff_at_smul_fderiv_apply s)).2 c w' y m).1.differentiableAt (by simp))
      (mem_of_superset (c.open_target.mem_nhds m) (e s))

end ProjectiveVarieties_1.centralizes_rational_vector
