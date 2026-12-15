import P.IsIntegralOfPrimeLocalTests_M62199
set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace number_field_extension_property
section
variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {y : B}
theorem cont_diff_at_fderiv {φ : B → B} (h : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := h.fderiv_right (le_of_eq rfl)
theorem cont_diff_at_transformed_operator {Γ : (B →L[ℝ] B) → V →L[ℂ] V} (hΓ : ContDiff ℝ ∞ Γ) {φ ψ : B → B} {R : B → V →L[ℂ] V} (h1 : ContDiffAt ℝ ∞ φ y) (h2 : ContDiffAt ℝ ∞ ψ (φ y))
    (h3 : ContDiffAt ℝ ∞ R (φ y)) : ContDiffAt ℝ ∞ (fun y => Γ (fderiv ℝ φ y) * R (φ y) * Γ (fderiv ℝ ψ (φ y))) y :=
  ((hΓ.contDiffAt.comp y (cont_diff_at_fderiv h1)).mul (h3.comp y h1)).mul (hΓ.contDiffAt.comp y ((cont_diff_at_fderiv h2).comp y h1))
variable {g : B → Matrix (Fin n) (Fin n) ℂ}
theorem cont_diff_at_matrix_pullback {A : B → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} (hA : ContDiffAt ℝ ∞ A y) (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun z => ((Matrix.of fun i j => A z (Pi.single j 1) i)ᵀ * g z * (Matrix.of fun i j => A z (Pi.single j 1) i).map (starRingEnd ℂ)) j k) y := by
  have e : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z (Pi.single j 1) i) y := fun i j => contDiffAt_pi.1 (hA.clm_apply contDiffAt_const) i
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun i _ => (e i j).mul (hg i l)).mul (conjCLE.contDiff.contDiffAt.comp y (e l k))
theorem smooth_det (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) : ContDiffAt ℝ ∞ (fun z => (g z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg _ _)
theorem is_term_finite_sum (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) (j k : Fin n) : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹ j k) y := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((smooth_det hg).inv p.det_pos.ne').mul (smooth_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hg a b
theorem cont_diff_at_const_smul (c : ℂ) {X : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ X y) : ContDiffAt ℝ ∞ (fun z => c • X z) y := h.const_smul c
theorem smooth_weighted_operator_sum {f : B → Fin n → Fin n → ℂ} (hf : ∀ j k, ContDiffAt ℝ ∞ (fun z => f z j k) y) (c : ℂ) (X : Fin n → Fin n → V →L[ℂ] V) :
    ContDiffAt ℝ ∞ (fun z => c • ∑ j, ∑ k, f z j k • X j k) y :=
  cont_diff_at_const_smul c (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hf j k).smul contDiffAt_const)
theorem cont_diff_at_sum_polynomial_aeval {T : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ T y) (s : Finset ℕ) (c : ℕ → ℂ) (p : ℕ → Polynomial ℂ) :
    ContDiffAt ℝ ∞ (fun z => ∑ k ∈ s, c k • Polynomial.aeval (T z) (p k)) y := by
  simp only [Polynomial.aeval_eq_sum_range]
  exact ContDiffAt.sum fun k _ => cont_diff_at_const_smul _ (ContDiffAt.sum fun i _ => cont_diff_at_const_smul _ (h.pow i))
theorem lie_102 {σ : Matrix (Fin n) (Fin n) ℂ → V →L[ℂ] V} (h : ∀ y : Fin n → Fin n → ℂ, (∀ j k, ContDiffAt ℝ ∞ (fun z : Fin n → Fin n → ℂ => Matrix.of z j k) y) →
    (Matrix.of y).PosDef → ContDiffAt ℝ ∞ (fun z => σ (Matrix.of z)) y) : ContinuousOn σ {g | g.PosDef} := fun g p =>
  (h g (fun j k => contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id j) k) p).continuousAt.continuousWithinAt
theorem eventually_of_chart_intersection {M : Type} [TopologicalSpace M] (c c' : OpenPartialHomeomorph M B) {x : M} (h : x ∈ c.source) (h' : x ∈ c'.source) {P : B → Prop}
    (p : ∀ x ∈ c.source ∩ c'.source, P (c x)) : ∀ᶠ y in 𝓝 (c x), P y := by
  filter_upwards [(c.isOpen_inter_preimage_symm c'.open_source).mem_nhds ⟨c.map_source h, by simpa [c.left_inv h] using h'⟩] with y m
  exact c.right_inv m.1 ▸ p _ ⟨c.map_target m.1, m.2⟩
theorem affine_relation_arithmetic_action {R : Type} [Monoid R] {a b X Y : R} (i : a * b = 1) (h : a * X = Y * a) : a * X * b = Y := by rw [h, mul_assoc, i, mul_one]
end

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (G : ExteriorOperatorData n V) {g : B → transform_compatible n} {y : B}
theorem smooth_matrix_components (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) :
    ContDiffAt ℝ ∞ (fun z => G.L (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.σ (g z)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => G.L (g z)) y := smooth_weighted_operator_sum (f := fun z j k => g z j k) hg I fun j k => G.a j * G.b k
  have h2 : ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y := smooth_weighted_operator_sum (f := fun z j k => (g z)⁻¹ k j) (fun j k => is_term_finite_sum hg p k j) (-I) fun j k => G.b' k * G.a' j
  have h3 : ContDiffAt ℝ ∞ (fun z => G.T (g z)) y := contDiffAt_const.add (cont_diff_at_const_smul I (h1.sub h2))
  exact ⟨h1, h2, cont_diff_at_sum_polynomial_aeval h3 (Finset.range (n + 1)) (fun k => (-1) ^ k) fun k => Lagrange.basis (Finset.range (n + 1)) (prime_ideal_extension_step n) k⟩
end number_field_extension_property
open number_field_extension_property

theorem effective_discriminant_condition : AnalyticHypotheses → polynomial_bound_condition_3 → local_section_transform_pullback_1 → continuous_derivative_condition_3 := by
  intro l d1 d3 n V _ _ _ G Z
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := d1 n Z
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, -, -, determinant_bounds_of_local_subgroups⟩ := l.G2 n V G
  obtain ⟨-, -, -, scaled_product_le_scaled_sq, h_loc_18960, linear_approximation_filter, -⟩ := l.assemble_complex_blocks n V G
  have ist_101 : ∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ y ∈ c.target, G.Γ (toP c y) * G.Γ (section_linearization c y) = 1 := fun c s y m => by rw [← g2, (curve_point_vanishing_of_fiber_hypotheses c s y m).2.1, g1]
  have ite_101 : ∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ y ∈ c.target, G.Γ (section_linearization c y) * G.Γ (toP c y) = 1 := fun c s y m => by rw [← g2, (curve_point_vanishing_of_fiber_hypotheses c s y m).1, g1]
  have homogeneous_relations_change_basis : ∀ (a : Z.M → V →L[ℂ] V) (c : AnalyticLocalSection n Z.M), is_regular_section c → ∀ y ∈ c.target, (∃ c', is_regular_section c' ∧ c.symm y ∈ c'.source ∧ ContDiffAt ℝ ∞ (G.section_operator_1 a c') (c' (c.symm y))) →
      ContDiffAt ℝ ∞ (G.section_operator_1 a c) y := by
    rintro a c s y m ⟨c', s', m', h⟩
    have h1 := (integer_ring_criterion_of_saturation c c' s s' _ ⟨c.map_target m, m'⟩).1
    have e := eventually_of_chart_intersection c c' (c.map_target m) m' (P := fun y => G.section_operator_1 a c y =
        G.Γ (fderiv ℝ (c' ∘ c.symm) y) * G.section_operator_1 a c' ((c' ∘ c.symm) y) * G.Γ (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) y))) fun x k => by
      simp only [Function.comp_apply, ExteriorOperatorData.section_operator_1, c.left_inv k.1, c'.left_inv k.2, (integer_ring_criterion_of_saturation c c' s s' x k).2.2.1, (integer_ring_criterion_of_saturation c' c s' s x k.symm).2.2.2.1, g2, mul_assoc, trdeg_of_independent_coordinate_polynomials]
    rw [c.right_inv m] at h1 e
    exact (cont_diff_at_transformed_operator lift_compatibility_of_intertwining h1 (integer_ring_criterion_of_saturation c' c s' s _ ⟨m', c.map_target m⟩).1 h).congr_of_eventuallyEq e
  have loc : ∀ a : Z.M → V →L[ℂ] V, (∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.section_operator_1 a c) y) → locally_smooth_in_sections (G.section_operator_1 a) := fun a h x =>
    ⟨_, Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, eventually_of_mem (chart_target_mem_nhds _ x) (h _ (Z.integral_of_derivation_valuation_bounds x))⟩
  have eval_inclusion_eq_comp_map : ∀ (a : Z.M → V →L[ℂ] V) (F : AnalyticLocalSection n Z.M → E n → V →L[ℂ] V), (∀ c, differentiable_chart_transitions c → ∀ y ∈ c.target, G.section_operator_1 a c y = F c y ∧ ContDiffAt ℝ ∞ (F c) y) →
      locally_smooth_in_sections (G.section_operator_1 a) := fun a F h => loc a fun c s y m => (h c s y m).2.congr_of_eventuallyEq (eventually_of_mem (c.open_target.mem_nhds m) fun z k => (h c s z k).1)
  have exists_residue_hom : ∀ c : AnalyticLocalSection n Z.M, is_regular_section c → ∀ y ∈ c.target, G.section_operator_1 (fun _ => G.h) c y = G.h := fun c s y m => affine_relation_arithmetic_action (ist_101 c s y m) (by
    rw [linear_approximation_filter, mul_sub, sub_mul, (scaled_product_le_scaled_sq (toP c y) (.id ℝ _) (.id ℝ _) rfl).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  have height_degree_bound_3 : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, G.section_operator_1 (fun _ => G.N) c y = G.N := fun c s y m => affine_relation_arithmetic_action (ist_101 c (c1 c s).1 y m) (by
    rw [h_loc_18960, mul_smul_comm, smul_mul_assoc, (scaled_product_le_scaled_sq (toP c y) (coordinate_relation_set n) (coordinate_relation_set n) (ContinuousLinearMap.ext fun w => (((c1 c s).2 y m).1 w).symm)).1])
  have saturated_iff_complex := fun (c : AnalyticLocalSection n Z.M) (s : differentiable_chart_transitions c) y (m : y ∈ c.target) =>
    (l.level_subgroup n V G _ (Z.pos (c.symm y))).2.2.2.2.2.2.2 (toP c y) ((c1 c s).2 y m).1 (curve_point_vanishing_of_fiber_hypotheses c (c1 c s).1 y m).2.2.ne'
  have product_coordinate_model_of_automorphic_norm : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, ∀ j k, ContDiffAt ℝ ∞ (fun z => local_section_transform_3 Z.g c z j k) y := fun c s y m j k => by
    obtain ⟨c', θ, s', m', p⟩ := Z.wedge_derivative_formula (c.symm y)
    have h1 := (integer_ring_criterion_of_saturation c c' (c1 c s).1 (c1 c' s').1 _ ⟨c.map_target m, m'⟩).1
    have e := eventually_of_chart_intersection c c' (c.map_target m) m' (P := fun y => local_section_transform_3 Z.g c y j k = pull (fderiv ℝ (c' ∘ c.symm) y) (local_section_transform_3 Z.g c' ((c' ∘ c.symm) y)) j k) fun x q => by
      rw [Function.comp_apply, c.left_inv q.1, (d3 n Z c c' x s s' q.1 q.2).2.2.2]
      rfl
    rw [c.right_inv m] at h1 e
    have h2 := ((l.E8 n V G).1 _ θ _ p).self_of_nhds.1
    exact (cont_diff_at_matrix_pullback (g := fun z => local_section_transform_3 Z.g c' ((c' ∘ c.symm) z)) (cont_diff_at_fderiv h1) (fun a b => ContDiffAt.comp (g := fun z => local_section_transform_3 Z.g c' z a b) y (h2 a b) h1) j k).congr_of_eventuallyEq e
  have real_linear_combination : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, G.section_operator_1 (fun x => G.L (Z.g x)) c y = G.L (local_section_transform_3 Z.g c y) ∧ G.section_operator_1 (fun x => G.Λ (Z.g x)) c y = G.Λ (local_section_transform_3 Z.g c y) ∧
      G.section_operator_1 (fun x => G.σ (Z.g x)) c y = G.σ (local_section_transform_3 Z.g c y) := fun c s y m =>
    ⟨affine_relation_arithmetic_action (ist_101 c (c1 c s).1 y m) (saturated_iff_complex c s y m).2.2.1, affine_relation_arithmetic_action (ist_101 c (c1 c s).1 y m) (saturated_iff_complex c s y m).2.2.2.1, affine_relation_arithmetic_action (ist_101 c (c1 c s).1 y m) (saturated_iff_complex c s y m).2.2.2.2⟩
  have h_loc_15320 := fun (c : AnalyticLocalSection n Z.M) (s : differentiable_chart_transitions c) y (m : y ∈ c.target) => smooth_matrix_components G (g := local_section_transform_3 Z.g c) (product_coordinate_model_of_automorphic_norm c s y m) (saturated_iff_complex c s y m).1
  refine ⟨fun a h => loc a fun c s y m => homogeneous_relations_change_basis a c (c1 c s).1 y m (h _), fun c s y m => ⟨fun a => ⟨fun h => homogeneous_relations_change_basis a c s y m ?_, fun u => ?_, fun a' => ?_⟩,
    affine_relation_arithmetic_action (ist_101 c s y m) ((mul_one _).trans (one_mul _).symm), exists_residue_hom c s y m, fun η => affine_relation_arithmetic_action (ist_101 c s y m) (G.gamma_intertwines _ _)⟩, fun c s y m => ?_, ?_, lie_102 fun y h p => (smooth_matrix_components G h p).2.2⟩
  · obtain ⟨c', s', m', h'⟩ := h (c.symm y)
    exact ⟨c', (c1 c' s').1, m', h'.self_of_nhds⟩
  · have e : G.Γ (section_linearization c y) (G.Γ (toP c y) (u (c.symm y))) = u (c.symm y) := DFunLike.congr_fun (ite_101 c s y m) _
    change G.Γ (toP c y) (a (c.symm y) (u (c.symm y))) = G.Γ (toP c y) (a (c.symm y) (G.Γ (section_linearization c y) (G.Γ (toP c y) (u (c.symm y)))))
    rw [e]
  · simp only [ExteriorOperatorData.section_operator_1, Pi.mul_apply, mul_assoc]
    rw [← mul_assoc (G.Γ (section_linearization c y)), ite_101 c s y m, one_mul]
  · have i := ist_101 c (c1 c s).1 y m
    have lin := ((c1 c s).2 y m).1
    have t := (curve_point_vanishing_of_fiber_hypotheses c (c1 c s).1 y m).1
    refine ⟨(saturated_iff_complex c s y m).1, product_coordinate_model_of_automorphic_norm c s y m, height_degree_bound_3 c s y m, (real_linear_combination c s y m).1, (real_linear_combination c s y m).2.1, (real_linear_combination c s y m).2.2, fun μ => ?_, fun w => affine_relation_arithmetic_action i ?_, fun Ω => ?_⟩
    · have := (scaled_product_le_scaled_sq (toP c y) (μ (c.symm y)) (local_linear_field μ c y) (by rw [local_linear_field, ← ContinuousLinearMap.comp_assoc, t, ContinuousLinearMap.id_comp])).2 lin
      exact ⟨affine_relation_arithmetic_action i this.1, affine_relation_arithmetic_action i this.2⟩
    · have e : toP c y (local_section_map w c y) = w (c.symm y) := DFunLike.congr_fun t _
      have := (determinant_bounds_of_local_subgroups _ lin).2.2.1 (local_section_map w c y)
      rwa [e] at this
    · change G.Γ (toP c y) (Ω (c.symm y) • G.top) = _
      rw [map_smul, (determinant_bounds_of_local_subgroups _ lin).1, smul_smul, mul_comm]
      rfl
  · simp only [List.forall_mem_cons]
    exact ⟨eval_inclusion_eq_comp_map _ (fun _ _ => G.N) fun c s y m => ⟨height_degree_bound_3 c s y m, contDiffAt_const⟩, eval_inclusion_eq_comp_map _ (fun _ _ => G.h) fun c s y m => ⟨exists_residue_hom c (c1 c s).1 y m, contDiffAt_const⟩,
      eval_inclusion_eq_comp_map _ (fun c y => G.L (local_section_transform_3 Z.g c y)) fun c s y m => ⟨(real_linear_combination c s y m).1, (h_loc_15320 c s y m).1⟩, eval_inclusion_eq_comp_map _ (fun c y => G.Λ (local_section_transform_3 Z.g c y)) fun c s y m => ⟨(real_linear_combination c s y m).2.1, (h_loc_15320 c s y m).2.1⟩,
      eval_inclusion_eq_comp_map _ (fun c y => G.σ (local_section_transform_3 Z.g c y)) fun c s y m => ⟨(real_linear_combination c s y m).2.2, (h_loc_15320 c s y m).2.2⟩, fun _ h => absurd h List.not_mem_nil⟩
end ProjectiveVarieties_1.centralizes_rational_vector
