import P.SiegelAnalyticHypotheses_M39151
import P.AdditionFormulaDerivatives_M78169
import P.ExistsHermitianQuadraticPotential_M66465
import P.WeierstrassDedekindValuationCondition_M00724
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.A
open Matrix Complex finite_scale_index Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (right_index_finset sym scalar_tower_polynomial_comparison matrix_analytic_on matrix_directional_derivative matrix_point_compatibility exists_integral_lift_of_integer lift_paired_indices weight_submonoid)
open is_admissible_matrix.holds_for_admissible_forms (projective_line_zero_count invariant_form_coordinates)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily IntegralMatrixAction)
variable {g : TranslatedThresholdFamily} {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]

def sum_mul_pow_eq_pow_mul_sum (R : IntegralMatrixAction g p) (R' : IntegralMatrixAction g q) : IntegralMatrixAction g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  K v := fromBlocks (R.K v) 0 0 (R'.K v)
  H v := fromBlocks (R.H v) 0 0 (R'.H v)
  ana_103 := ⟨matrix_analytic_on_block_diagonal R.ana_103.1 R'.ana_103.1, matrix_analytic_on_block_diagonal R.ana_103.2 R'.ana_103.2⟩
  pos v wed_100 := ⟨by
    have h1 := (R.pos v wed_100).1
    have h2 := (R'.pos v wed_100).1
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _),
    fun w => by rw [directional_derivative_block_diagonal, directional_derivative_block_diagonal, block_diagonal_mul_2, (R.pos v wed_100).2, (R'.pos v wed_100).2]⟩
  inv γ v wed_100 := by
    rw [← R.inv γ v wed_100, ← R'.inv γ v wed_100]
    simp [projective_line_zero_count, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  scaled_span_pow_mul_mem β h h' := by
    obtain ⟨C, c, h1⟩ := R.scaled_span_pow_mul_mem β h h'
    obtain ⟨C', c', h2⟩ := R'.scaled_span_pow_mul_mem β h h'
    refine ⟨|C| + |C'|, c + c', fun u hu => ?_⟩
    have k := holds_after_finite_extension.matrices_over_subring.one_le_integral_lift hu
    have com_109 : (0 : ℝ) ≤ exists_integral_lift_of_integer u := zero_le_one.trans k
    have shifted_commutator_sandwich_eq_zero : C * exists_integral_lift_of_integer u ^ c ≤ (|C| + |C'|) * exists_integral_lift_of_integer u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_right _ _)) (by positivity) (by positivity)
    have mul_106 : C' * exists_integral_lift_of_integer u ^ c' ≤ (|C| + |C'|) * exists_integral_lift_of_integer u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_left _ _)) (by positivity) (by positivity)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : |(0 : ℝ)| ≤ (|C| + |C'|) * exists_integral_lift_of_integer u ^ (c + c') := abs_zero.trans_le (by positivity)
    rw [inv_eq_left_inv ((block_diagonal_mul_2 (R.H (β u))⁻¹ _ (R'.H (β u))⁻¹ _).trans (by
      rw [nonsing_inv_mul _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit, nonsing_inv_mul _ (R'.pos _ (h' hu)).1.det_pos.ne'.isUnit,
        fromBlocks_one]))]
    rintro (i | i) (l | l)
    exacts [(h1 u hu i l).imp (·.trans shifted_commutator_sandwich_eq_zero) (·.trans shifted_commutator_sandwich_eq_zero), ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, (h2 u hu i l).imp (·.trans mul_106) (·.trans mul_106)]

def positive_matrix_family_data (ρ : holds_after_finite_extension.GermExpressionBound g →* Matrix p p ℤ) (φ : κ → holds_after_finite_extension.right_index_finset g) {s : Set (κ → ℂ)} (K H : (κ → ℂ) → Matrix p p ℝ)
    (m : ∀ v ∈ g.X, v ∘ φ ∈ s) (ana_103 : matrix_analytic_on ℝ K s ∧ matrix_analytic_on ℝ H s) (pos : ∀ v ∈ s, (H v).PosDef ∧ ∀ w, matrix_directional_derivative ℝ H v w = H v * matrix_directional_derivative ℝ K v (I • w))
    (inv : ∀ γ, ∀ v ∈ g.X, (projective_line_zero_count (ρ γ))ᵀ * H (holds_after_finite_extension.act_on_analytic_coordinates γ v ∘ φ) * projective_line_zero_count (ρ γ) = H (v ∘ φ))
    (scaled_span_pow_mul_mem : ∀ β, AnalyticOnNhd ℂ β matrix_point_compatibility → Set.MapsTo β matrix_point_compatibility s → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ matrix_point_compatibility, ∀ i j,
      |H (β u) i j| ≤ C * exists_integral_lift_of_integer u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * exists_integral_lift_of_integer u ^ c) : IntegralMatrixAction g p :=
  have a : ∀ {F : (κ → ℂ) → Matrix p p ℝ}, matrix_analytic_on ℝ F s → matrix_analytic_on ℝ (fun v => F (v ∘ φ)) g.X ∧
      ∀ v ∈ g.X, ∀ w, matrix_directional_derivative ℝ (fun v => F (v ∘ φ)) v w = matrix_directional_derivative ℝ F (v ∘ φ) (w ∘ φ) := fun h =>
    ⟨fun i j v wed_100 => AnalyticAt.comp (f := fun y : holds_after_finite_extension.invariant_forms_submodule g => y ∘ φ) (h i j _ (m v wed_100)) (((real_linear_combination φ).restrictScalars ℝ).analyticAt v),
      fun v wed_100 w => Matrix.ext fun i j => congrArg (· w)
        ((h i j _ (m v wed_100)).differentiableAt.hasFDerivAt.comp v ((real_linear_combination φ).restrictScalars ℝ).hasFDerivAt).fderiv⟩
  ⟨ρ, fun v => K (v ∘ φ), fun v => H (v ∘ φ), ⟨(a ana_103.1).1, (a ana_103.2).1⟩, fun v wed_100 => ⟨(pos _ (m v wed_100)).1, fun w => by
    rw [(a ana_103.1).2 v wed_100, (a ana_103.2).2 v wed_100, (pos _ (m v wed_100)).2]; rfl⟩, inv,
    fun β h h' => scaled_span_pow_mul_mem _ (fun u hu => (analytic_at_precomposition φ _).comp (h u hu)) fun u hu => m _ (h' hu)⟩

theorem representation_eq_blocks (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) {g r L M : ℕ} {B : PeriodDomainRepresentation g} (G : SignedConeAction B r L M) :
    ∃ R : IntegralMatrixAction G.exists_iterate_stable_prime_subset ((SiegelGeometry.power_series_order_ideal g ⊕ Fin B.D.n) ⊕ Unit), (∀ γ, R.ρ γ = fromBlocks (fromBlocks (is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
      (∀ v, R.K v = fromBlocks (fromBlocks (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting (G.field_range_le_of_ratios_generate v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.field_range_le_of_ratios_generate v).2)) 0 0 0) ∧
      ∀ γ, ∀ v ∈ G.exists_iterate_stable_prime_subset.X, R.K (holds_after_finite_extension.act_on_analytic_coordinates γ v) = projective_line_zero_count (R.ρ γ) * R.K v * projective_line_zero_count (R.ρ γ⁻¹) := by
  obtain ⟨π, hπ⟩ := exists_germ_action_hom a j g r L
  obtain ⟨a₂, ρ₂, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := exists_cone_parameters G.c M
  obtain ⟨R₂, r1, r2⟩ := holds_after_finite_extension.SymplecticAnalysis.finite_criterion_of_specialization SiegelGeometry.holds_for_admissible_forms.weierstrass_dedekind_valuation_condition x.exists_scalar_matrix B.D G.c M a₂ ρ₂ LocalConjugateCompatibility IsTerm h₁ h₂ compatible_lift_of_unit_eval
  obtain ⟨R₁, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := (j.wed_100 g).1
  let φ : right_index_finset g → holds_after_finite_extension.right_index_finset G.exists_iterate_stable_prime_subset := fun p => .inl (SiegelGeometry.holds_for_admissible_forms.exists_common_coordinate_indexing (Fin.castAdd r p.1.1) (Fin.castAdd r p.1.2))
  have e0 : ∀ v : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset, v ∘ φ = scalar_tower_polynomial_comparison (is_admissible_matrix.local_component_lifting (sym (v ∘ .inl))) := fun v => funext fun p => (SiegelGeometry.holds_for_admissible_forms.sym_apply_2 (v ∘ .inl) _ _).symm
  have e1 : ∀ v : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset, sym (v ∘ φ) = is_admissible_matrix.local_component_lifting (sym (v ∘ .inl)) := fun v =>
    (congrArg sym (e0 v)).trans (SiegelGeometry.holds_for_admissible_forms.sym_of_symmetric (congrArg is_admissible_matrix.local_component_lifting (SiegelGeometry.holds_for_admissible_forms.symmetrization_symmetric (v ∘ .inl))))
  have m : ∀ v ∈ G.exists_iterate_stable_prime_subset.X, v ∘ φ ∈ weight_submonoid g := fun v h => (congrArg (· ∈ SiegelGeometry.exi_130 g) (e1 v)).mpr h.1.2
  have e2 : ∀ γ, ∀ v ∈ G.exists_iterate_stable_prime_subset.X, holds_after_finite_extension.act_on_analytic_coordinates γ v ∘ φ = SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates (π γ.1) (v ∘ φ) := fun γ v h => by
    rw [e0, arithmetic_action_block_formula G γ h, SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates, SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates, e1]
    exact congrArg scalar_tower_polynomial_comparison ((hπ γ.1).2 _ h.1).2.2
  have spe_100 := fun γ v h => (congrArg (· ∘ Sum.inr) (arithmetic_action_block_formula G γ (v := v) h)).trans
    ((holds_after_finite_extension.act_on_analytic_coordinates_eq (g := ⟨_, _, _, _, a₂, ρ₂, LocalConjugateCompatibility, IsTerm, _, G.c.op.1, h₁, h₂⟩) γ.2 h.2).trans (compatible_lift_of_unit_eval.1 _ _).1).symm
  refine ⟨sum_mul_pow_eq_pow_mul_sum (sum_mul_pow_eq_pow_mul_sum (positive_matrix_family_data (R₁.ρ.comp (π.comp (.fst _ _))) φ lift_paired_indices invariant_form_coordinates m ⟨(j.tensor_valuation_bound g).2.1, fun i l =>
    (((SiegelGeometry.holds_for_admissible_forms.weierstrass_dedekind_valuation_condition ℝ _ _).1 _ _ _ _ _ (holds_after_finite_extension.matrices_over_subring.matrix_analytic_on_const _) (j.tensor_valuation_bound g).2.1).1 i l).neg⟩
    (fun v h => ⟨mul_vec_eq_zero_of_det_ne_zero v ▸ R₁.pos v h, fun w => by simpa only [s2, mul_vec_eq_zero_of_det_ne_zero] using R₁.aev_100 v h w⟩)
    (fun γ v h => by rw [e2 γ v h, ← mul_vec_eq_zero_of_det_ne_zero, ← mul_vec_eq_zero_of_det_ne_zero]; exact R₁.inv _ _ (m v h)) fun β h h' => ?_)
    (positive_matrix_family_data (R₂.ρ.comp (.snd _ _)) .inr R₂.K R₂.H (fun _ h => h.2) R₂.ana_103 R₂.pos
      (fun γ v h => by rw [spe_100 γ v h]; exact R₂.inv _ _ h.2) R₂.scaled_span_pow_mul_mem)) (holds_after_finite_extension.matrices_over_subring.triv _ _), fun γ => ?_, fun v => ?_, fun γ v h => ?_⟩
  · obtain ⟨C, hC⟩ := j.h_arg_8005 g β h h'
    refine ⟨C, 1, fun u hu => ?_⟩
    have b := (hC u hu).2
    rw [pow_one, inv_eq_right_inv (B := -(lift_paired_indices (β u) * J (Fin g) ℝ)) (by
      rw [invariant_form_coordinates, neg_mul_neg, mul_assoc, ← mul_assoc (lift_paired_indices _), show lift_paired_indices (β u) * lift_paired_indices (β u) = -1 from (j.derivation_coordinate_eq_sum g _ (h' hu)).2.1.1, neg_one_mul,
        mul_neg, J_squared, neg_neg]), invariant_form_coordinates, ← fromBlocks_toBlocks (lift_paired_indices (β u))]
    rintro (i | i) (l | l) <;> simp [J, fromBlocks_multiply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, b]
  · show fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1 = _
    rw [s1, r1, (hπ _).1]
    rfl
  · show fromBlocks (fromBlocks (SiegelGeometry.complex_of_rooted_direction_system (sym (v ∘ φ))) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 = _
    rw [e1, r2]
    rfl
  · show fromBlocks (fromBlocks (lift_paired_indices (holds_after_finite_extension.act_on_analytic_coordinates γ v ∘ φ)) 0 0 (R₂.K (holds_after_finite_extension.act_on_analytic_coordinates γ v ∘ .inr))) 0 0 0 = projective_line_zero_count (fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1) *
      fromBlocks (fromBlocks (lift_paired_indices (v ∘ φ)) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 * projective_line_zero_count (fromBlocks (fromBlocks (R₁.ρ (π γ.1⁻¹)) 0 0 (R₂.ρ γ.2⁻¹)) 0 0 1)
    have weighted_projectors_mul_inverse := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level γ.2.2
    rw [e2 γ v h, ((j.tensor_valuation_bound g).2.2 _).2 _ (m v h), arithmetic_action_block_formula G γ h, s1, s1, r1, r1, r2, r2, map_inv, Sum.elim_comp_inr,
      (G.c.bij.2 _ (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le weighted_projectors_mul_inverse (G.c.bij.1 _ h.2).1)).2.1, arithmeticAction_1, finite_scale_index.L.congruent_lift_transformation weighted_projectors_mul_inverse]
    simp only [projective_line_zero_count, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, block_diagonal_mul_2, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul]
    rfl

theorem siegel_bound_of_analytic_hypotheses (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) : block_diagonal_integral_action := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ G _ _ _ =>
  (representation_eq_blocks a x j G).imp fun _ h => ⟨h.1, h.2.1⟩⟩
end ArithmeticMatrix.A
