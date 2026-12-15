import P.EmbeddingWeightHypotheses_M35156
import P.LinearFactorPowDvdOfWeightGap_M69060
import P.TrdegOfIndependentCoordinatePolynomial_M92900
import P.DirectionalDerivativeComp_M95539
import P.NaturalScalarFamilyCondition_M31695

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.A
open Matrix Complex finite_scale_index Filter Topology Metric MvPolynomial PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift power_series_order_ideal)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset sym scalar_tower_polynomial_comparison matrix_analytic_on matrix_directional_derivative)
open is_admissible_matrix.holds_for_admissible_forms (commutator_eq_pairing_smul)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily cone_transform_condition)

structure SiegelAnalyticHypotheses : Prop where
  (derivation_coordinate_eq_sum : SiegelGeometry.holds_for_admissible_forms.complex_sequence_estimate) (analytic_criterion : SiegelGeometry.holds_for_admissible_forms.analytic_coordinate_action_laws) (tensor_valuation_bound : SiegelGeometry.holds_for_admissible_forms.continuous_derivative_bound_3) (wed_100 : is_admissible_matrix.holds_for_admissible_forms.arithmetic_valuation_hypothesis_3) (h_arg_8005 : is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_52) (coefficient_power_mem_range : analytic_on_complex_ball.eventually_exists_automorphic_matrix)

section
variable {a b : Type} [Fintype a] [Fintype b]
def real_linear_combination (φ : a → b) : (b → ℂ) →L[ℂ] a → ℂ := ContinuousLinearMap.pi fun i => .proj (φ i)
theorem analytic_at_precomposition (φ : a → b) (v : b → ℂ) : AnalyticAt ℂ (fun y : b → ℂ => y ∘ φ) v := (real_linear_combination φ).analyticAt v
theorem analytic_at_comp_reindex {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) : AnalyticAt ℂ (fun y => f (y ∘ φ)) v := AnalyticAt.comp (f := fun y : b → ℂ => y ∘ φ) h (analytic_at_precomposition φ v)
theorem analytic_at_sum_elim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → a → ℂ} {f' : E → b → ℂ} {v : E}
    (h : AnalyticAt ℂ f v) (h' : AnalyticAt ℂ f' v) : AnalyticAt ℂ (fun y => Sum.elim (f y) (f' y)) v :=
  AnalyticAt.pi fun p => p.rec (analyticAt_pi_iff.1 h) (analyticAt_pi_iff.1 h')
theorem fderiv_precomp_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) (w : b → ℂ) : fderiv ℂ (fun y => f (y ∘ φ)) v w = fderiv ℂ f (v ∘ φ) (w ∘ φ) :=
  congrArg (· w) (h.differentiableAt.hasFDerivAt.comp v (real_linear_combination φ).hasFDerivAt).fderiv
end

section
variable {𝕜 : Type} [RCLike 𝕜] {E p q : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E → Matrix p p 𝕜} {A' : E → Matrix q q 𝕜}
theorem directional_derivative_block_diagonal (v w : E) : matrix_directional_derivative 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) v w = fromBlocks (matrix_directional_derivative 𝕜 A v w) 0 0 (matrix_directional_derivative 𝕜 A' v w) := by
  ext (i | i) (k | k) <;> simp [matrix_directional_derivative]
theorem matrix_analytic_on_block_diagonal {s : Set E} (h : matrix_analytic_on 𝕜 A s) (h' : matrix_analytic_on 𝕜 A' s) : matrix_analytic_on 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) s := by
  rintro (i | i) (k | k)
  exacts [h i k, analyticOnNhd_const, analyticOnNhd_const, h' i k]
end
theorem one_sub_block_diagonal {p q R : Type} [DecidableEq p] [DecidableEq q] [Ring R] (A : Matrix p p R) (A' : Matrix q q R) :
    1 - fromBlocks A 0 0 A' = fromBlocks (1 - A) 0 0 (1 - A') := by
  ext (i | i) (k | k) <;> simp [one_apply]
theorem block_diagonal_mul_2 {p q R : Type} [Fintype p] [Fintype q] [Ring R] (A B : Matrix p p R) (A' B' : Matrix q q R) :
    fromBlocks A 0 0 A' * fromBlocks B 0 0 B' = fromBlocks (A * B) 0 0 (A' * B') := by simp [fromBlocks_multiply]
theorem inverse_block_diagonal {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {A : Matrix p p ℂ} {A' : Matrix q q ℂ} (h : (fromBlocks A 0 0 A').det ≠ 0) :
    (fromBlocks A 0 0 A')⁻¹ = fromBlocks A⁻¹ 0 0 A'⁻¹ := by
  rw [det_fromBlocks_zero₂₁, mul_ne_zero_iff] at h
  exact inv_eq_left_inv (by rw [block_diagonal_mul_2, nonsing_inv_mul _ h.1.isUnit, nonsing_inv_mul _ h.2.isUnit, fromBlocks_one])

theorem exists_germ_action_hom (a : EmbeddingWeightHypotheses) (j : SiegelAnalyticHypotheses) (g r L : ℕ) : ∃ π : is_admissible_matrix.iterated_ratio_analytic_criterion g r L →* SiegelGeometry.GermExpressionBound g, ∀ γ, (π γ).1 = is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1.1 ∧ ∀ v ∈ commutator_eq_pairing_smul g r,
    (SiegelGeometry.den γ.1.1 (sym v)).det ≠ 0 ∧ SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1 v ∈ commutator_eq_pairing_smul g r ∧
      is_admissible_matrix.local_component_lifting (sym (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1 v)) = SiegelGeometry.arithmeticAction_1 (π γ).1 (is_admissible_matrix.local_component_lifting (sym v)) := by
  have dot_product_singleton_words := a.l.group_field_condition g r
  have ad_cube_apply_eq_ad_apply := a.l.continuous_group_condition g r
  have exists_square_decomposition_of_quartic := a.G.f.matrix_nondegenerate
  have ex : ∀ γ : is_admissible_matrix.iterated_ratio_analytic_criterion g r L, ∃ (γ₀ : SiegelGeometry.GermExpressionBound g) (b : is_admissible_matrix.is_projective_tensor_power g r ℚ) (c : is_admissible_matrix.IteratedIdealBounds r ℚ), γ₀.1 = is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1.1 ∧ c.IsSymm ∧
      SiegelGeometry.exists_derivation_over_algebraic_extension γ.1.1 = is_admissible_matrix.rel_index_bound_and_finite_cover (SiegelGeometry.exists_derivation_over_algebraic_extension γ₀.1) b c := fun γ => by
    obtain ⟨h1, γ₀, -, -, h2, -⟩ := dot_product_singleton_words.2.2.1 γ.1 (is_admissible_matrix.germ_computable_of_mem a.l γ.2)
    obtain ⟨α, h3, b, c, h4, h5⟩ := ((dot_product_singleton_words.1 ℚ).1 _).1 h1
    refine ⟨γ₀, b, c, h2, h4, h5.trans ?_⟩
    rw [h2, show SiegelGeometry.exists_derivation_over_algebraic_extension (is_admissible_matrix.algebraic_descent_of_valuation_tests γ.1.1) = is_admissible_matrix.algebraic_descent_of_valuation_tests (SiegelGeometry.exists_derivation_over_algebraic_extension γ.1.1) from rfl, h5, ((dot_product_singleton_words.1 ℚ).2.2 α h3 b c).1]
  choose π b c e1 e2 spe_100 using ex
  have sp := fun γ : SiegelGeometry.GermExpressionBound g => ((exists_square_decomposition_of_quartic g).2.1 γ).1
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_),
    fun γ => ⟨e1 γ, fun v wed_100 => ?_⟩⟩
  · have := congrArg is_admissible_matrix.algebraic_descent_of_valuation_tests ((spe_100 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) (spe_100 γ) (spe_100 δ)).trans (((dot_product_singleton_words.1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
    rw [((dot_product_singleton_words.1 ℚ).2.2 _ (sp _) _ _).1, ((dot_product_singleton_words.1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1] at this
    exact this.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  · have d : (SiegelGeometry.den γ.1.1 (sym v)).det ≠ 0 := by
      rw [ad_cube_apply_eq_ad_apply.2.2.1 _ (is_admissible_matrix.germ_computable_of_mem a.l γ.2), ← e1]
      exact (((exists_square_decomposition_of_quartic g).2.1 _).2 _ wed_100.2).1
    obtain ⟨a0, a1, -⟩ := ad_cube_apply_eq_ad_apply.1 _ wed_100
    have a2 := (ad_cube_apply_eq_ad_apply.2.1 (is_admissible_matrix.local_component_lifting _) wed_100.2 (is_admissible_matrix.elliptic_quotient_parameter (sym v)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← spe_100] at a2
    obtain ⟨evr_100, blm_100, -⟩ := ad_cube_apply_eq_ad_apply.2.1 _ (((exists_square_decomposition_of_quartic g).2.2.2 _ (sp (π γ))).2 (is_admissible_matrix.local_component_lifting _) wed_100.2).1
      (SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension (π γ).1) * is_admissible_matrix.elliptic_quotient_parameter (sym v) + is_admissible_matrix.exists_positive_trace_ratio (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        (((a.l.scalar_field_condition g r).1 ℝ 0 0 0 0 0 (is_admissible_matrix.exists_positive_trace_ratio (b γ)) (SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension (π γ).1) * is_admissible_matrix.elliptic_quotient_parameter (sym v)) 0 0).2.2.2.1.smul
          (2 : ℝ)⁻¹)).map ofReal))
    refine ⟨d, ?_⟩
    rw [commutator_eq_pairing_smul, Set.mem_setOf, ((j.analytic_criterion _ _).2 _ d).2.1, (exists_square_decomposition_of_quartic _).1, a2, (exists_square_decomposition_of_quartic g).1]
    exact ⟨evr_100, blm_100⟩

open finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition in
theorem exists_cone_parameters {D : IsHypersurfacePresentation} (c : holds_after_finite_extension.HomogeneousConePresentation D) (M : ℕ) : ∃ a ρ LocalConjugateCompatibility IsTerm, cone_transform_condition c M a ρ LocalConjugateCompatibility IsTerm ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
    AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ IsTerm * LocalConjugateCompatibility = 1 ∧ D.exi_101 D.y₀ * D.exi_101 D.y₀ = D.exi_101 D.y₀ := by
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : complex_coordinate_condition D.n P := c.B.map C *ᵥ MvPolynomial.X
  let e : complex_coordinate_condition D.n P → transform_compatible D.n P := fun Z => 1 + ad D.L P Z + (C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (eval v).mapMatrix (e Z) = D.e2 fun i => eval v (Z i) := fun v Z => by
    have a : (eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, IsHypersurfacePresentation.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (eval v) _ (Q p q)).trans
      (congrArg (· * eval v (Q p q)) (eval_C _)))
  have int_109 : ∀ v i, eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v => (he v Z).trans (congrArg _ (_root_.funext (int_109 v)))
  have e2 : ∀ v, (eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (_root_.funext fun i => (map_neg _ _).trans (congrArg _ (int_109 v i))))
  refine ⟨fun γ v => c.cd (arithmeticAction_1 γ.1 (c.pt v)), (Units.coeHom _).comp (D.norm_kronecker_eq_mul M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, annihilator_idempotent D.mem⟩
  · exact (congrArg c.cd (congrFun Sym_100.determinant_product_equations.one_matrix_action _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (matrix_action_mem_of_maps_le (admissible_of_mem_level γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.integral_of_derivation_valuation_bounds _ (admissible_of_mem_level γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (Sym_100.determinant_product_equations.matrix_mul_action_eq_comp_apply _ _) _)
  · have : (eval v).mapMatrix (e (-Z) * e Z) = (eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact e_neg_mul_of_eigenvector D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact complex_structure_negative_projection D.mem _)
    exact congrFun (congrFun this p) q

theorem valuation_condition_of_height_and_analytic (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) : number_field_valuation_condition_63 := fun g r L M B ε => by
  obtain ⟨c, h⟩ := x.analytic_condition_of_graded_generators B.D
  obtain ⟨a₂, ρ₂, LocalConjugateCompatibility, IsTerm, compatible_lift_of_unit_eval, h₁, h₂⟩ := h M
  obtain ⟨π, hπ⟩ := exists_germ_action_hom a j g r L
  let S : Matrix (Fin (g + r)) (Fin (g + r)) (MvPolynomial (right_index_finset (g + r) ⊕ Fin c.N) ℂ) :=
    of fun i k => MvPolynomial.X (.inl (SiegelGeometry.holds_for_admissible_forms.exists_common_coordinate_indexing i k))
  have e : ∀ v (T : transform_compatible B.D.n (MvPolynomial _ ℂ)), (T.map (rename Sum.inr)).map (eval (σ := right_index_finset (g + r) ⊕ Fin c.N) v) = T.map (eval (v ∘ .inr)) :=
    fun v T => Matrix.ext fun _ _ => eval_rename _ _ _
  have logarithmic_error_bound_1 : ∀ v, S.map (eval v) = sym (v ∘ .inl) := fun v => Matrix.ext fun i k => (eval_X _).trans (SiegelGeometry.holds_for_admissible_forms.sym_apply_2 (v ∘ .inl) i k).symm
  refine ⟨⟨c, ε, fun γ v => Sum.elim (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1.1 (v ∘ .inl)) (a₂ γ.2 (v ∘ .inr)),
    ⟨⟨fun γ => fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1, by simp⟩, fun γ δ => by simp [fromBlocks_multiply, smul_smul, mul_comm, -zsmul_eq_mul]⟩,
    fromBlocks (fromBlocks 1 S 0 1) 0 0 (LocalConjugateCompatibility.map (rename .inr)), fromBlocks (fromBlocks 1 (-S) 0 1) 0 0 (IsTerm.map (rename .inr)),
    ((a.homogeneous_relation_matrix g r).1.preimage (real_linear_combination Sum.inl).continuous).inter (c.op.1.preimage (real_linear_combination Sum.inr).continuous), fun v wed_100 => ⟨?_, fun γ => ?_⟩,
    ⟨?_, by simp [fromBlocks_multiply, h₂.2]⟩, fun γ v => ⟨by rw [(compatible_lift_of_unit_eval.1 _ _).1], rfl⟩, fun v => ?_⟩, rfl⟩
  · rw [Prod.snd_one, (h₁ _ wed_100.2).1]
    exact (congrArg (Sum.elim · _) (j.analytic_criterion _ _).1).trans (Sum.elim_comp_inl_inr v)
  · obtain ⟨evr_100, blm_100, -⟩ := (hπ γ.1).2 _ wed_100.1
    obtain ⟨def_100, -, -, par_102⟩ := (j.analytic_criterion _ _).2 _ evr_100
    obtain ⟨auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data⟩ := (h₁ _ wed_100.2).2 γ.2
    exact ⟨⟨blm_100, auxiliary_height_bound⟩, analytic_at_sum_elim (analytic_at_comp_reindex _ def_100) (analytic_at_comp_reindex _ polynomial_matrix_data_1), fun δ => congrArg₂ Sum.elim (par_102 _).2 (ideal_polynomial_data _)⟩
  · have := congrArg (rename (R := ℂ) (Sum.inr : _ → right_index_finset (g + r) ⊕ Fin c.N)).mapMatrix h₂.1
    rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    simp [fromBlocks_multiply, this]
  · simp only [fromBlocks_map, e, (compatible_lift_of_unit_eval.2 _).1, (compatible_lift_of_unit_eval.2 _).2, Matrix.map_neg _ (map_neg (eval v)), logarithmic_error_bound_1,
      Matrix.map_one _ (map_zero (eval v)) (map_one _), Matrix.map_zero _ (map_zero (eval v)), and_self]

variable {g r L M : ℕ} {B : PeriodDomainRepresentation g} (G : SignedConeAction B r L M)
theorem arithmetic_action_block_formula (γ : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset) {v : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset} (h : v ∈ G.exists_iterate_stable_prime_subset.X) :
    holds_after_finite_extension.act_on_analytic_coordinates γ v = Sum.elim (SiegelGeometry.holds_for_admissible_forms.act_on_analytic_coordinates γ.1.1 (v ∘ .inl)) (G.c.cd (arithmeticAction_1 γ.2.1 (G.c.pt (v ∘ .inr)))) :=
  (holds_after_finite_extension.act_on_analytic_coordinates_eq γ h).trans (G.ha γ v).1
theorem integral_block_matrix_formula (R : Type) [CommRing R] (γ : holds_after_finite_extension.GermExpressionBound G.exists_iterate_stable_prime_subset) :
    holds_after_finite_extension.integral_matrix_over_ring R γ = fromBlocks (((G.ε γ.1 : ℤ) : R) • SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring R γ.1.1) 0 0 (γ.2.1.1.map (Int.cast : ℤ → R)) := by
  rw [holds_after_finite_extension.integral_matrix_over_ring, show G.exists_iterate_stable_prime_subset.ρ γ = _ from (G.ha γ 0).2]
  ext (i | i) (k | k) <;> simp [SiegelGeometry.holds_for_admissible_forms.integral_matrix_over_ring, -zsmul_eq_mul]
end ArithmeticMatrix.A
