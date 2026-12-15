import P.ArithmeticCompatibility_M34877
import P.StageBoundMono_M44305
import P.EmbeddingWeightHypotheses_M35156
import P.ExistsValuationComparisonFamily_M76325
import P.FiniteOfSeparatingValuations_M72322
import P.SumEqSingleOfEqNeutral_M32620

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.ValuedPolynomialEvaluation
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images
open PolynomialMethods (GradedFractionGenerators is_dependent_over_set HeightGrowthBounds)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le le_expansion)
open PolynomialMatrix_4.U (A)
theorem exists_exponential_counting_parameters {F : ℕ → ℕ} (g : GradedFractionGenerators F) (hF : ∀ R, PolynomialMethods.ContainsSpecialLinear_1 R → F R ≤ ack 11 R) {s g₀ g' r R M b δ : ℕ} (hR : R = E 8 (F (F (s + 65536))))
    (l : g₀ + r ≤ R) (l' : g' ≤ R) (hM : M = (E 9 (g₀ + g' + 65536) + F R).factorial)
    (hb : b ≤ ((r + 0) * (r + 0) + 1) * M ^ (g₀ + g' + (g₀ + g'))) : ack 6 (F (ack 6 (ack 8 (F (ack 6 (δ + F (R + M)) + R + M) + M +
      (r + 0)) + (b + 65536)) + R + M) + F (R + M)) ≤ ack 14 (δ + s + 1) := by
  refine le_trans ?_ ((ack_le_ack (show 12 ≤ 13 by norm_num) ((lt_ack_right 10 _).le.trans ((PolynomialMethods.B.fin (δ + s)).trans
    ((ack_succ_right_le_ack_succ_left 12 _).trans (ack_le_ack (show 13 ≤ 13 + 1 by norm_num) le_rfl))))).trans_eq (ack_succ_succ 13 _).symm)
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  obtain ⟨uniform_arithmetic_bounds, d, t⟩ : ContainsSpecialLinear_1 x ∧ δ ≤ x ∧ s + 65536 ≤ x := ⟨(Nat.le_add_left _ _).trans_eq hx, by omega, by omega⟩
  rw [hx]
  have f : ∀ {k a}, A 6 x k a → A 6 x (k + 1) (F a) := fun h => (g.mono h).trans ((hF _ (A.exi_138 uniform_arithmetic_bounds)).trans (PolynomialMatrix_4.U.ackermann_step_le 11 le_rfl))
  have a0 : A 6 x 18 R := hR.trans_le (PolynomialMethods.B.adjoint_intertwining_eq uniform_arithmetic_bounds (f (f (A.measure_singleton_eq_zero (k := 0) t))) 8)
  have integral_projection_criterion : A 6 x 20 (g₀ + g' + 65536) :=
    A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.measure_singleton_eq_zero ((Nat.le_of_add_right_le l).trans a0)) (Le.measure_singleton_eq_zero (l'.trans a0))) Le.exists_exponential_counting_parameters)
  have iterate_ack_six_le_ack_eight : A 6 x 38 (E 9 (g₀ + g' + 65536)) := PolynomialMethods.B.adjoint_intertwining_eq uniform_arithmetic_bounds integral_projection_criterion 9
  have am : A 6 x 40 M := hM.trans_le (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.norm_group_error_le (Le.add (Le.measure_singleton_eq_zero iterate_ack_six_le_ack_eight) (Le.measure_singleton_eq_zero (f a0).mono))))
  have ad : ∀ k {a}, A 6 x (40 + k) a → A 6 x (40 + k + 2 + 1) (F (a + R + M)) := fun k _ h =>
    f (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.measure_singleton_eq_zero h) (Le.measure_singleton_eq_zero (a0.mono (by omega)))) (Le.measure_singleton_eq_zero (am.mono (by omega)))))
  have a1 : A 6 x 43 (F (R + M)) := f (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero a0.mono) (Le.measure_singleton_eq_zero am)))
  have a3 : A 6 x 49 _ := ad 6 ((A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero d)) (Le.measure_singleton_eq_zero a1))).le_succ_of_le_ack (r := 6))
  have ar : A 6 x 40 (r + 0) := (Nat.le_of_add_left_le l).trans a0.mono
  have le_one_sub_inv_mul : A 6 x 52 _ := (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.measure_singleton_eq_zero a3) (Le.measure_singleton_eq_zero am.mono)) (Le.measure_singleton_eq_zero ar.mono))).le_succ_of_le_ack (r := 8)
  have padic_series_coeff : A 6 x 40 (g₀ + g') := (Nat.le_add_right _ _).trans integral_projection_criterion.mono
  have norm_bound_operator_action : A 6 x 42 b := hb.trans (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul (Le.add (Le.mul (Le.measure_singleton_eq_zero ar) (Le.measure_singleton_eq_zero ar)) Le.exists_exponential_counting_parameters)
    (Le.pow (Le.measure_singleton_eq_zero am) (Le.add (Le.measure_singleton_eq_zero padic_series_coeff) (Le.measure_singleton_eq_zero padic_series_coeff)))))
  have iterate_ack_le_higher_ack : A 6 x 58 _ := ad 15 ((A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero le_one_sub_inv_mul) (Le.add (Le.measure_singleton_eq_zero norm_bound_operator_action.mono) (Le.bounded_projection_nat_cast le_rfl)))).le_succ_of_le_ack (r := 6))
  exact ((A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero iterate_ack_le_higher_ack) (Le.measure_singleton_eq_zero a1.mono))).le_succ_of_le_ack (r := 6)).mono
open Matrix finite_scale_index ArithmeticMatrix
variable {n R R' : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {Γ : Subgroup (matrix_transformation_group n)}
theorem ht {x : Fin n → ℚ} (h : HeightAxioms R x) (l : R ≤ R') : HeightAxioms R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem mat_100 {V} (h : CutOutInWeight_1 D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight_1 D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem exists_uniform_lattice_bound_1 {C C' : ℕ → ℕ} (h : uniform_genus_bound D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : uniform_genus_bound D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨mat_100 z.1 (l δ), z.2⟩⟩⟩
theorem analytic_bound_of_arithmetic_data (h : projective_point_field_condition D R) (l : R ≤ R') : projective_point_field_condition D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem exists_common_coordinate_indexing (h : sta_100 D μ₀ Γ R) (l : R ≤ R') : sta_100 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem exists_bounded_projective_scaling {K : Type} [CommRing K] {z : K} (h : is_dependent_over_set R z) (l : R ≤ R') : is_dependent_over_set R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : IsHypersurfacePresentation} (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => exists_bounded_projective_scaling (h.2.2 j) l⟩
theorem uniform_bound_self_adjoint_integral_matrix {g : ℕ} {B : PeriodDomainRepresentation g} (h : valuative_approximation B R) (l : R ≤ R') : valuative_approximation B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => exists_bounded_projective_scaling (h.2.2.2 x y z) l⟩
theorem matrix_transform_bound_mono_1 {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {e : TaggedMatrixPreservation D μ₀ r B 𝔲} (h : matrix_transform_bound e R) (l : R ≤ R') : matrix_transform_bound e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨analytic_bound_of_arithmetic_data a l, b.trans l, uniform_bound_self_adjoint_integral_matrix c l, fun x y => exists_bounded_projective_scaling (d x y) l, fun x y z => exists_bounded_projective_scaling (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem mab_100 (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) {D : IsHypersurfacePresentation} (h : HeightGrowthBounds D R) (l : R < R') : PolynomialMethods.B.SquareCornerBounds D R' :=
  ⟨(sd h l.le).1, (sd h l.le).2.1, D.y₀, mem_connectedComponentIn D.mem, fun i => by
    obtain ⟨P, a, b, c, d⟩ := h.2.2 (i, ())
    have := (arithmetic_valuation_condition_holds R (algebraMap ℝ ℂ (D.y₀ i)) ⟨P, a, b, c, by
      rw [Polynomial.aeval_algebraMap_apply, show Polynomial.aeval (D.y₀ i) P = 0 from d, map_zero]⟩).1
    rw [norm_algebraMap'] at this
    exact this.trans (by exact_mod_cast l)⟩
theorem snd (u : EmbeddingWeightHypotheses) (go : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (al : is_admissible_matrix.indexed_infinite_place_condition 6) {g M : ℕ} (lv : differentiable_function_integral_estimate.Ari_100 6 g M) (r : ℕ) :
    (∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) 𝒯) ∧ SiegelGeometry.F.zilber_pink_height_bound_2 (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (SiegelGeometry.F.exists_valuation_comparison_family (is_admissible_matrix.co M)) (is_admissible_matrix.period_block_projection.IndexedLocus M) := by
  have g_of_lefschetz_and_symmetric_operators := (go g M lv).good
  obtain ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, -⟩ := u.b.finite_index_condition_24 g r M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨D₀, ε, -, d⟩ := differentiable_function_integral_estimate.subfield_descent.etale_matrix_lifting u.l.module_condition_1 (u.b.adm_100 g r M _ _ g_of_lefschetz_and_symmetric_operators) dyadic_quadratic_valuation_bound
  have subgroup_image_eq_orbit : SiegelGeometry.F.zilber_pink_height_bound_2 _ (SiegelGeometry.F.complex_point_set D₀.θ Set.univ) _ := (u.G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ D₀.model (al g M lv r ⊥ D₀).1).1
  rw [is_admissible_matrix.period_block_projection.weighted_eval_image ε d] at subgroup_image_eq_orbit
  exact ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, subgroup_image_eq_orbit⟩
theorem finite_matrix_condition_of_embedding_weights (u : EmbeddingWeightHypotheses) (go : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (al : is_admissible_matrix.indexed_infinite_place_condition 6) (on : Sym_100.local_automorphism_compatibility_criterion) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) : finite_matrix_condition_61 :=
    fun finite_type_of_theta_level sat reindex_sigma_of_admissible bal h_arg_6912 F transfer_invariant_valuation_predicate hF emb local_orbit_comparison mp up exi_145 n D μ₀ Γ s h₀ h₁ h₂ h₃ => by
  have lt := lt_growth_function transfer_invariant_valuation_predicate
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (analytic_bound_of_arithmetic_data h₁ (Nat.le_add_right _ _))
  obtain ⟨m₀, c₀, s2⟩ := local_orbit_comparison n D μ₀ h₀ g r B 𝔲 e h₃ _ s1
  obtain ⟨g', m, c, q, q0, bracket_quadratic_form_le, cs, block_diagonal_adjoint⟩ := bal B.D g m₀ c₀ _ (mab_100 arithmetic_valuation_condition_holds s1.2.2.1.1 (lt _)) s2
  choose! τ affine_lie_morphism_of_torsion_fixed using on g' _ m _ _ c B.D.mem
  replace s1 := matrix_transform_bound_mono_1 s1 ((lt _).le.trans (le_expansion 8 _))
  have tendsto_inv_pow_at_top_zero := (lt (s + 65536)).le.trans ((lt _).le.trans (le_expansion 8 _))
  generalize hR : PolynomialMatrix_4.E 8 (F (F (s + 65536))) = R at s1 tendsto_inv_pow_at_top_zero bracket_quadratic_form_le cs
  obtain ⟨M, hM⟩ : ∃ M, M = (PolynomialMatrix_4.E 9 (g + g' + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, differentiable_function_integral_estimate.Ari_100 k (g + g') M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((PolynomialMatrix_4.exp_bound_mono l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  obtain ⟨Λ, lb, ist_101, m1⟩ := mp n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs affine_lie_morphism_of_torsion_fixed q0 bracket_quadratic_form_le block_diagonal_adjoint (lv 9 le_rfl)
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, subgroup_image_eq_orbit⟩ := snd u go al (lv 6 (by norm_num)) (r + 0)
  have local_congruence_of_intertwining : Monotone fun δ => F (δ + R + M) := fun _ _ l => transfer_invariant_valuation_predicate.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := finite_type_of_theta_level n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ (fun δ => ack 8 (δ + M + (r + 0))) lb.1 dyadic_quadratic_valuation_bound subgroup_image_eq_orbit m1 (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) local_congruence_of_intertwining (fun x => (by omega : x ≤ x + R + M).trans (lt _).le)
    (exi_145 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs affine_lie_morphism_of_torsion_fixed q0 bracket_quadratic_form_le block_diagonal_adjoint (lv 9 le_rfl) Λ lb m1)
    (up n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs affine_lie_morphism_of_torsion_fixed q0 bracket_quadratic_form_le block_diagonal_adjoint (lv 9 le_rfl) Λ lb) fun δ V v =>
      let ⟨ω, w, a, b, c⟩ := h_arg_6912 _ M (lv 9 le_rfl) _ δ V v
      have w := (Nat.le_mul_self ω).trans w
      ⟨a, b.trans w, fun W o i => (c W o i).imp fun _ p => ⟨p.1, PolynomialMethods.B.exists_valuation_comparison_family p.2.1 w, p.2.2⟩⟩
  exact exists_uniform_lattice_bound_1 (reindex_sigma_of_admissible n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (tendsto_inv_pow_at_top_zero.trans r1)) (analytic_bound_of_arithmetic_data s1.1 r1) ist_101 (exists_common_coordinate_indexing h₂ (by omega))
    (fun _ _ l => local_congruence_of_intertwining (ack_mono_right 6 (Nat.add_le_add_right (ack_mono_right 8 (Nat.add_le_add_right (Nat.add_le_add_right (local_congruence_of_intertwining l) _) _)) _)))
    (sat n D μ₀ h₀ Λ _ lb.1 k)) fun δ => exists_exponential_counting_parameters transfer_invariant_valuation_predicate hF hR.symm s1.2.1 cs.1 hM (differentiable_function_integral_estimate.subfield_descent.card_admissible_matrix_le _ _ _)
end ArithmeticAlgebra.ValuedPolynomialEvaluation
