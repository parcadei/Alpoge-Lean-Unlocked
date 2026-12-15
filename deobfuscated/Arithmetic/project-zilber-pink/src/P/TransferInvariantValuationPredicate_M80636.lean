import P.ExistsResidueSpecialization_M95536
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {k : ℕ}

theorem definable_coordinate_bounds {κ : Type} {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w : ℕ} (wei_121 : 0 < w) {x : κ → ℂ} {P : MvPolynomial κ ℂ} {t : ℂ}
    (h : (R.scaleRoots (P ^ w)).eval₂ (eval x) (t ^ w) = 0) :
    ‖t‖ ≤ (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ_comm,
    Polynomial.coeff_scaleRoots_natDegree, m.leadingCoeff, map_one, one_mul] at h
  have s0 : 0 ≤ ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖ := by positivity
  have := W.IntegralCoordinates_3.coordinate_derivative_of_simple_root _ id _ _ ((1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ ^ w) _ (by positivity)
    (fun i => Finset.mem_range.1) (fun i hi => by
      rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ‖eval x (R.coeff i)‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ (by linarith) (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))))
        (by positivity)) h
  rw [norm_pow, Finset.card_range, ← mul_assoc] at this
  refine le_of_pow_le_pow_left₀ wei_121.ne' (by positivity) (this.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (by linarith)) wei_121.ne') (by positivity)
theorem transfer_invariant_valuation_predicate {ι : Type} (s : Finset ι) {a : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, a i ∈ D.affine_pullback_mem) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ D.X, 1 + ∑ i ∈ s, ‖a i y‖ ≤ C * (1 + ‖y‖) ^ j := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 0, by simp⟩
  | cons i s n ih =>
    obtain ⟨⟨C, j, p⟩, -, C', j', q⟩ := ih, h i
    have k : ∀ (C : ℝ) (y : complex_coordinate_condition D.n ℝ) {i}, i ≤ j + j' → C * (1 + ‖y‖) ^ i ≤ |C| * (1 + ‖y‖) ^ (j + j') := fun C y i l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_log_norm_discr_sum y) l) (by positivity) (abs_nonneg C)
    exact ⟨|C| + |C'|, j + j', fun y m => by
      rw [Finset.sum_cons, add_mul]
      linarith [p y m, q y m, k C y (Nat.le_add_right j j'), k C' y (Nat.le_add_left j' j)]⟩
theorem valuation_eval_degree_bound (exists_shift_norm_prod_ge : absolute_value_condition_56) (cn : smooth_continuity_condition_2) (c : holds_after_finite_extension.HomogeneousConePresentation D) (ir : D.root_algebra_compatibility D.X) (L : Γ ≤ D.norm_kronecker_eq_mul 3) {κ : Type} {s : complex_coordinate_condition D.n ℝ → κ → ℂ}
    (hs : ∀ i, (s · i) ∈ D.affine_pullback_mem) {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w a : ℕ} (wei_121 : 0 < w) {P : MvPolynomial κ ℂ}
    {φ p : complex_coordinate_condition D.n ℝ → ℂ} (f : FilteredRationalSection D Γ 1 (k + a) φ) (q : FilteredRationalSection D Γ 1 a p) (e : ∀ y ∈ D.X, p y = eval (s y) P) (p0 : ¬ ∀ y ∈ D.X, p y = 0)
    (h : ∀ y ∈ D.X, (R.scaleRoots (P ^ w)).eval₂ (eval (s y)) (φ y ^ w) = 0) : ∃ u, FilteredRationalSection D Γ 1 k u ∧ ∀ y ∈ D.X, φ y = u y * p y := by
  have cm := fun i => eval_mem_weight_filtration (intertwining_condition D) hs (R.coeff i)
  obtain ⟨C, j, b⟩ := transfer_invariant_valuation_predicate (Finset.range R.natDegree) cm
  rw [filtered_section_one_iff] at f q
  obtain ⟨ψ, a1, a2⟩ := exists_shift_norm_prod_ge _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected ((pull_differentiable_germ_iff c).1 f.1.1) ((pull_differentiable_germ_iff c).1 q.1.1)
    (by_contra fun z => p0 fun y m => by_contra fun n => z ⟨_, (c.bij.2 y m).1, by rwa [(c.bij.2 y m).2.1]⟩) fun v wed_100 => by
      have := (c.ana_103.1 v wed_100).continuousAt
      have t : ContinuousAt (fun v => C * (1 + ‖c.pt v‖) ^ j) v := by fun_prop
      refine ⟨(R.natDegree + 1) * (C * (1 + ‖c.pt v‖) ^ j + 1), ?_⟩
      filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)), c.op.1.mem_nhds wed_100] with x x1 deformed_anticommutator
      have cubic_parameter_bound := (c.bij.1 x deformed_anticommutator).1
      rw [e _ cubic_parameter_bound]
      exact (definable_coordinate_bounds m wei_121 (h _ cubic_parameter_bound)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b _ cubic_parameter_bound).trans x1.le)
        (by positivity)) (norm_nonneg _))
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u, D.DifferentiablePointGerm u ∧ ∀ y ∈ D.X, φ y = u y * p y := ⟨fun y => ψ (c.cd y), (pull_differentiable_germ_iff c).2 (a1.congr fun v wed_100 =>
    congrArg ψ (c.bij.1 v wed_100).2), fun y m => by simpa only [(c.bij.2 y m).2.1] using a2 _ (c.bij.2 y m).1⟩
  have hp : ∀ n, D.DifferentiablePointGerm (u ^ n) := fun n => n.rec (one_mem (intertwining_condition D)).1 fun n i => differentiable_point_germ_mul i u1
  have triple_sub_one_mul_eq_zero : u ∈ D.affine_pullback_mem := ⟨u1, (R.natDegree + 1) * C, j, fun y x => by
    have := (ir p _ q.1.1 (differentiable_germ_linear_combination_3 (fun i => differentiable_point_germ_mul (cm i).1 (hp (w * i))) (Finset.range (R.natDegree + 1))) fun y x => by
      have := h y x
      rw [mem_subfield_of_algebraic_sequence y x, mul_pow, mul_comm, e y x, ← map_pow, Polynomial.scaleRoots_eval₂_mul, map_pow, ← e y x,
        Polynomial.eval₂_eq_sum_range] at this
      simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
      exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left fun z => eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero z))).resolve_left p0 y x
    have := definable_coordinate_bounds (P := 1) (t := u y) (x := s y) m wei_121 (by
      rw [one_pow, Polynomial.scaleRoots_one, Polynomial.eval₂_eq_sum_range]
      simpa only [Pi.mul_apply, Pi.pow_apply, pow_mul] using this)
    rw [map_one, norm_one, mul_one] at this
    exact this.trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_left (b y x) (by positivity))⟩
  refine ⟨u, filtered_section_one_iff.2 ⟨triple_sub_one_mul_eq_zero, fun γ g y x => sub_eq_zero.1 ((ir p _ q.1.1 ((intertwining_condition D).sub_mem (arithmetic_pullback_mem c (algebraic_adjoin_of_dimension_gap (L g)) triple_sub_one_mul_eq_zero)
    ((intertwining_condition D).mul_mem ((intertwining_condition D).pow_mem (automorphy_factor_mem cn (local_parameter D γ)) k) triple_sub_one_mul_eq_zero)).1 fun y x => ?_).resolve_left p0 y x)⟩, mem_subfield_of_algebraic_sequence⟩
  have := f.2 γ g y x
  rw [mem_subfield_of_algebraic_sequence y x, mem_subfield_of_algebraic_sequence _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (L g)) x), q.2 γ g y x] at this
  refine mul_left_cancel₀ (pow_ne_zero a (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (L g)) x).1) ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination this
section
variable (D Γ) (y₀ : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (η : ℝ) (B T : ℕ)
abbrev SeparatingLevelCoordinates := {p : Fin 2 × transform_compatible D.n ℚ × complex_coordinate_condition D.n ℝ // AffineLieMorphism D B (t p.1) p.2.1 ∧ p.2.2 ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over p.2.1)}
def partial_derivative_relations (f : IsQuasiperiodicLift D) : SeparatingLevelCoordinates D t B → ℂ := fun p => f p.1.1 p.1.2.1 p.1.2.2
def transformed_chart_value : complex_function_subalgebra D →ₐ[ℂ] SeparatingLevelCoordinates D t B → ℂ := Pi.algHom ℂ _ fun p => prime_power_condition_of_eigenvalue_bound ⟨_, p.2.2.1⟩
def cross_ratios_in_subfield (k : ℕ) : Submodule ℂ (SeparatingLevelCoordinates D t B → ℂ) where
  carrier := partial_derivative_relations D t B '' {f | ProjectiveLatticeEmbedding D y₀ t η Γ B T k f}
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f + g, ⟨fun i l m y x => ⟨analytic_matrix_bounds_add (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· + ·)
      ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (mul_add _ _ _).symm⟩, fun l x p q =>
        congrArg₂ (· + ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
  zero_mem' := ⟨0, ⟨fun _ _ _ _ _ => ⟨analytic_matrix_bounds_zero, fun _ _ => (mul_zero _).symm⟩, fun _ _ _ _ => rfl⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, a, rfl⟩
    exact ⟨c • f, ⟨fun i l m y x => ⟨analytic_matrix_bounds_smul_2 (a.1 i l m y x).1 c, fun γ h => (congrArg (c * ·)
      ((a.1 i l m y x).2 γ h)).trans (mul_left_comm _ _ _)⟩, fun l x p q => congrArg (c * ·) (a.2 l x p q)⟩, rfl⟩
variable {D Γ y₀ t η B T}
theorem cross_ratio_filtration_mul {a b : ℕ} {x y : SeparatingLevelCoordinates D t B → ℂ} (p : x ∈ cross_ratios_in_subfield D Γ y₀ t η B T a) (q : y ∈ cross_ratios_in_subfield D Γ y₀ t η B T b) :
    x * y ∈ cross_ratios_in_subfield D Γ y₀ t η B T (a + b) := by
  obtain ⟨⟨f, a, rfl⟩, g, b, rfl⟩ := p, q
  exact ⟨f * g, ⟨fun i l m y x => ⟨analytic_matrix_bounds_mul_1 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· * ·)
    ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩, fun l x p q =>
      congrArg₂ (· * ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
theorem chart_value_mem_cross_ratio_filtration (L : Γ ≤ D.norm_kronecker_eq_mul 3) {x : complex_function_subalgebra D} (p : x ∈ block_sum_equiv D Γ k) : transformed_chart_value D t B x ∈ cross_ratios_in_subfield D Γ y₀ t η B T k := by
  obtain ⟨f, a, rfl⟩ := exists_section_of_mem L p
  exact ⟨fun _ _ => f, ⟨fun _ l _ _ x => ⟨analytic_matrix_bounds_of_polynomial a.1 l, fun γ h => arithmetic_action_automorphy a h x.1⟩, fun _ _ _ _ => rfl⟩, rfl⟩
theorem filtered_section_of_nonempty_intersection {f : IsQuasiperiodicLift D} (h : ProjectiveLatticeEmbedding D y₀ t η Γ B T k f) {i l} (m : AffineLieMorphism D B (t i) l) (n : (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).Nonempty) : FilteredRationalSection D Γ l k (f i l) :=
  ⟨(h.1 i l m _ n.choose_spec).1, fun γ g e y x => by
    have := (h.1 i l m y x).2 γ g
    rwa [e, mul_assoc, (inverse_factor_mul_eq_one γ).1, mul_one] at this⟩
end

theorem flat_bound_of_surjective_tests (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (permuted_coordinate_valuation_gap : theta_locus_cardinality_criterion) (polynomial_differentiation_bound : linear_relations_analytic_matrix_condition) (fs : filtered_section_integrality) (differential_system_pairing : continuous_differential_condition_4) (torsion_vanishing_of_degree_bound : analytic_differential_criterion) (low : integral_derivative_condition_1) (family_rank_condition : differential_integrality_condition_1)
    (exists_shift_norm_prod_ge : absolute_value_condition_56) : cocharacter_analytic_continuation := fun η eta_pos D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := permuted_coordinate_valuation_gap D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := polynomial_differentiation_bound n, differential_system_pairing D₀ C.exists_limit_polynomial_system.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, h_loc_8047, _, -, h5⟩ := torsion_vanishing_of_degree_bound D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, family_rank_condition η eta_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : Int_100 fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + h_loc_8047)) ^ n + 1 := by pb
  obtain ⟨a₂, p2⟩ : Int_100 fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := by pb
  obtain ⟨a₃, projection_eq_of_bracket_eq_zero⟩ : Int_100 fun W => rational_matrix_bound_of_similitude ((W + 3) ^ c₁) (W ^ (c₄ + h_loc_8047)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * rational_matrix_bound_of_similitude ((W + 3) ^ c₁) (W ^ (c₄ + h_loc_8047)) (W ^ a₁) W := by unfold rational_matrix_bound_of_similitude; pb
  obtain ⟨a₄, transpose_mul_form_eq_form_mul⟩ : Int_100 fun W => (W + 2 * W ^ a₃) ^ (c₃ + h_loc_8047 + 1) := by pb
  beta_reduce at p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
  refine ⟨a₄ + h_loc_8047, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have paired_coordinate_locus_1 : 2 ≤ S := by omega
  have bracket_quadratic_form_le := (transpose_mul_form_eq_form_mul S paired_coordinate_locus_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ h_loc_8047))
  have definable_formula_exists_arrays : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + h_loc_8047 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (bracket_quadratic_form_le.trans hB))
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have ir := minimal_relation_of_independent_eval count_le_succ_height_mul_pi D
  haveI := prime_quotient_substitution_relations ir
  obtain ⟨w, r, wei_121, tez_100, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace tez_100 : w ≤ (S + 3) ^ c₁ := tez_100.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ) (h : ∀ i, FilteredRationalSection D Γ 1 w (σ · i)), PairedRepresentationBounds (block_sum_equiv D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl wei_121 map_zeta_ratio_inv_action determinant_product_equations_of_fintype
    refine ⟨fun x => A *ᵥ z x, fun i => filtered_section_one_iff.2 ⟨pointwise_sum_mem Finset.univ fun j => (intertwining_condition D).smul_mem (map_zeta_ratio_inv_action j).1 (A i j), fun γ q y m => ?_⟩,
      g_of_lefschetz_and_symmetric_operators L.1 wei_121 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w • z y from funext fun j => (map_zeta_ratio_inv_action j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := exists_differential_index_succ s
  have en := he ▸ differential_index_le_dimension.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have com_109 : ∀ x c, x ≤ S → c ≤ c₄ + h_loc_8047 → x ^ c ≤ w * S ^ (c₄ + h_loc_8047) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ wei_121))
  obtain ⟨u₀, ⟨u1, y₁, mixed_anticommutator_eq_scaled_delta, y2⟩, -, triple_sub_one_mul_eq_zero⟩ := h4 D ι X t s hn b E B _ (com_109 _ _ (by omega) (by omega))
  replace u1 : FilteredRationalSection D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : OrthogonalTripotentDecomposition (block_sum_equiv D Γ) (cross_ratios_in_subfield D Γ (aeval_eq_zero_iff_of_prime_relation ι y₀) t η B (B ^ (a₄ + h_loc_8047))) (transformed_chart_value D t B) (mk u1) (w * S ^ (c₄ + h_loc_8047)) (S ^ a₃) := {
    mul := cross_ratio_filtration_mul
    res := chart_value_mem_cross_ratio_filtration L.1
    mem := ⟨adjoin_root_mem_change_basis u1, fun z => y2 (congrArg (prime_power_condition_of_eigenvalue_bound ⟨y₁, mixed_anticommutator_eq_scaled_delta⟩) z)⟩
    torsion_vanishing_of_degree_bound := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := exists_section_of_mem L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (definable_formula_exists_arrays _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    family_rank_condition := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + h_loc_8047) + (w * S ^ (c₄ + h_loc_8047) + j))).1
      obtain ⟨z, map_zeta_ratio_inv_action, -⟩ := exists_independent_section_coordinates L.1 (Module.finBasis ℂ (block_sum_equiv D Γ (w * S ^ (c₄ + h_loc_8047) + (w * S ^ (c₄ + h_loc_8047) + j))))
      choose g' g1 g2 using m
      have norm_sq_mul_pow_le_sum_of_squares : ∀ x, ∃ (C : ℝ) (g'' : IsQuasiperiodicLift D), C ≠ 0 ∧ (ProjectiveLatticeEmbedding D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η Γ B (B ^ h_loc_8047) _ g'' ∧ differential_bound D t B _ g'' 1) ∧
          partial_derivative_relations D t B g'' = (C : ℂ) • (transformed_chart_value D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : AffineLieMorphism D B (t p.1) p.2) =>
          (triple_sub_one_mul_eq_zero Γ Y j _ 0 _ _ L m (filtered_section_of_nonempty_intersection (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have integer_matrix_certificate_spec := embedding_mul_filtered_section (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨lattice_embedding_mono (embedding_of_filtered_section integer_matrix_certificate_spec filtered_section_zero ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (definable_formula_exists_arrays 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [local_norm_smul, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← weighted_value_action_invariant cn (L.1 v1) a.1 ((integer_matrix_certificate_spec.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (action_mem_conjugate_level (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' evr_100 blm_100 def_100 using norm_sq_mul_pow_le_sum_of_squares
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := com_109 1 0 (by omega) (by omega); omega)
        (com_109 _ _ (by omega) (by omega)) (definable_formula_exists_arrays _ _ (by omega) (by omega)) map_zeta_ratio_inv_action blm_100
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (evr_100 x)))
      simp only [mul_smul, ← def_100, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison⟩ := exists_auxiliary_polynomial_factorization G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S paired_coordinate_locus_1))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul tez_100 (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 tez_100))))).trans (p2 S paired_coordinate_locus_1)
      have : k ≤ S := by omega
      unfold rational_matrix_bound_of_similitude
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (projection_eq_of_bracket_eq_zero S paired_coordinate_locus_1))
  obtain ⟨φ, f2, rfl⟩ := exists_section_of_mem L.1 mul_pow_add_sq_le
  obtain ⟨p, map_ring_bifiltration_exp_mul_exp, spe_100⟩ := exists_section_of_mem L.1 (G.ev r2)
  have p0 : mk map_ring_bifiltration_exp_mul_exp ≠ 0 := fun z => add_le_mul_add_div (G.ind _ _ r2 (spe_100.trans z))
  obtain ⟨u, lie_bracket_matrix_intertwine, finite_prime_condition_of_max_valuation_diff⟩ := valuation_eval_degree_bound exists_shift_norm_prod_ge cn c ir L.1 (fun i => (filtered_section_one_iff.1 (hσ i)).1) diff_integral_of_matrix_bounds wei_121 f2 map_ring_bifiltration_exp_mul_exp
    (fun y m => (congrArg (prime_power_condition_of_eigenvalue_bound ⟨y, m⟩) spe_100).symm.trans (RingHom.congr_fun (comp_aeval_eq_eval hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (prime_power_condition_of_eigenvalue_bound ⟨y, m⟩).toRingHom differential_comparison
      rwa [Polynomial.hom_eval₂, comp_aeval_eq_eval, map_zero, map_pow] at this
  obtain ⟨v, bracket_eq_zero_of_fixed, integral_polynomial_hypothesis_of_aux_conditions⟩ := exists_section_of_mem L.1 (G.mul H.mem.1 (adjoin_root_mem_change_basis map_ring_bifiltration_exp_mul_exp))
  refine ⟨u, _, v, lie_bracket_matrix_intertwine, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans bracket_quadratic_form_le)),
    ⟨bracket_eq_zero_of_fixed, by_contra fun z => mul_ne_zero H.mem.2 p0 (integral_polynomial_hypothesis_of_aux_conditions.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have eval_zero_combination_eq_sq : u₀ y * p y = v y := congrArg (prime_power_condition_of_eigenvalue_bound ⟨y, a.1⟩) integral_polynomial_hypothesis_of_aux_conditions
  have h_loc_14860 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (spe_100 ▸ polynomial_comparison) ⟨(i, l, y), m, a⟩
  rw [← eval_zero_combination_eq_sq]
  linear_combination -h_loc_14860 - u₀ y * finite_prime_condition_of_max_valuation_diff y a.1
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
