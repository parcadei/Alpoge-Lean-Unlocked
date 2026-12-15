import P.TransferInvariantValuationPredicate_M80636
import P.PolynomialExpressionBoundMapOfMonomial_M39928
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
open W.IntegralLinearIndependence (integral_linear_independence)

theorem graded_algebra_map_condition {O 𝓕 V : Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [CommRing 𝓕] [Algebra ℂ 𝓕] [AddCommGroup V] [Module ℂ V]
    {E : ℕ → Submodule ℂ O} (o : 1 ∈ E 0) (mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)) (ρ : O →ₐ[ℂ] 𝓕) (Φ : V →ₗ[ℂ] 𝓕)
    {k Q : ℕ} [Module.Finite ℂ (E k)] (torsion_vanishing_of_degree_bound : ∀ j ≤ 3 * Q + k, ∀ g ∈ E j, ρ g = 0 → g = 0) {S : Set V}
    (admissible_polynomial_family_estimate : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ E k, ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0)
    (exists_injective_matrix_extension : ∀ u ∈ E k, ∃ x ∈ Submodule.span ℂ S, Φ x = ρ u) : ∃ b : Module.Basis (Fin (Module.finrank ℂ (E k))) ℂ (E k),
      ∃ w ≤ Module.finrank ℂ (E k) * Q, ∃ v ∈ E w, v ≠ 0 ∧ ∀ i, ∃ x ∈ S, ρ v * (ρ (b i) - Φ x) = 0 := by
  let G := fun x (u : E k) => ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0
  have a : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ Submodule.span ℂ {u | ∃ x ∈ S, G x u}, G x u := fun x h => by
    induction h using Submodule.span_induction with
    | mem x m =>
      obtain ⟨u, p, q⟩ := admissible_polynomial_family_estimate x (Submodule.subset_span m)
      exact ⟨⟨u, p⟩, Submodule.subset_span ⟨x, m, q⟩, q⟩
    | zero => exact ⟨0, zero_mem _, 0, Q.zero_le, 1, o, one_ne_zero, by simp⟩
    | smul c x _ p =>
      obtain ⟨u, p, w, l, v, m, n, e⟩ := p
      exact ⟨c • u, Submodule.smul_mem _ _ p, w, l, v, m, n, by
        rw [SetLike.val_smul, map_smul, map_smul, ← smul_sub, mul_smul_comm, e, smul_zero]⟩
    | add x y s t p q =>
      obtain ⟨⟨u, p, w, l, v, m, n, e⟩, u', p', w', l', v', m', n', e'⟩ := p, q
      obtain ⟨u₃, p₃, w₃, l₃, v₃, m₃, n₃, e₃⟩ := admissible_polynomial_family_estimate _ (add_mem s t)
      obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 (torsion_vanishing_of_degree_bound _ (by omega) _ (mul (mul (mul m m') m₃) (sub_mem p₃ (u + u').2)) (by
        simp only [map_mul, map_sub, map_add, AddMemClass.coe_add] at e₃ ⊢
        linear_combination ρ v * ρ v' * e₃ - ρ v' * ρ v₃ * e - ρ v * ρ v₃ * e'))).resolve_left (mul_ne_zero (mul_ne_zero n n') n₃))
      exact ⟨u + u', add_mem p p', w₃, l₃, v₃, m₃, n₃, e₃⟩
  have t : ⊤ ≤ Submodule.span ℂ {u | ∃ x ∈ S, G x u} := fun u _ => by
    obtain ⟨x, m, e⟩ := exists_injective_matrix_extension u u.2
    obtain ⟨u', p, w, l, v, q, n, e'⟩ := a x m
    rwa [← show u' = u from Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (torsion_vanishing_of_degree_bound _ (by omega) _ (mul q (sub_mem u'.2 u.2)) (by
      rwa [map_mul, map_sub, ← e]))).resolve_left n))]
  let b := (Module.Basis.ofSpan t).reindex ((Module.Basis.ofSpan t).indexEquiv (Module.finBasis ℂ (E k)))
  choose x x1 w l v m n e using fun i => Module.Basis.ofSpan_subset t ⟨_, (Module.Basis.reindex_apply _ _ i).symm.trans (rfl : _ = b i)⟩
  refine ⟨b, ∑ i, w i, (Finset.sum_le_card_nsmul _ _ Q fun i _ => l i).trans_eq (by simp), ∏ i, v i, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => ⟨x i, x1 i, ?_⟩⟩
  · exact Finset.cons_induction (motive := fun s => ∏ i ∈ s, v i ∈ E (∑ i ∈ s, w i)) o
      (fun i s _ h => by rw [Finset.prod_cons, Finset.sum_cons]; exact mul (m i) h) _
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc, e, mul_zero]
theorem bounded_algebraic_integer_sum {ι : Type} [Fintype ι] {B : ℝ} {f : ι → ℂ} (h : ∀ i, BoundedAlgebraicInteger B (f i)) : BoundedAlgebraicInteger (Fintype.card ι + B) (∑ i, f i) := by
  simpa using finite_scale_index.W.IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials Finset.univ 1 f (fun i _ => h i) (B' := Fintype.card ι) (by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
theorem bounded_integer_sub {B : ℝ} {x y : ℂ} (a : BoundedAlgebraicInteger B x) (b : BoundedAlgebraicInteger B y) : BoundedAlgebraicInteger (2 + B) (x - y) := by
  simpa [sub_eq_add_neg] using bounded_algebraic_integer_sum (f := ![x, -y]) fun i => by
    fin_cases i; exacts [a, by simpa using finite_scale_index.W.IntegralLinearIndependence.root_weight_of_positive_form b 1]
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {l : transform_compatible D.n ℚ} {k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ}
theorem analytic_bounds_arithmetic_action (c : holds_after_finite_extension.HomogeneousConePresentation D) (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : dist_le_of_observable_family_close D (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) f) : dist_le_of_observable_family_close D l fun y => f (arithmeticAction_1 γ y) := by
  obtain ⟨a, C, j, b⟩ := m
  obtain ⟨K, K0, q⟩ := (LinearMap.toContinuousLinearMap (γ.1.map (Int.cast : ℤ → ℝ)).mulVecLin).bound
  refine ⟨(pull_differentiable_germ_iff c).2 ((((pull_differentiable_germ_iff c).1 a).comp (c.integral_of_derivation_valuation_bounds γ (algebraic_adjoin_of_dimension_gap h)).differentiableOn fun v x =>
    (c.bij.2 _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h) (c.bij.1 v x).1)).1).congr fun v x =>
      congrArg f (c.bij.2 _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap h) (c.bij.1 v x).1)).2.1.symm), |C| * (1 + K) ^ j, j, fun y x => (b _ (action_mem_conjugate_level h x)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, show ‖arithmeticAction_1 γ y‖ ≤ K * ‖y‖ from q y]) j) (by positivity) (abs_nonneg C)
theorem filtered_section_dot_product {m : ℕ} {φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ} (h : ∀ j, FilteredRationalSection D Γ l k (φ · j)) (x : Fin m → ℂ) : FilteredRationalSection D Γ l k fun y => x ⬝ᵥ φ y :=
  ⟨Finset.sum_fn Finset.univ (fun j => x j • fun y => φ y j) ▸ Finset.sum_induction _ (dist_le_of_observable_family_close D l) (fun _ _ => analytic_matrix_bounds_add) analytic_matrix_bounds_zero
    fun j _ => analytic_matrix_bounds_smul_2 (h j).1 _, fun γ g e y a => by
      beta_reduce
      rw [show φ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k • φ y from funext fun j => (h j).2 γ g e y a, dotProduct_smul]; rfl⟩
theorem automorphy_factor_cocycle (cn : smooth_continuity_condition_2) (δ : matrix_transformation_group D.n) (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) :
    D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (δ * γ)) y = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) (arithmeticAction_1 γ y) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y := by rw [local_parameter_mul, (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) m).2.1]

theorem homogeneous_bound_of_uniqueness (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (permuted_coordinate_valuation_gap : theta_locus_cardinality_criterion) (differential_system_pairing : continuous_differential_condition_4) (torsion_vanishing_of_degree_bound : analytic_differential_criterion) (admissible_polynomial_family_estimate : cocharacter_analytic_continuation) : number_field_absolute_value_comparison := fun η eta_pos D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := permuted_coordinate_valuation_gap D₀ y₀ t₀ C n, differential_system_pairing D₀ C.exists_limit_polynomial_system.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := torsion_vanishing_of_degree_bound D₀ y₀ t₀ C n, admissible_polynomial_family_estimate η eta_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : Int_100 fun W => (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ := by pb
  obtain ⟨a₂, p2⟩ : Int_100 fun W => 2 * (2 * W) ^ c₀ * W := by pb
  obtain ⟨a₃, projection_eq_of_bracket_eq_zero⟩ : Int_100 fun W => W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) := by pb
  beta_reduce at p1 p2 projection_eq_of_bracket_eq_zero
  refine ⟨a₁ + c₁ + a₃ + 1, (), trivial, fun D ι X t s hn b E Γ Y B k β F L hB h_ne_zero_720 hF => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have paired_coordinate_locus_1 : 2 ≤ S := by omega
  have q0 : ∀ c ≤ a₁ + c₁ + a₃ + 1, S ^ c ≤ B := fun c v => (Nat.pow_le_pow_right (by omega) v).trans hB
  have matrix_action_bound : S ≤ B := by simpa using q0 1 (by omega)
  have bracket_quadratic_form_le := (p1 S paired_coordinate_locus_1).trans (Nat.pow_le_pow_right (by omega) (show a₁ ≤ a₁ + c₁ + a₃ + 1 by omega))
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  haveI := prime_quotient_substitution_relations (minimal_relation_of_independent_eval count_le_succ_height_mul_pi D)
  obtain ⟨𝓛, l1, o⟩ := h0 D ι X t s hn b E Γ Y B L
  generalize hT : B ^ (a₁ + c₁ + a₃ + 1) = T at hF
  have T1 : B ^ c₁ ≤ T := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have adjoint_translation_formula : B ≤ T := hT ▸ Nat.le_self_pow (by omega) B
  choose m φ m1 dot_product_singleton_words using fun i l => show ∃ (m : ℕ) (φ : complex_coordinate_condition D.n ℝ → Fin m → ℂ), m ≤ β ∧ (AffineLieMorphism D B (t i) l → _) from
    (em (AffineLieMorphism D B (t i) l)).elim (fun h => (hF.2 i l h).imp fun _ a => a.imp fun _ a => ⟨a.1, fun _ => a.2⟩)
      fun h => ⟨0, 0, by simpa using h_ne_zero_720, fun a => (h a).elim⟩
  let R := fun l => Classical.epsilon fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹ = l'
  have exists_alg_equiv_of_fixed_values : ∀ (γ δ : matrix_transformation_group D.n) l, pairing_condition_of_abs_det_le γ * (pairing_condition_of_abs_det_le δ * l * pairing_condition_of_abs_det_le δ⁻¹) * pairing_condition_of_abs_det_le γ⁻¹ = pairing_condition_of_abs_det_le (γ * δ) * l * pairing_condition_of_abs_det_le (γ * δ)⁻¹ := fun γ δ l => by
    simp only [_root_.mul_inv_rev, coordinate_map_mul_vec, mul_assoc]
  have maximal_valuation_difference : ∀ l, ∀ δ ∈ Γ, R (pairing_condition_of_abs_det_le δ * l * pairing_condition_of_abs_det_le δ⁻¹) = R l := fun l δ d => congrArg Classical.epsilon (_root_.funext fun l' => propext (and_congr_right'
    ⟨fun ⟨γ, g, e⟩ => ⟨_, mul_mem g d, exists_alg_equiv_of_fixed_values γ δ l ▸ e⟩, fun ⟨γ, g, e⟩ => ⟨_, mul_mem g (inv_mem d), by rwa [exists_alg_equiv_of_fixed_values, inv_mul_cancel_right]⟩⟩))
  choose! has_prescribed_valuation_weights_1 g g1 g2 using fun i l (h : AffineLieMorphism D B (t i) l) => show R l ∈ 𝓛 ∧ ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹ = R l from
    Classical.epsilon_spec (p := fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹ = l') ((o i l h).2.1.elim fun γ a => ⟨_, a.2, γ, a.1, rfl⟩)
  have has_prime_valuation_power_bound : ∀ i l, AffineLieMorphism D B (t i) l → AffineLieMorphism D B (t i) (R l) := fun i l h => g2 i l h ▸ (o i l h).2.2 _ (g1 i l h)
  have coordinate_valuation_1 : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), arithmeticAction_1 (g i l) y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over (R l)) := fun i l h y x =>
    g2 i l h ▸ action_mem_conjugate_level (L.1 (g1 i l h)) x
  let κ := Σ p : Fin 2 × 𝓛, Fin (m p.1 p.2)
  let J := fun i l y => D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (g i l)⁻¹) (arithmeticAction_1 (g i l) y) ^ k
  have complex_sequence_estimate : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ D.X, J i l y * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (g i l)) y ^ k = 1 := fun i l h y x => by
    rw [← mul_pow, ← automorphy_factor_cocycle cn _ (L.1 (g1 i l h)) x, inv_mul_cancel, show local_parameter D 1 = 1 from matrix_lift_one, automorphy_factor_one cn x, one_pow]
  let a := fun i l y (q : κ) => if q.1.1 = i ∧ q.1.2 = R l then φ _ _ (arithmeticAction_1 (g i l) y) q.2 * J i l y else 0
  have affine_relation_system_and : ∀ (x : κ → ℂ) i l h y (p : 𝓛), p = R l → a i l y ⬝ᵥ x = (fun j => x ⟨(i, p), j⟩) ⬝ᵥ φ i p (arithmeticAction_1 (g i l) y) * J i l y :=
    fun x i l (h : AffineLieMorphism D B (t i) l) y p e => by
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single (i, p) (fun q _ n => Finset.sum_eq_zero fun j _ => by
        simp only [a]; rw [if_neg fun z => n (Prod.ext z.1 (Subtype.ext (z.2.trans e.symm))), zero_mul]) (by simp), dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [a]; rw [if_pos ⟨trivial, e⟩]; ring
  have cont_diff_at_smul_fderiv_apply : ∀ i l y, AffineLieMorphism D B (t i) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y → ∃ σ : ℂ, σ ≠ 0 ∧ BoundedAlgebraicInteger (β + β) (σ * F i l y) ∧
      ∀ q, BoundedAlgebraicInteger (β + β) (σ * a i l y q) := fun i l y h e x => by
    obtain ⟨n, ⟨-, σ, s0, s1⟩, -⟩ := (dot_product_singleton_words i _ (has_prime_valuation_power_bound i l h)).2 _ (coordinate_valuation_1 i l h y ⟨x.1.1, e⟩).2 (germ_bound_arithmetic_action (L.1 (g1 i l h)) x)
    obtain ⟨-, τ, t0, t1⟩ := ((dot_product_singleton_words i l h).2 y e x).2.2 _ (g1 i l h)
    have j := complex_sequence_estimate i l h y x.1.1
    rw [g2 i l h] at t1
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero s0 t0) n) (right_ne_zero_of_mul_eq_one j), ?_, ?_⟩
    · convert finite_scale_index.W.IntegralLinearIndependence.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert finite_scale_index.W.IntegralLinearIndependence.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (arithmeticAction_1 (g i' l) y) * φ i' (R l) (arithmeticAction_1 (g i' l) y) q * j
    · rw [mul_zero]; exact finite_scale_index.W.IntegralLinearIndependence.exists_bounded_local_ideal_expansion
  choose σ s0 s1 using fun p : {p : (Fin 2 → transform_compatible D.n ℚ) × complex_coordinate_condition D.n ℝ // (∀ i, AffineLieMorphism D B (t i) (p.1 i)) ∧ paired_transform_approximation D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, BoundedAlgebraicInteger (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => cont_diff_at_smul_fderiv_apply i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((dot_product_singleton_words i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert bounded_integer_sub (finite_scale_index.W.IntegralLinearIndependence.mul (finite_scale_index.W.IntegralLinearIndependence.mul (s2 0 q) (s1 1)) (t1 0)) (finite_scale_index.W.IntegralLinearIndependence.mul (finite_scale_index.W.IntegralLinearIndependence.mul (s2 1 q) (s1 0)) (t1 1)) using 1
      · ring
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hz := integral_linear_independence _ κ _ _ (Fintype.card κ) (by positivity) s1 ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  obtain ⟨_, d⟩ := finite_and_finrank_le_of_independent L.1 fun j f => h2 D ι X Γ Y k j f s hn b L
  have key := fun admissible_polynomial_family_estimate => graded_algebra_map_condition (E := block_sum_equiv D Γ) (fun _ _ _ _ _ => by simp) graded_block_mul_mem (transformed_chart_value D t B)
    (of fun p : SeparatingLevelCoordinates D t B => a p.1.1 p.1.2.1 p.1.2.2).mulVecLin (k := k) (Q := S ^ c₁) (fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := exists_section_of_mem L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L ((Nat.pow_le_pow_left (by omega) _).trans
        ((Nat.le_add_right _ _).trans (bracket_quadratic_form_le.trans hB))) a (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2))
    admissible_polynomial_family_estimate fun u hu => by
      obtain ⟨u, u1, rfl⟩ := exists_section_of_mem L.1 hu
      choose! x hx using fun (p : Fin 2 × 𝓛) h => (dot_product_singleton_words p.1 p.2 h).1.2 u ⟨analytic_matrix_bounds_of_polynomial u1.1 _, fun γ g _ y m => arithmetic_action_automorphy u1 g m.1⟩
      have e : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), a i l y ⬝ᵥ (fun q => x q.1 q.2) = u y := fun i l h y m => by
        rw [affine_relation_system_and _ i l h y ⟨_, has_prescribed_valuation_weights_1 i l h⟩ rfl, ← hx (i, ⟨_, has_prescribed_valuation_weights_1 i l h⟩) (has_prime_valuation_power_bound i l h) _ (coordinate_valuation_1 i l h y m), arithmetic_action_automorphy u1 (g1 i l h) m.1]
        linear_combination u y * complex_sequence_estimate i l h y m.1
      exact ⟨_, hz _ fun p => by rw [smul_dotProduct, sub_dotProduct, e _ _ (p.2.1 0) _ ⟨p.2.2.1.1.1, p.2.2.2.1 0⟩,
        e _ _ (p.2.1 1) _ ⟨p.2.2.1.1.1, p.2.2.2.1 1⟩, sub_self, smul_zero], funext fun p => e _ _ p.2.1 _ p.2.2⟩
  refine (key fun x hx => ?_).elim fun bs ⟨w, tez_100, v, v1, v2, v3⟩ => ?_
  swap
  · obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_independent_section_coordinates L.1 bs
    obtain ⟨v, le_mul_pow_succ_of_div_le, rfl⟩ := exists_section_of_mem L.1 v1
    refine ⟨_, z, w, v, determinant_product_equations_of_fintype, map_zeta_ratio_inv_action, tez_100.trans ((Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul (by gcongr <;> omega)
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (differential_index_le_dimension.trans hn)))))).trans
        ((Nat.le_add_left _ _).trans bracket_quadratic_form_le)), ⟨le_mul_pow_succ_of_div_le, by_contra fun z => v2 (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩))⟩,
      fun l y h e x v0 => ?_⟩
    obtain ⟨τ, t0, t1, t2⟩ := cont_diff_at_smul_fderiv_apply 0 l y h e (germ_bound_of_dvd x adjoint_translation_formula)
    obtain ⟨W, hW⟩ : ∃ W, W = B + ⌊β⌋₊ + 2 := ⟨_, rfl⟩
    have evr_100 : β ≤ W := by rw [hW]; push_cast; linarith [Nat.lt_floor_add_one β, B.cast_nonneg (α := ℝ)]
    have blm_100 : Fintype.card κ ≤ W ^ a₂ := le_trans (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ W fun p _ => by rw [Fintype.card_fin]; exact mod_cast (m1 _ _).trans evr_100).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      gcongr
      exact l1.trans (Nat.pow_le_pow_left (by omega) _)) (p2 W (by omega))
    have def_100 : Fintype.card κ + (Fintype.card κ * (2 + 5 * β + Fintype.card κ) + (β + β)) ≤ (B + β + 2) ^ (a₁ + c₁ + a₃ + 1) := by
      have h_loc_12487 : (Fintype.card κ : ℝ) ≤ W ^ a₂ := by exact mod_cast blm_100
      have par_102 : ((W : ℝ) ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W)) ≤ W ^ (a₁ + c₁ + a₃ + 1) := by
        exact mod_cast (projection_eq_of_bracket_eq_zero W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (par_102.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le h_ne_zero_720]
    refine ⟨fun z => ((dot_product_singleton_words 0 l h).2 y e (germ_bound_of_dvd x adjoint_translation_formula)).1 (congrFun z none), τ, t0, fun o => finite_scale_index.W.IntegralLinearIndependence.mono ?_ def_100⟩
    rcases o with _ | i
    · exact finite_scale_index.W.IntegralLinearIndependence.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun mem_subfield_of_algebraic_sequence ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert bounded_algebraic_integer_sum fun q => finite_scale_index.W.IntegralLinearIndependence.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(unit_equation_ratio_height_le i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 cont_diff_at_smul_fderiv_apply h0 h2 h3 p1 p2 projection_eq_of_bracket_eq_zero bracket_quadratic_form_le hF permuted_coordinate_valuation_gap differential_system_pairing torsion_vanishing_of_degree_bound admissible_polynomial_family_estimate count_le_succ_height_mul_pi matrix_reduction_of_auxiliary_bounds l1 d hT adjoint_translation_formula m1 hB
  refine (h1 D ι X t s hn b E Γ Y B L k (fun i l y => a i l y ⬝ᵥ x) (hS ▸ q0 _ (by omega))
    (lattice_embedding_mono ⟨fun i l h y m => ⟨?_, fun δ d => ?_⟩, fun l y u v => ?_⟩ T1)).elim
    fun u ⟨w, v, u1, tez_100, ⟨v1, y, mixed_anticommutator_eq_scaled_delta, y2⟩, mem_subfield_of_algebraic_sequence⟩ => ⟨mk u1, adjoin_root_mem_change_basis u1, w, hS ▸ tez_100, mk v1, adjoin_root_mem_change_basis v1, fun z => y2 (congrArg (prime_power_condition_of_eigenvalue_bound ⟨y, mixed_anticommutator_eq_scaled_delta⟩) z), funext fun p =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (mem_subfield_of_algebraic_sequence _ _ p.2.1 _ p.2.2 n))⟩
  · beta_reduce
    rw [funext fun y => affine_relation_system_and x i l h y ⟨_, has_prescribed_valuation_weights_1 i l h⟩ rfl]
    obtain ⟨derivation_coordinate_eq_sum, C, j, deriv_eq_sub_base_value⟩ := (intertwining_condition D).pow_mem (automorphy_factor_mem cn (local_parameter D (g i l)⁻¹)) k
    exact analytic_bounds_arithmetic_action c (L.1 (g1 i l h)) ((congrArg (polynomial_differentiation_condition_1.dist_le_of_observable_family_close D · _) (g2 i l h)).mpr (analytic_matrix_bounds_mul_1 (filtered_section_dot_product (dot_product_singleton_words i _ (has_prime_valuation_power_bound i l h)).1.1 _).1
      ⟨derivation_coordinate_eq_sum, C, j, fun y m => deriv_eq_sub_base_value y m.1⟩))
  · have h' := (o i l h).2.2 δ d
    have e := (filtered_section_dot_product (dot_product_singleton_words i _ (has_prime_valuation_power_bound i l h)).1.1 fun j => x ⟨(i, ⟨_, has_prescribed_valuation_weights_1 i l h⟩), j⟩).2 _ (mul_mem (mul_mem (g1 i _ h') d)
      (inv_mem (g1 i l h))) (by
        have := exists_alg_equiv_of_fixed_values (g i (pairing_condition_of_abs_det_le δ * l * pairing_condition_of_abs_det_le δ⁻¹) * δ * (g i l)⁻¹) (g i l) l
        rw [inv_mul_cancel_right, ← exists_alg_equiv_of_fixed_values _ δ, g2 i _ h', g2 i l h, maximal_valuation_difference l δ d] at this
        generalize g i _ * δ * (g i l)⁻¹ = ε at this ⊢
        rw [← congrArg (· * pairing_condition_of_abs_det_le ε) this, mul_assoc _ (pairing_condition_of_abs_det_le ε⁻¹), (inverse_factor_mul_eq_one ε).2, mul_one]) _ (coordinate_valuation_1 i l h y m)
    have derivation_coordinate_eq_sum := automorphy_factor_cocycle cn (g i (pairing_condition_of_abs_det_le δ * l * pairing_condition_of_abs_det_le δ⁻¹) * δ * (g i l)⁻¹) (L.1 (g1 i l h)) m.1
    rw [inv_mul_cancel_right, automorphy_factor_cocycle cn _ (L.1 d) m.1] at derivation_coordinate_eq_sum
    have deriv_eq_sub_base_value := congrArg (· ^ k) derivation_coordinate_eq_sum
    simp only [mul_pow, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right] at deriv_eq_sub_base_value e
    beta_reduce
    rw [affine_relation_system_and x i l h y ⟨_, has_prescribed_valuation_weights_1 i l h⟩ rfl, affine_relation_system_and x i _ h' _ ⟨_, has_prescribed_valuation_weights_1 i l h⟩ (maximal_valuation_difference l δ d).symm, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, e]
    have tensor_valuation_bound := complex_sequence_estimate i l h y m.1
    have coordinate_ratio_bound := complex_sequence_estimate i _ h' _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (L.1 d)) m.1)
    generalize J i l y = A, J i _ (arithmeticAction_1 δ y) = A', _ ⬝ᵥ φ i _ (arithmeticAction_1 (g i l) y) = G at tensor_valuation_bound coordinate_ratio_bound ⊢
    linear_combination G * (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) y ^ k * A * coordinate_ratio_bound - A * A' * deriv_eq_sub_base_value -
      D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D (g i (pairing_condition_of_abs_det_le δ * l * pairing_condition_of_abs_det_le δ⁻¹) * δ * (g i l)⁻¹)) (arithmeticAction_1 (g i l) y) ^ k * A' * tensor_valuation_bound)
  · have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ _))).2 (fun _ h => h.1 ⟨(l, y), u, v⟩) hx
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, smul_dotProduct, sub_dotProduct] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (s0 _))
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8
