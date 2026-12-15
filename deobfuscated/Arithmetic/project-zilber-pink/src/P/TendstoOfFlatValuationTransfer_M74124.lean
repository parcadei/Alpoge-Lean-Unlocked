import P.AffineRelationSystem_M91453
import P.GaloisRigidEquationsOfEmbeddingParamet_M48400

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Ab
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation)

def integral_matrix_polynomial_bound (g M : ℕ) : Prop := ∀ D₀ n q p b c₁, valuative_differential_condition D₀ → ContainsSpecialLinear_1 D₀ → 0 < b → 0 < p → analytic_polynomial_bound_3 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι B B → IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → Sig_100 D Γ B → d ≤ B →
    FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d → EmbeddingParameters D τ M p b 𝒥 Γ B c₁ → GaloisRigidEquations D τ M p b 𝒥 Γ B c 1 k
def galois_rigidity_of_affine_lie_morphisms (g M : ℕ) : Prop := ∀ q p b c₁, 0 < b → analytic_polynomial_bound_3 g M b → local_section_map_property fun c D B _ t => ∀ r τ 𝒥 Γ k,
  IterateGrowthBounds (g := g) D 1 r τ B q → EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → Sig_100 D Γ B → EmbeddingParameters D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, AffineLieMorphism D B' (t i) l → GaloisRigidEquations D τ M p b 𝒥 Γ (B + B') c₁ l k) → GaloisRigidEquations D τ M p b 𝒥 Γ B c 1 k
def level_growth_condition (n g N : ℕ) : Prop := ∀ (D : IsHypersurfacePresentation) l r τ B q (p b : ℕ) 𝒥, D.n ≤ n → valuative_differential_condition D → IterateGrowthBounds (g := g) D l r τ B q →
  (∃ H φ z, RationalLieEmbedding D l H φ z) → rational_matrix_point_condition b p D l τ 𝒥 → EvenAutomorphicFunctionConditions D l τ (N * p) (N * b) (𝒥 ^ N)
variable {D₀ : IsHypersurfacePresentation} {y₀ : complex_coordinate_condition D₀.n ℝ} {t₀ : Fin 2 → transform_compatible D₀.n ℚ} (W : CompatibleLevelOperators D₀ t₀)
def matrix_transform_bound {g : ℕ} {D : IsHypersurfacePresentation} (i : Fin 2) (α : Matrix (Fin D.n) (Fin D₀.n) ℚ) (l : transform_compatible D.n ℚ) (τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g) (X c : ℕ) : Prop :=
  ∀ H φ ι' s B' j l', RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation α (W.c i)) → rational_matrix_bound_2 1 φ → φ * ι' = α * W.φ i → bounded_presentation_embedding (W.H i) H ι' B' B' → determinant_product_equations H ι' (W.s i) s →
    AffineLieMorphism H B' (s j) l' → ∃ d ≤ (X + B' + 2) ^ c, FilteredValuationUnit D l τ D.norm_kronecker_eq_mul ((fun x => aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation α (W.c i)) '' ThetaLevelHypotheses H (bifiltration_and_deriv_compatibility_of_over l')) d

variable (differential_integral_condition_of_trace : integral_differential_condition_3) (exp_smul_mem_of_tendsto : integral_differential_hypothesis_1) (integral_bound_of_differential_data : derivative_integral_condition) (C : CutOutInWeight_1 D₀ y₀ t₀) (n : ℕ)
include differential_integral_condition_of_trace exp_smul_mem_of_tendsto integral_bound_of_differential_data C
theorem tendsto_of_flat_valuation_transfer (i : Fin 2) : ∃ π > 0, ∀ g M N q a b c, integral_matrix_polynomial_bound g M → galois_rigidity_of_affine_lie_morphisms g M → level_growth_condition n g N → 0 < N → 0 < a → 0 < b → analytic_polynomial_bound_3 g M (N * b) → ∃ e,
    ∀ D ι X (t : Fin 2 → _) α l r τ 𝒥 M' k, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → LieEndomorphismCompatibility D X α → l * α = α * t i → 0 < M' →
      M' ≤ X → AffineRelationSystem (g := g) M N b c (π * a) q D l r τ 𝒥 (D.norm_kronecker_eq_mul M') X → matrix_transform_bound W i (α * ι) l τ X c →
        GaloisRigidEquations D τ M (N * (π * a)) (N * b) (𝒥 ^ N) (D.norm_kronecker_eq_mul M') X e l k := by
  obtain ⟨u₀, C', u₁⟩ := W.ok i
  obtain ⟨q₁, p₁, p₁', def_101, ist_100, d1⟩ := exists_prime_le_of_derivative_det_not_mem differential_integral_condition_of_trace exp_smul_mem_of_tendsto integral_bound_of_differential_data C.exists_limit_polynomial_system.1 (C.inv i).1 (C.inv i).2.1 u₀ n
  choose H₀ φ₀ z₀ u₁ using u₁
  choose q₂ p₂ p₂' matrix_criterion_of_valuation_reduction parameter_product_le_1 d2 using fun j => exists_prime_le_of_derivative_det_not_mem differential_integral_condition_of_trace exp_smul_mem_of_tendsto integral_bound_of_differential_data C'.exists_limit_polynomial_system.1 (C'.inv j).1 (C'.inv j).2.1 (u₁ j) n
  have pp := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => matrix_criterion_of_valuation_reduction j
  refine ⟨p₁ * ∏ j, p₂ j, mul_pos def_101 pp, fun g M N q a b c dyadic_quadratic_valuation_bound split_frame_polynomial_bound cartan_sum_bracket_generators is_compatible_lie_extension a0 exi_122 combine_algebra_blocks => ?_⟩
  choose a₂ complex_linear_part_basis using fun j => (((Finset.dvd_prod_of_mem p₂ (Finset.mem_univ j)).mul_right a).mul_left p₁')
  have a1 : ∀ j, 0 < a₂ j := fun j => Nat.pos_of_mul_pos_left (complex_linear_part_basis j ▸ mul_pos ist_100 (mul_pos pp a0))
  obtain ⟨e₁, d1⟩ := d1 g q c
  choose e₂ d2 using fun j => d2 j g (q * q₁) e₁
  choose m dyadic_quadratic_valuation_bound using fun j => dyadic_quadratic_valuation_bound (H₀ j) n (q * q₁ * q₂ j) (N * (p₂' j * a₂ j)) (N * b) (e₂ j) (u₁ j).hom.1 (exi_138 C'.exists_limit_polynomial_system.1 C'.exists_limit_polynomial_system.2.1 (u₁ j))
    (mul_pos is_compatible_lie_extension exi_122) (mul_pos is_compatible_lie_extension (mul_pos (parameter_product_le_1 j) (a1 j))) combine_algebra_blocks
  obtain ⟨v, wed_100⟩ := trace_power_bound (.X + (2 * .X + 2) ^ c * .X)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at wed_100
  obtain ⟨e₃, _, -, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound (q * q₁) (N * (p₁' * ((∏ j, p₂ j) * a))) (N * b) (e₁ + ∑ j, (v + 2) * ((e₂ j + 2) * m j)) (mul_pos is_compatible_lie_extension exi_122)
    combine_algebra_blocks _ _ _ C' n
  refine ⟨(e₁ + 2) * e₃, fun D ι X t α l r τ 𝒥 M' k s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep ex ia la M0 MX o matrix_transform_bound_mono_1 => ?_⟩
  rw [mul_assoc p₁] at o ⊢
  obtain ⟨H, φ, ι', r', h_arg_12912, Γ', u, f1, f2, hn, x1, h_loc_19123, -, o', g1, up⟩ :=
    d1 M N b _ D ι X _ α l l r τ 𝒥 _ s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep (fun _ => ex i) ia la (.inl rfl) o
  generalize (X + 2) ^ e₁ = Y at *
  obtain ⟨t', ex'⟩ := integral_derivative_bound_holds _ H ι' _ _ (W.s i) C'.exists_limit_polynomial_system.1 u.hom.1 h_loc_19123 fun j => (C'.inv j).2.2.1
  refine up k e₃ (split_frame_polynomial_bound H ι' Y t' u.hom.1 hn h_loc_19123 ex' r' _ _ Γ' k o'.commuting_span_involution_bound (cartan_sum_bracket_generators H 1 r' _ _ _ _ _ _ hn u.hom.1 o'.commuting_span_involution_bound ⟨_, _, _, closed_of_homogeneous_reparametrization u.hom.1⟩ o'.galois_valuation_estimate)
    o'.lv (o'.mono le_rfl (Nat.le_add_right _ _)).exists_homogeneous_of_bounded_polynomial fun j B l' affine_lie_morphism_of_torsion_fixed => ?_)
  obtain ⟨d, dl, d0, matrix_transform_bound_mono_1⟩ := matrix_transform_bound_mono_1 H φ ι' t' (Y + B) j l' u f1 f2 (theta_separation_mono h_loc_19123 (by omega)) ex' (affine_lie_morphism_mono_1 affine_lie_morphism_of_torsion_fixed (by omega))
  have h1 := wed_100 (Y + B)
  have h2 : d * M' ≤ (2 * (Y + B) + 2) ^ c * (Y + B) := Nat.mul_le_mul (dl.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  obtain ⟨α', h_arg_5018, la'⟩ := affine_lie_morphism_mono_1 affine_lie_morphism_of_torsion_fixed (show B ≤ (Y + B + 2) ^ v by omega)
  rw [complex_linear_part_basis j] at o' ⊢
  obtain ⟨G, χ, ι₂, r₂, h_arg_12158, Γ₂, w, -, -, adjoin_image_eq_top_of_base_change, deformed_anticommutator, h_arg_2458, rel_index_eq_map_mul_ker, o₂, g2, h_arg_2050⟩ := d2 j M N b _ H ι' _ _ α' l' 1 r' _ h_arg_12912 Γ' u.hom.1 hn
    (theta_separation_mono h_loc_19123 (by omega)) (fun _ => ex' j) h_arg_5018 la' (.inr rfl) (o'.mono (by omega) le_rfl)
  refine galois_rigid_equations_mono (h_arg_2050 k _ (dyadic_quadratic_valuation_bound j G ι₂ r₂ _ _ _ Γ₂ (d * M') k w.hom.1 adjoin_image_eq_top_of_base_change h_arg_2458 o₂.commuting_span_involution_bound (cartan_sum_bracket_generators G 1 r₂ _ _ _ _ _ _ adjoin_image_eq_top_of_base_change w.hom.1 o₂.commuting_span_involution_bound
    ⟨_, _, _, closed_of_homogeneous_reparametrization w.hom.1⟩ o₂.galois_valuation_estimate) o₂.lv (by omega) ⟨mul_pos d0 M0, fun K K0 prime_level_subgroup_1 x hx x' hx' δ cg e => ?_⟩ o₂.exists_homogeneous_of_bounded_polynomial)) le_rfl
      ((Finset.single_le_sum (f := fun j => (v + 2) * ((e₂ j + 2) * m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _))
  have fx := fun x hx => w.prime_degree_bounds_map_cast_int_matrix.le ⟨x, hx, rfl⟩
  obtain ⟨γ, m1, c1, a1, a2, a3⟩ := matrix_transform_bound_mono_1 (M' * K) (mul_pos M0 K0) (prime_level_subgroup_1.mul_left _) _ ⟨_, fx x hx, rfl⟩ _ ⟨_, fx x' hx', rfl⟩ δ
    (mul_assoc d M' K ▸ cg) e
  obtain ⟨γ', dot_product_singleton_words, evr_100⟩ := g1 γ (generated_le_of_subset (dvd_mul_right _ _) m1) c1
  have inj : ∀ {D H : IsHypersurfacePresentation} {l φ z}, RationalLieEmbedding D l H φ z → Function.Injective fun x => aeval_eq_zero_iff_of_prime_relation φ x + z := fun u =>
    let ⟨_, k⟩ := exists_analytic_local_left_inverse u; Function.LeftInverse.injective (g := fun x => aeval_eq_zero_iff_of_prime_relation _ x + _) k
  obtain ⟨γ₂, ad_cube_apply_eq_ad_apply, blm_100⟩ := g2 γ' dot_product_singleton_words (adjoint_commutator_estimate u.hom.1 rel_index_eq_map_mul_ker.1 rel_index_eq_map_mul_ker.2 (o'.lv.1 dot_product_singleton_words) ((inj u).image_injective (by
    rw [← a1, Set.image_image, Set.image_image]; simp only [evr_100])) (fx x hx))
  refine ⟨γ₂, ad_cube_apply_eq_ad_apply, by rw [mul_one, one_mul], (algebraic_adjoin_of_dimension_gap (o₂.lv.1 ad_cube_apply_eq_ad_apply)).2, inj w (inj u ?_), fun y hy => ?_⟩
  · exact (congrArg (aeval_eq_zero_iff_of_prime_relation φ · + _) (blm_100 x)).trans ((evr_100 _).trans a2)
  · exact (congrArg τ ((congrArg (aeval_eq_zero_iff_of_prime_relation φ · + _) (blm_100 y)).trans (evr_100 _))).trans (a3 _ (u.prime_degree_bounds_map_cast_int_matrix.le ⟨_, (fx y hy.1).1, rfl⟩))

theorem gen (cn : smooth_continuity_condition_2) (mu : field_polynomial_compatibility_1) (split_frame_polynomial_bound : differential_integrality_property) (analytic_of_finite_condition : valuative_descent_condition) (adjoint_weight_integral_criterion : integral_differentiability_condition_1) (analytic_polynomial_condition_of_reduction : analytic_growth_hypothesis_1) (differential_integral_of_submodule_bounds : integral_differential_condition_2) (dyadic_quadratic_valuation_bound : U.galois_rigid_equations_of_embedding_parameters) (inr : iterate_growth_polynomial_condition)
    (c g : ℕ) (q : ℚ) : ∃ w > 0, ∃ e : ℕ, ∀ η D ι X t B (α : Fin 2 → transform_compatible D.n ℚ → transform_compatible D.n ℚ) (r : Fin 2 → transform_compatible D.n ℚ → Fin D.n → upper_half_plane_relation g ℚ)
      (τ : Fin 2 → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → WittCoordinateLift g) M k T, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → 0 < M → 3 ∣ M →
      (∀ l T x, (∀ i, AffineLieMorphism D B (t i) (l i)) → paired_transform_approximation D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η T l x → ∃ φ, level_period_relation ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) →
      (∀ i l, AffineLieMorphism D B (t i) l → LieEndomorphismCompatibility D B (α i l) ∧ l * α i l = α i l * t i ∧ IterateGrowthBounds D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧
        (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ T y, aeval_eq_zero_iff_of_prime_relation l y = y → WronskianValuationBounds D T y → ∃ φ, level_period_relation ((X + B + T + 2) ^ c) (τ i l y)
          (τ i (pairing_condition_of_abs_det_le γ * l * pairing_condition_of_abs_det_le γ⁻¹) (arithmeticAction_1 γ y)) φ) ∧ matrix_transform_bound W i (α i l * ι) l (τ i l) (X + B) c) →
      ∀ β : ℝ, ((X + M + k + B + T + 2 : ℕ) : ℝ) ^ e ≤ β → ∃ F, Inv_100 D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η (D.norm_kronecker_eq_mul M) B T (w * k) β F := by
  choose π h_loc_21154 one using tendsto_of_flat_valuation_transfer W differential_integral_condition_of_trace exp_smul_mem_of_tendsto integral_bound_of_differential_data C n
  obtain ⟨M₀, m0, h⟩ := polynomial_backward_orbit_and (polynomial_backward_orbit_and (mu g) (differential_integral_of_submodule_bounds g)) (polynomial_backward_orbit_and (dyadic_quadratic_valuation_bound g) (inr g))
  obtain ⟨⟨⟨⟨b₁, evr_100, combine_algebra_blocks⟩, -⟩, differential_integral_of_submodule_bounds⟩, dyadic_quadratic_valuation_bound, inr⟩ := h M₀ m0 dvd_rfl
  obtain ⟨p₀, b₀, p0, exi_122, analytic_of_finite_condition⟩ := analytic_of_finite_condition n g q
  obtain ⟨N, is_compatible_lie_extension, adjoint_weight_integral_criterion⟩ := adjoint_weight_integral_criterion n g
  replace adjoint_weight_integral_criterion : level_growth_condition n g N := fun D l r τ B q p b 𝒥 a s h u ⟨v, C, C0, e⟩ => adjoint_weight_integral_criterion D l r τ B q p b 𝒥 C a s h v u C0 e
  have pp := mul_pos evr_100 (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => h_loc_21154 j)
  choose a complex_linear_part_basis using fun j => (((Finset.dvd_prod_of_mem π (Finset.mem_univ j)).mul_left b₁).mul_left p₀)
  replace combine_algebra_blocks : analytic_polynomial_bound_3 g M₀ (N * (b₀ * (b₁ * ∏ j, π j))) := fun δ s τ u v w => by
    rw [show N * (b₀ * (b₁ * ∏ j, π j)) = b₁ * (N * b₀ * ∏ j, π j) by ring, ← mul_assoc, pow_mul, combine_algebra_blocks δ s τ u v w, ← pow_mul]
  generalize b₁ * ∏ j, π j = ε at *
  have p1 := mul_pos p0 pp
  obtain ⟨c₁, analytic_polynomial_condition_of_reduction⟩ := analytic_polynomial_condition_of_reduction (N * (p₀ * ε)) (N * (b₀ * ε)) n g q
  obtain ⟨c₂, differential_integral_of_submodule_bounds⟩ := differential_integral_of_submodule_bounds n q (N * (p₀ * ε)) (N * (b₀ * ε)) c₁
  choose e one using fun i => one i g M₀ N q (a i) (b₀ * ε) ((c + 2) * c₂ + c) dyadic_quadratic_valuation_bound inr adjoint_weight_integral_criterion is_compatible_lie_extension (Nat.pos_of_mul_pos_left (complex_linear_part_basis i ▸ p1))
    (mul_pos exi_122 pp) combine_algebra_blocks
  simp only [← complex_linear_part_basis] at one
  obtain ⟨u, hu⟩ := trace_power_bound (.X + .X ^ n ^ 2 + (.X + 2) ^ c)
  obtain ⟨v, wed_100⟩ := trace_power_bound ((.X + 1) * ((.X + 2) ^ u + .X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i))
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hu wed_100
  refine ⟨_, mul_pos is_compatible_lie_extension p1, v, fun η D ι X t B α r τ M k T s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep ex M0 lie_word_functional_list norm_lt_one_of_trace_bounds pl β hβ => ?_⟩
  obtain ⟨Y, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ : ∃ Y, X + M + B ≤ Y ∧ M ^ D.n ^ 2 ≤ Y ∧ (X + B + 2) ^ c ≤ Y ∧
      ∀ j ≤ k + 1, ∀ f ≤ (c + 2) * c₂ + c + ∑ i, e i, (j : ℝ) * ((Y : ℝ) + T + k + 2) ^ f ≤ β := by
    have := hu (X + M + B)
    refine ⟨(X + M + B + 2) ^ u, by omega, le_trans (by gcongr <;> omega) (show (X + M + B) ^ n ^ 2 ≤ _ by omega),
      le_trans (by gcongr; omega) (show (X + M + B + 2) ^ c ≤ _ by omega), fun j a f b => le_trans ?_ hβ⟩
    have : (X + M + B + 2) ^ u ≤ (X + M + k + B + T + 2) ^ u := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast le_trans (by gcongr ?_ * ?_ ^ ?_ <;> omega) (wed_100 (X + M + k + B + T))
  obtain ⟨B₀, fr⟩ := valuation_comparison_of_linear_forms (D := D)
  have commuting_span_involution_bound := fun i l h => iterate_growth_bounds_mono (pl i l h).2.2.1 cubic_parameter_bound
  have h_loc_19123 := theta_separation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (show X ≤ Y by omega)
  have : ∀ i l, AffineLieMorphism D B (t i) l → ∃ 𝒥, rational_matrix_point_condition (b₀ * ε) (p₀ * ε) D l (τ i l) 𝒥 ∧ (∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), (𝒥 ^ N) y ≠ 0) ∧
      ∀ T y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D T y → ∀ T' ≥ (Y + T + 2) ^ c₁,
        differential_growth_estimate D (τ i l) B₀ (N * (p₀ * ε)) (N * (b₀ * ε)) (𝒥 ^ N) y T' ((T' + 2) ^ c₁) := fun i l h => by
    obtain ⟨𝒥, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := analytic_of_finite_condition D l _ _ _ exi_145 s (commuting_span_involution_bound i l h)
    obtain ⟨_, _, ld⟩ := differential_integral_condition_of_trace D₀ _ _ _ _ C.exists_limit_polynomial_system.1 (C.inv i).1 (C.inv i).2.1 (W.ok i).1 n
    obtain ⟨H, φ, -, u, -⟩ := ld D ι X _ B _ l s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep (fun _ => ex i) (pl i l h).1 (pl i l h).2.1
    have galois_valuation_estimate : ∀ ζ : ℂ, ζ ≠ 0 → rational_matrix_point_condition (b₀ * ε) (p₀ * ε) D l (τ i l) fun x => ζ * 𝒥 x ^ ε := fun ζ z =>
      ⟨differentiable_point_germ_mul_1 ((intertwining_condition D).algebraMap_mem ζ).1 derivation_coordinate_eq_sum ε, ‖ζ‖ ^ 2, by positivity, fun y m => by
        rw [pow_mul, pow_mul, ← deriv_eq_sub_base_value y m, norm_mul, norm_pow]; ring⟩
    obtain ⟨σ, h_loc_2974, evaluate_at⟩ := analytic_polynomial_condition_of_reduction D l _ _ Y exi_145 s h_loc_19123.2.2.2.2.1 (commuting_span_involution_bound i l h) _ B₀ fr (adjoint_weight_integral_criterion D l _ _ _ _ _ _ _ exi_145 s (commuting_span_involution_bound i l h) ⟨H, φ, _, u⟩
      (galois_valuation_estimate 1 one_ne_zero))
    obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq σ is_compatible_lie_extension
    have z := ne_zero_pow is_compatible_lie_extension.ne' h_loc_2974
    obtain ⟨_, _, -, -, sg⟩ := (commuting_span_involution_bound i l h).exists_common_valuation_denominator
    refine ⟨_, galois_valuation_estimate ζ z, fun y m => pow_ne_zero N (mul_ne_zero z (pow_ne_zero _ fun o => (pow_pos (sg y m).1.2.det_pos b₀).ne (by
      rw [← deriv_eq_sub_base_value y m, o]; simp))), ?_⟩
    simpa only [Pi.pow_def, mul_pow, one_mul] using evaluate_at
  choose! 𝒥 galois_valuation_estimate eventually_eq_of_equal_invariants evaluate_at using this
  have exists_scalar_transform_of_homogeneous : ∀ i i' l l' γ T y φ, AffineLieMorphism D B (t i) l → AffineLieMorphism D B (t i') l' → γ ∈ D.norm_kronecker_eq_mul 3 → aeval_eq_zero_iff_of_prime_relation l y = y → aeval_eq_zero_iff_of_prime_relation l' (arithmeticAction_1 γ y) = arithmeticAction_1 γ y → GermExpressionBound D T y →
      level_period_relation ((X + B + T + 2) ^ c) (τ i l y) (τ i' l' (arithmeticAction_1 γ y)) φ → bounded_complex_family ((Y + T + 2) ^ ((c + 2) * c₂ + c)) (Sum.elim
        (valuation_bound_weighted_family D (τ i' l') M₀ (N * (b₀ * ε)) (𝒥 i' l' ^ N) (arithmeticAction_1 γ y)) (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ (N * (p₀ * ε)) •
          valuation_bound_weighted_family D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y)) := fun i i' l l' γ T y φ h h' m f f' sp is => by
    have o : (X + B + T + 2) ^ c ≤ (X + B + T + 2) ^ c + (Y + T) := Nat.le_add_right _ _
    refine bounded_complex_family_of_proportional (differential_integral_of_submodule_bounds D l l' _ _ _ _ ((X + B + T + 2) ^ c + (Y + T)) B₀ _ _ γ φ y exi_145 s (theta_separation_mono h_loc_19123 (by omega)).2.2.2.2.1 fr
      (iterate_growth_bounds_mono (commuting_span_involution_bound i l h) (by omega)) (iterate_growth_bounds_mono (commuting_span_involution_bound i' l' h') (by omega)) m f f' (germ_bound_of_dvd sp (by omega)) ⟨is.1, is.2.1.imp fun _ a =>
        ⟨a.1, a.2.1.trans o, a.2.2⟩, is.2.2.1.trans (Nat.cast_le.2 o), is.2.2.2⟩ (eventually_eq_of_equal_invariants i l h y ⟨sp.1.1, f⟩)
      (eventually_eq_of_equal_invariants i' l' h' _ ⟨(germ_bound_arithmetic_action m sp).1.1, f'⟩) fun T' a => ?_) ?_ one_ne_zero one_ne_zero fun _ => rfl
    · replace a := (Nat.pow_le_pow_left (show Y + T + 2 ≤ _ by omega) c₁).trans a
      exact ⟨evaluate_at i l h T y f sp T' a, evaluate_at i' l' h' T _ f' (germ_bound_arithmetic_action m sp) T' a⟩
    · exact_mod_cast hom_100 (t := Y + T) (Nat.pow_le_pow_left (show X + B + T + 2 ≤ _ by omega) c) (Nat.zero_le _) le_rfl (Nat.le_add_right _ c)
  have exi_119 := generated_le_of_subset (D := D) lie_word_functional_list
  have ok : ∀ i l, AffineLieMorphism D B (t i) l → AffineRelationSystem M₀ N (b₀ * ε) ((c + 2) * c₂ + c) (p₀ * ε) q D l (r i l) (τ i l) (𝒥 i l) (D.norm_kronecker_eq_mul M) Y :=
    fun i l h => ⟨commuting_span_involution_bound i l h, galois_valuation_estimate i l h, (field_tower_polynomial_criterion M0 lie_word_functional_list).imp_right (.imp_right (le_trans' deformed_anticommutator)), fun γ m a T y f sp => by
      obtain ⟨φ, is⟩ := (pl i l h).2.2.2.1 γ (exi_119 m) T y f sp.1
      have := (action_mem_conjugate_level (exi_119 m) ⟨sp.1.1, f⟩).2
      rw [lie_target_unique a] at is this
      exact exists_scalar_transform_of_homogeneous i i l l γ T y φ h h (exi_119 m) f this sp is⟩
  choose exists_integral_regular_representation coordinate_bounds_of_congruences using fun x : SiegelGeometry.FiniteRelationWitnesses g M₀ → ℂ => show ∃ a, x ≠ 0 → a ≠ 0 ∧ ∃ j, a = x j from
    (em (x = 0)).elim (fun o => ⟨0, absurd o⟩) fun o => (Function.ne_iff.1 o).elim fun j h => ⟨_, fun _ => ⟨h, j, rfl⟩⟩
  replace coordinate_bounds_of_congruences := fun i l h y f (sp : GermExpressionBound D T y) => coordinate_bounds_of_congruences (valuation_bound_weighted_family D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) fun o =>
    ((ok i l h).fr 1 (one_mem _) (by simp [pairing_condition_of_abs_det_le]) T y f sp).1 (by
    rw [analytic_on_complex_ball.P.one_matrix_action, o]; simp)
  have differential_criterion_of_chordal_bounds := (mul_le_mul_of_nonneg_left (add_two_pow_mono (by positivity) (le_add_of_nonneg_right k.cast_nonneg) le_rfl) k.cast_nonneg).trans
    (delta_le_initial_mul_pow_two k (by omega) _ (Nat.le_add_right _ _))
  refine ⟨fun i l y => exists_integral_regular_representation (valuation_bound_weighted_family D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) ^ k, fun l x h kt => ?_, fun i l h => ?_⟩
  · obtain ⟨φ, is⟩ := norm_lt_one_of_trace_bounds l T x h kt
    have := exists_scalar_transform_of_homogeneous 0 1 _ _ 1 T x φ (h 0) (h 1) (one_mem _) (kt.2.1 0) (by rw [analytic_on_complex_ball.P.one_matrix_action, kt.2.1]) kt.1 (by rwa [analytic_on_complex_ball.P.one_matrix_action])
    rw [analytic_on_complex_ball.P.one_matrix_action, show local_parameter D 1 = 1 from matrix_lift_one, automorphy_factor_one cn kt.1.1.1, one_pow, one_smul] at this
    have o := fun i => coordinate_bounds_of_congruences i _ (h i) x (kt.2.1 i) kt.1
    exact bounded_family_of_powers this k differential_criterion_of_chordal_bounds (Function.ne_iff.2 ⟨0, pow_ne_zero _ (o 0).1⟩) (Fin.forall_fin_two.2
      ⟨(o 0).2.elim fun j a => ⟨.inr j, congrArg (· ^ k) a⟩, (o 1).2.elim fun j a => ⟨.inl j, congrArg (· ^ k) a⟩⟩)
  obtain ⟨ist_101, ite_101, -, ite_102, fou_104⟩ := pl i l h
  obtain ⟨m, o, φ, sp, hφ⟩ := one i D ι Y t _ l _ _ _ M k s exi_145 h_loc_19123 ex ⟨ist_101.1, ist_101.2.1, matrix_condition_mono ist_101.2.2 (by omega)⟩ ite_101 M0 (by omega) (ok i l h)
    fun H φ ι' s B' j l' a b d e f h => (fou_104 H φ ι' s B' j l' a b d e f h).imp fun _ => .imp_left (le_trans' (by gcongr <;> omega))
  have index_le_threshold := delta_le_initial_mul_pow_two 1 (by omega) _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  refine ⟨m, φ, le_trans (by exact_mod_cast o.trans (by rw [one_mul]; gcongr; omega)) index_le_threshold, sp, fun y f s' => ?_⟩
  obtain ⟨n1, j, a⟩ := coordinate_bounds_of_congruences i l h y f s'
  refine ⟨pow_ne_zero _ n1, bounded_family_of_powers (hφ T y f s') 1 index_le_threshold (Function.ne_iff.2 ⟨none, pow_ne_zero _ n1⟩) ?_, fun γ m => ?_⟩
  · rintro (_ | j')
    exacts [⟨.inl j, (congrArg (· ^ k) a).trans (pow_one _).symm⟩, ⟨.inr j', (pow_one _).symm⟩]
  obtain ⟨ψ, is⟩ := ite_102 γ (exi_119 m) T y f s'.1
  have h' := affine_lie_morphism_conj A.exists_generic_point_of_prime split_frame_polynomial_bound s (exi_119 m) h
  have f' := (action_mem_conjugate_level (exi_119 m) ⟨s'.1.1, f⟩).2
  obtain ⟨power_growth_estimate_of_le_pow, j', a'⟩ := coordinate_bounds_of_congruences i _ h' _ f' (germ_bound_arithmetic_action (exi_119 m) s')
  exact bounded_family_of_powers (exists_scalar_transform_of_homogeneous i i _ _ γ T y ψ h h' (exi_119 m) f f' s' is) k differential_criterion_of_chordal_bounds (Function.ne_iff.2 ⟨0, pow_ne_zero _ power_growth_estimate_of_le_pow⟩) (Fin.forall_fin_two.2
    ⟨⟨.inl j', congrArg (· ^ k) a'⟩, .inr j, (congrArg₂ (· * · ^ k) (pow_mul _ _ _) a).trans (mul_pow _ _ _).symm⟩)

omit C in
theorem valuation_bound_of_trace_nondegeneracy (cn : smooth_continuity_condition_2) (mu : field_polynomial_compatibility_1) (split_frame_polynomial_bound : differential_integrality_property) (integral_differential_of_frame_bound : integral_differential_condition_4) (analytic_of_finite_condition : valuative_descent_condition) (adjoint_weight_integral_criterion : integral_differentiability_condition_1) (analytic_polynomial_condition_of_reduction : analytic_growth_hypothesis_1) (differential_integral_of_submodule_bounds : integral_differential_condition_2) (dyadic_quadratic_valuation_bound : U.galois_rigid_equations_of_embedding_parameters)
    (inr : iterate_growth_polynomial_condition) : differential_integrality_condition_2 := fun D₀ y₀ t₀ cr n => by
  obtain ⟨W, integral_differential_of_frame_bound⟩ := integral_differential_of_frame_bound D₀ y₀ t₀ cr
  obtain ⟨c, q, η, eta_pos, integral_differential_of_frame_bound⟩ := integral_differential_of_frame_bound n
  obtain ⟨_, _, _, _, _, _, C⟩ := cr
  choose w wei_121 e h using fun g => gen W differential_integral_condition_of_trace exp_smul_mem_of_tendsto integral_bound_of_differential_data C.cut n cn mu split_frame_polynomial_bound analytic_of_finite_condition adjoint_weight_integral_criterion analytic_polynomial_condition_of_reduction differential_integral_of_submodule_bounds dyadic_quadratic_valuation_bound inr c g q
  have p := Finset.prod_pos fun g (_ : g ∈ Finset.range (c + 1)) => wei_121 g
  refine ⟨(∏ g ∈ Finset.range (c + 1), w g + 1 + 2) * ∑ g ∈ Finset.range (c + 1), e g, ⟨_, η⟩, ⟨p, eta_pos⟩,
    fun D ι X t s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep ex M k B T M0 lie_word_functional_list => ?_⟩
  obtain ⟨g, gc, α, r, τ, norm_lt_one_of_trace_bounds, pl⟩ := integral_differential_of_frame_bound D ι X t B s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep ex
  replace gc := Finset.mem_range_succ_iff.2 gc
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem w gc
  have l : u ≤ ∏ g ∈ Finset.range (c + 1), w g := Nat.le_of_dvd p (Dvd.intro_left _ hu.symm)
  have := hom_100 (x := u * k) (t := X + M + k + B + T) (by
    rw [pow_succ]; exact Nat.mul_le_mul (l.trans (translated_subobject_le _ _)) (by omega)) (Nat.zero_le _) le_rfl (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) gc))
  refine (congrArg (fun a => ∃ F, Inv_100 D _ t η _ B T a _ F) ((congrArg (· * k) hu).trans (mul_assoc _ _ _))).mpr
    (h g η D ι X t B α r τ M (u * k) T s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep ex M0 lie_word_functional_list norm_lt_one_of_trace_bounds pl _ (le_trans ?_ (this.trans_eq (by push_cast; rfl))))
  exact_mod_cast Nat.pow_le_pow_left (by omega) _

end finite_scale_index.is_adjoint_weight_basis.Ab
