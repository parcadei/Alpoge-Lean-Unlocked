import P.HomogeneousBoundOfUniqueness_M68664
import P.NormalizedInverseBranchMul_M70462
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
import P.PadicComplexValuationPartialDeriv_M64802
import P.PadicComplexValuationPartialDeriv_M03807
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.H
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101 SiegelGeometry.scalar_extension_condition_1 MvPolynomial
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses isi_100 BoundedCentralizerWitness differential_anticommutes_with_action Int compatible_level_coordinates bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2)
open smooth_action_condition_1.P (integral_linear_independence)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {l : transform_compatible D.n ℚ} {k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ}
theorem exists_uniform_power_exponents (c₀ c₁ c₂ c₃ n m : ℕ) (h : c₀ + c₁ + c₂ + c₃ + n = m) : ∃ a₁ a₂ a₃, a₁ + c₁ + a₃ + 1 ≤ (m + 9) * (m + 9) ∧
    (∀ W, 2 ≤ W → (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ ≤ W ^ a₁) ∧ (∀ W, 2 ≤ W → 2 * (2 * W) ^ c₀ * W ≤ W ^ a₂) ∧
    ∀ W, 2 ≤ W → W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) ≤ W ^ a₃ := by
  have ad : ∀ {W x y i j : ℕ}, 2 ≤ W → x ≤ W ^ i → y ≤ W ^ j → x + y ≤ W ^ (i + j + 1) := fun {W x y i j} w a b => by
    have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
    have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
    have := Nat.mul_le_mul_left (W ^ (i + j)) w
    rw [pow_succ]; omega
  have mu : ∀ {W x y i j : ℕ}, x ≤ W ^ i → y ≤ W ^ j → x * y ≤ W ^ (i + j) := fun a b => (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
  have chart_linear_comp_eq_transition : ∀ {W x i c : ℕ}, x ≤ W ^ i → x ^ c ≤ W ^ (i * c) := fun a => (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
  have co : ∀ {W c : ℕ}, 2 ≤ W → c ≤ W ^ c := fun w => (Nat.lt_pow_self w).le
  have o : ∀ W : ℕ, W ≤ W ^ 1 := fun W => (pow_one W).ge
  refine ⟨_, _, _, ?_, fun W w => ad w (chart_linear_comp_eq_transition (ad w (o W) (mu (co w) le_rfl))) (mu (mu (mu le_rfl (o W)) le_rfl) le_rfl),
    fun W w => mu (mu (co w) (chart_linear_comp_eq_transition (mu (co w) (o W)))) (o W),
    fun W w => ad w le_rfl (ad w (mu le_rfl (ad w (ad w (co w) (mu (co w) (o W))) le_rfl)) (mu (co w) (o W)))⟩
  nlinarith [Nat.mul_le_mul (show c₁ ≤ m by omega) (show c₃ ≤ m by omega)]
theorem linear_independence_of_matrix_condition (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (permuted_coordinate_valuation_gap : exists_conjugate_mem_and_affine_lie_morphism) (differential_system_pairing : polynomial_restriction_condition_1) (torsion_vanishing_of_degree_bound : polynomial_dimension_condition_4) (admissible_polynomial_family_estimate : matrix_independence_condition_5) : finite_scale_index.smooth_action_condition_1.independent_spanning_family_with_bounds := fun η eta_pos D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := permuted_coordinate_valuation_gap D₀ y₀ t₀ C n, differential_system_pairing D₀ C.exists_limit_polynomial_system.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := torsion_vanishing_of_degree_bound D₀ y₀ t₀ C n, admissible_polynomial_family_estimate η eta_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, a₂, a₃, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_uniform_power_exponents c₀ c₁ c₂ c₃ n _ rfl
  have b₀ : PolynomialMethods.FiniteVariableFamily.EtaleSolution ((PolynomialMethods.FiniteVariableFamily.hypersurface_coefficient_family D₀ y₀ t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 (PolynomialMethods.FiniteVariableFamily.Moc_103 η)))
    (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds ((c₀ + c₁ + c₂ + c₃ + n + 9) * (c₀ + c₁ + c₂ + c₃ + n + 9))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 80) := inferInstance
  refine .intro (a₁ + c₁ + a₃ + 1) (b := ⟨fun R s => Nat.le_trans p0 (b₀.le R s)⟩)
    ⟨(), trivial, fun D ι X t s hn b E Γ Y B k β F L hB h_ne_zero_720 hF => ?_⟩
  clear p0 b₀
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
    · convert smooth_action_condition_1.P.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert smooth_action_condition_1.P.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (arithmeticAction_1 (g i' l) y) * φ i' (R l) (arithmeticAction_1 (g i' l) y) q * j
    · rw [mul_zero]; exact smooth_action_condition_1.P.exists_bounded_local_ideal_expansion
  choose σ s0 s1 using fun p : {p : (Fin 2 → transform_compatible D.n ℚ) × complex_coordinate_condition D.n ℝ // (∀ i, AffineLieMorphism D B (t i) (p.1 i)) ∧ paired_transform_approximation D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, BoundedAlgebraicInteger (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => cont_diff_at_smul_fderiv_apply i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((dot_product_singleton_words i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert bounded_integer_sub (smooth_action_condition_1.P.mul (smooth_action_condition_1.P.mul (s2 0 q) (s1 1)) (t1 0)) (smooth_action_condition_1.P.mul (smooth_action_condition_1.P.mul (s2 1 q) (s1 0)) (t1 1)) using 1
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
    refine ⟨fun z => ((dot_product_singleton_words 0 l h).2 y e (germ_bound_of_dvd x adjoint_translation_formula)).1 (congrFun z none), τ, t0, fun o => smooth_action_condition_1.P.mono ?_ def_100⟩
    rcases o with _ | i
    · exact smooth_action_condition_1.P.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun mem_subfield_of_algebraic_sequence ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert bounded_algebraic_integer_sum fun q => smooth_action_condition_1.P.mul (u1.2 q) (t2 q) using 1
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
end finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8.H
