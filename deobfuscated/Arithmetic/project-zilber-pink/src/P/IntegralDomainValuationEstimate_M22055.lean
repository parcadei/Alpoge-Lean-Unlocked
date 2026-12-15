import P.ExistsExponentialCountingParameters_M12285
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.DeterminantEquationsOfSpecialLinear_M71022
import P.IntermediateFieldDescent_M98796
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.PolynomialSpan_3
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.L finite_scale_index.PadicLieComparison.Q Filter Topology
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Lie (ProductFieldAutomorphism)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {q c : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ} {Z a z : complex_coordinate_condition s.s.N ℂ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l}
  {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ} {N M : ℕ} {θ : transform_compatible D.n ℚ} {K : IntermediateField ℚ ℂ} {g : integral_matrix_polynomial_bound.IntegerRingDomain C s.s K N} {ξ : g.R →+* ℂ}
open W (BoundedAlgebraicInteger)
open analytic_slice_decomposition (algebra_bound_mono quadratic_add_rat_smul matrix_product_eq_neg_reverse tangent_size_of_bounded_integer)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
end
theorem exists_weighted_irreducibility_bound (c₁ c₂ c₃ : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds c₁).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds c₂).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds c₃))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => le_pow_of_le_pow_of_le h (pow_le_pow_mul_1 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (zero_free_polydisc_add h (u.trans_eq (pow_one X).symm) (zero_free_polydisc_add h (zero_free_polydisc_add h (v.trans_eq (pow_one X).symm) w) (pow_le_pow_mul_1 (by positivity)
      (zero_free_polydisc_add h (zero_free_polydisc_add h (v.trans_eq (pow_one X).symm) (zero_free_polydisc_add h (zero_free_polydisc_add h (pow_le_pow_mul_1 n.cast_nonneg w) (pow_le_pow_mul_1 n.cast_nonneg w)) (pow_le_pow_mul_1 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem integral_domain_valuation_estimate {S : DerivationEmbeddingInvariance} (analytic_bound_of_arithmetic_data : indexed_polynomial_row.polynomial_degree_relation_condition S) (successor_field_condition : indexed_polynomial_row.polynomial_degree_hypothesis_5) (transform_polynomial_pair : local_bounded_lie_filtration_condition) (embed_doubled_index : intermediate_field_descent) (fl : intermediate_field_descent_condition_1) (augmented_inverse_family : number_field_extension_condition_14) (cr : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D)
    (g : integral_matrix_polynomial_bound.IntegerRingDomain (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds s).eve_100 ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds g).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds c₁))))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c₂ : ℕ) => ∀ ξ y (E : DifferentialGeneratingSystem s D) k η U t Λ
    (q c : transform_compatible s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.power_series_evaluation_condition ξ y E → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → root_lattice_data s U t y Λ (q * E) → D.subalgebra_compatibility U B → ProductFieldAutomorphism s.H.L q → RingBifiltration s.H s.μ q →
    WeightedPullbackData D D n θ → trdeg_of_independent_coordinate_polynomials θ y = y → E * intermediate_field_of_polynomial_hypotheses θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : complex_coordinate_condition s.s.N (MvPowerSeries (Fin (det_linear_evaluations_eq_det_mul_det s Λ)) ℂ), wit_100 s.H s.μ ⊤ W ∧ wit_100 s.H s.μ ⊤ W' ∧ wit_100 s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      RingBifiltration s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ RingBifiltration s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size (X ^ c₂) ((W i).coeff ν) ∧ tangent_size (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, analytic_bound_of_arithmetic_data⟩ := analytic_bound_of_arithmetic_data D cr
  obtain ⟨c₂, successor_field_condition⟩ := successor_field_condition D cr
  obtain ⟨c₄, c0, nu⟩ := exists_weighted_irreducibility_bound c₁ c₂ c₃
  choose ce h_loc_15278 embed_doubled_index using fun d => (embed_doubled_index d 3).ex
  choose exists_alg_equiv_of_fixed_values h_loc_15278 augmented_inverse_family using fun d => (augmented_inverse_family D _ s K N g d 3 fd).ex
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * exists_alg_equiv_of_fixed_values d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de bracket_quadratic_form_le definable_formula_exists_arrays hk f e x1 deformed_anticommutator cubic_parameter_bound => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on bracket_quadratic_form_le definable_formula_exists_arrays hk f e
  obtain ⟨tez_100, twm_100, -⟩ := transform_polynomial_pair D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := theta_coordinates_eq_ratios on
  have eta_pos := ho.1
  have com_109 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have log_product_ratio_le_matrix_bound : 2 ≤ X := by linarith
  have exists_minor_with_bounded_coordinates_1 : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n log_product_ratio_le_matrix_bound (add_nonneg com_109 eta_pos) x1 deformed_anticommutator cubic_parameter_bound
  have p := hk.1
  have analytic_bound_of_arithmetic_data := analytic_bound_of_arithmetic_data y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← twm_100] at analytic_bound_of_arithmetic_data
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size ((X ^ c₄) ^ (ce (det_linear_evaluations_eq_det_mul_det s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (det_linear_evaluations_eq_det_mul_det s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties⟩ := analytic_bound_of_arithmetic_data (fun i => .X (J (finSuccEquiv _ i))) hi ho (lie_compatible_of_small_range A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (mul_inv_eq_one_of_weighted_pullback hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := weighted_pullback_self_iff.1 hk; ⟨A, B, a, b⟩⟩ (successor_field_condition y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := finite_place_chordal_distance_properties _ (tez_100 ⟨_, polynomial_subspace_smul_1 l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, FormalPointLift (d := det_linear_evaluations_eq_det_mul_det s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine algebra_bound_mono (embed_doubled_index _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (log_product_ratio_le_matrix_bound.trans exists_minor_with_bounded_coordinates_1) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans scaled_corrections_mem_valuation_subring).trans nu)
      (fun μ => ?_) (fun i => algebra_bound_mono ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact finite_scale_index.W.IntegralLinearIndependence.mono (BinaryPolynomial_1 μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (det_linear_evaluations_eq_det_mul_det s Λ) + 1)) ^ exists_alg_equiv_of_fixed_values (det_linear_evaluations_eq_det_mul_det s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * exists_alg_equiv_of_fixed_values d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * exists_alg_equiv_of_fixed_values d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have augmented_inverse_family := fun ψ W => augmented_inverse_family (det_linear_evaluations_eq_det_mul_det s Λ) _ ξ ψ W ((log_product_ratio_le_matrix_bound.trans exists_minor_with_bounded_coordinates_1).trans (le_self_pow₀ (by linarith) (ce (det_linear_evaluations_eq_det_mul_det s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨algebra_bound_mono (augmented_inverse_family _ _ m (fun j => key (.inl j)) i ν d) b,
    algebra_bound_mono (augmented_inverse_family _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem field_bound_of_analytic_condition (ch : finite_scale_index.N.analytic_matrix_condition_17) : number_field_extension_condition_102 := by
  intro S analytic_bound_of_arithmetic_data successor_field_condition ta _ transform_polynomial_pair integral_and_residue_independent gt embed_doubled_index fl augmented_inverse_family li D G _ cr
  have admissible_polynomial_family_estimate := G.matrix_specialization_of_nonzero_coord.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ h_loc_15278 co using fun g => (integral_domain_valuation_estimate (s := G.toHomogeneousMonomialCircuit) analytic_bound_of_arithmetic_data successor_field_condition transform_polynomial_pair embed_doubled_index fl augmented_inverse_family cr g admissible_polynomial_family_estimate.fin.2.1 c₁).ex
  obtain ⟨c₃, def_100⟩ := PolynomialMethods.ArithmeticPolynomial_4.union_complexity_bound (S := (PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds G))) admissible_polynomial_family_estimate.fin.1 c₂ fun _ m => PolynomialMethods.ArithmeticPolynomial_4.normalized_inverse_of_mem_1 (g := G) m
  obtain ⟨c₄, li⟩ := li G.toHomogeneousMonomialCircuit fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := admissible_polynomial_family_estimate.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := weighted_monomial_mem (zero_free_of_series_evaluation (s := G.toHomogeneousMonomialCircuit) on)
    have a := (g_of_lefschetz_and_symmetric_operators _).exi_106.extension_condition_of_polynomial_subspace l
    exact linear_combination_kernel_trivial ch (zero_free_polydisc_of_bifiltration (zero_free_of_series_evaluation on) (eval_fixed_of_mem a).1 (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (analytic_at_det_of_entries a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := zero_free_of_series_evaluation (s := G.toHomogeneousMonomialCircuit) on
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, Λ, A⟩ := integral_and_residue_independent D _ E y p U t ge
  have bracket_quadratic_form_le := valuation_transform_of_mem_group_1 bracket_quadratic_form_le
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (exists_bounded_annihilating_polynomials ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := exists_rational_intertwiner_of_weight_vanishing T p (exists_bounded_annihilating_polynomials ge)
  have eta_pos := ho.1
  have com_109 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, tez_100, -, map_zeta_ratio_inv_action, twm_100, determinant_product_equations_of_fintype, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de bracket_quadratic_form_le.1 definable_formula_exists_arrays T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, mixed_anticommutator_eq_scaled_delta, v3, y2, f2, map_ring_bifiltration_exp_mul_exp, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (analytic_condition_of_zero_free_polydisc (zero_free_polydisc_of_bifiltration p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 log_product_ratio_le_matrix_bound ⊢
  have b := le_pow_of_le_pow_of_le log_product_ratio_le_matrix_bound le_rfl ((def_100 ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have DedekindArithmetic_10 := log_product_ratio_le_matrix_bound.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : complex_coordinate_condition G.s.N (MvPowerSeries (Fin d) ℂ)}, ProductFieldAutomorphism G.H.L q → RingBifiltration G.H G.μ q → wit_100 G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → RingBifiltration G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (g_of_lefschetz_and_symmetric_operators G.toHomogeneousMonomialCircuit).map (MvPowerSeries.C (σ := Fin d))
    have f := induced_homology_map f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.map_exp_sub_of_intertwines, G'.map_exp_sub_of_intertwines, show _ ∘ W = 0 from funext w, exists_separating_vanishing_polynomial, mul_one] at f
    exact congrFun (paired_splitting_comparison (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (g_of_lefschetz_and_symmetric_operators _) (exists_bounded_projective_scaling a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, exists_separating_vanishing_polynomial, one_mul])) i⟩
  have G' := (g_of_lefschetz_and_symmetric_operators G.toHomogeneousMonomialCircuit).map (MvPowerSeries.C (σ := Fin (det_linear_evaluations_eq_det_mul_det G.toHomogeneousMonomialCircuit ⊤)))
  obtain rfl := paired_splitting_comparison G' (siegel_arithmetic_action_mul (map_aeval_matrix (exists_bounded_projective_scaling c1) _) (G'.extension_condition_of_polynomial_subspace v1)) mixed_anticommutator_eq_scaled_delta v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ map_ring_bifiltration_exp_mul_exp)
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := (li _ Λ q W Z DedekindArithmetic_10 bracket_quadratic_form_le.1 tez_100 map_zeta_ratio_inv_action (c0 bracket_quadratic_form_le.1 definable_formula_exists_arrays map_zeta_ratio_inv_action twm_100 f1) determinant_product_equations_of_fintype f1 fun i ν d => algebra_bound_mono (h1 i ν d).1 b).1
  have analytic_at_of_local_condition := (li _ ⊤ c V Y DedekindArithmetic_10 c1 v1 mixed_anticommutator_eq_scaled_delta (c0 c1 c2 mixed_anticommutator_eq_scaled_delta v3 f2) y2 f2 fun i ν d => algebra_bound_mono (h2 i ν d).1 b).2 rfl
    fun i ν d => algebra_bound_mono (h2 i ν d).2 b
  rw [← pow_mul] at analytic_at_of_local_condition l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => algebra_bound_mono (l1 i j) (le_pow_of_le_pow_of_le log_product_ratio_le_matrix_bound le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [exists_matrix_kernel_witness gt A bracket_quadratic_form_le.1, hc, exists_square_decomposition_of_quartic]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine algebra_bound_mono (sub_eq_add_neg (c i j) _ ▸ quadratic_add_rat_smul (B' := 0) (analytic_at_of_local_condition i j) (matrix_product_eq_neg_reverse (tangent_size_of_bounded_integer ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ zero_free_polydisc_add log_product_ratio_le_matrix_bound le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]
end finite_scale_index.PadicLieComparison.PolynomialSpan_3
