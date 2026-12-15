import P.ExistsBasisWithResidueControl_M93160
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealRepresentationCondition_M79009
import P.BoundedProductCondition_M94339
import P.PrimeIdealOfValuationTransfer_M24898
import P.RingConditionOfPrime_M25258
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_base
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation MvPolynomial
open Lie (ProductFieldAutomorphism)
open Ideal (mem_span_singleton)
def polynomial_extension_hypothesis_3 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 28)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ N, ∃ s : Finset (valuation_polynomial_data_1 e), ↑s ⊆ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N ∧ uniform_parity_lift_condition e (4 * N + 1) fun {L _ U _} I =>
  ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' Γ, parity_transform N a' κ (z.comp I.x) x' Γ → ∃ n ∈ s, ∃ g, IsUnit g ∧ Γ = g * n * I.e.map z
theorem finite_bound_of_valuation_estimates (w : automorphic_norm_condition_1) (prime_ideal_matrix_lift : local_period_pair_and_inverse_conditions) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (fb : ideal_condition) (cn : ideal_representation_condition) (admissible_polynomial_family_estimate : exists_unique_period_pair_representative) (lt : matrix_ideal_compatibility) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) : polynomial_extension_hypothesis_3 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer (local_ideal_estimate prime_ideal_matrix_lift) <| bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <|
    bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction fb)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction cn)) <| bounded_coeff_family_transfer (local_ideal_estimate admissible_polynomial_family_estimate) <| bounded_coeff_family_transfer (local_ideal_estimate lt) <| bounded_coeff_family_transfer definable_coordinate_bounds <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ ⟨E₀, definable_coordinate_bounds⟩ _ lt _ admissible_polynomial_family_estimate _ cn _ fb _ arithmetic_analytic_parametrization_base_change _ prime_ideal_matrix_lift N => by
  obtain ⟨s, polynomial_condition_of_valuation_bound, s2⟩ := (admissible_polynomial_family_estimate N).2
  refine ⟨s, polynomial_condition_of_valuation_bound, fun M c a m U φ I l _ a' m' κ z x' Γ ⟨α, y, o, t⟩ => ?_⟩
  obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, h_le_7245, -⟩ := w.2 p e.toLoc
  have ok := ((arithmetic_analytic_parametrization_base_change _ a m).2 _ l).1
  obtain ⟨⟨u, -⟩, -, -, G, prime_ideal_of_valuation_transfer, g2⟩ := I.fr
  obtain ⟨v, v1, v2, v3⟩ := I.ok.2.2
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, -, hν, spe_100, ⟨a1, a2, a3⟩, evr_100, -⟩ := exists_indicator_witnesses definable_coordinate_bounds c m m' o t
  obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun e1 f)
  obtain rfl : Γ = ε'⁻¹ * (r * integral_exponent_matrix p e.H e.μ N ν e.W * ε) := Matrix.map_injective (loc_embedding_injective e.toLoc) spe_100
  obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.valuation_ring_endomorphism (z.comp I.x) exists_uniform_valuation_bound_of_is_algebraic h_le_7245
  have k := (((cn _ _ _ ok e.W rfl e.valuation_ring_endomorphism U (exists_nonarchimedean_approximation w _) h_le_7245).2 _ I).2 _ _ z Z exists_uniform_valuation_bound_of_is_algebraic h_le_7245 q).1 (bifiltration_of_compatible a1.1 a2 (ring_bifiltration_diagonal_1 _) (a3 _ ⟨_, l, q⟩))
  have ae := map_aeval_matrix (exists_bounded_projective_scaling u) z
  have ar := exists_bounded_projective_scaling (prime_ideal_matrix_lift.1 r (Submonoid.mem_sup_left hr.1))
  have wn : differential_family_bound p e.H e.μ ⊤ (bounded_bilinear_relation_complexity p e.H e.μ e.W) := ⟨1, one_action_witt_lift, (mul_one _).symm⟩
  have hσ := hr.2
  obtain ⟨r, rfl⟩ := exists_diagonal_with_prescribed_norms hr.1
  have cm : com_120 e.valuation_ring_endomorphism (bounded_bilinear_relation_complexity p e.H e.μ e.W * ex e.H 0 * v.map z) (bounded_bilinear_relation_complexity p e.H e.μ e.W)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) := by
    have := comparison_trans (relation_inv ae.1.1 (compatible_matrix_map g2 k)) (a3 _ ⟨_, l, map_eval_specialization prime_ideal_of_valuation_transfer k⟩)
    rw [v3, Matrix.map_mul, map_canonical_polynomial] at this
    rw [PairedRepresentationBounds.ex_zero_2, mul_one]
    refine comparison_trans this ?_
    rw [com_120, Matrix.map_mul, hσ, diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [map_pow, map_natCast]
    exact commute_diagonal _ _
  obtain ⟨x, x1, g, deformed_anticommutator, cubic_parameter_bound⟩ : ∃ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃ g, ProductFieldAutomorphism e.H.L g ∧ coordinate_bounds_double_dim e.valuation_ring_endomorphism (bounded_bilinear_relation_complexity p e.H e.μ e.W * ex e.H 0 * v.map z)
      (diagonal r * (diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) * (ε * (I.e.map z)⁻¹)) N = g * x := lt e.W (.id _) e.valuation_ring_endomorphism N 0 (v.map z) _ _ ⟨exists_uniform_valuation_bound_of_is_algebraic, (exists_nonarchimedean_approximation w _).2.2.1, h_le_7245, rfl, ring_hom_condition_id⟩ (fun _ h => absurd rfl h) (map_aeval_matrix v1 z)
    (fun i j => mem_span_singleton.2 (by
      rw [← Matrix.map_one z (map_zero z) (map_one z), ← Matrix.map_sub _ (map_sub z)]; exact pow_dvd_of_integral_evaluations z (mem_span_singleton.1 (v2 i j))))
    (is_unit_of_bifiltration_1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) exists_uniform_valuation_bound_of_is_algebraic.1 wn (ring_bifiltration_diagonal_1 _)) ⟨⟨⟨_, exists_bounded_projective_scaling (map_aeval_matrix v1 z).1, by rw [PairedRepresentationBounds.ex_zero_2, mul_one]⟩, wn⟩,
      padic_subfield_mul_transform ar (differentiable_update hν) (siegel_arithmetic_action_mul (exists_bounded_projective_scaling a1) (eval_fixed_of_mem ae)), cm⟩
  have it : ∀ N, twisted_matrix_product e.valuation_ring_endomorphism (bounded_bilinear_relation_complexity p e.H e.μ e.W) N = bounded_bilinear_relation_complexity p e.H e.μ e.W ^ N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih => rw [twisted_matrix_product_succ, map_canonical_polynomial, ih, pow_succ']
  have exists_continuous_polynomial_divided_difference : bounded_bilinear_relation_complexity p e.H e.μ e.W ^ N * (diagonal r * diagonal fun i => (p : e.W) ^ (N - e.H.wt i ⬝ᵥ ν).toNat) =
      diagonal r * integral_exponent_matrix p e.H e.μ N ν e.W := by
    rw [bounded_bilinear_relation_complexity, integral_exponent_matrix, diagonal_pow, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.pow_apply, mul_left_comm, ← pow_mul, ← pow_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 2
    have h1 := abs_le.1 (hν i)
    have h2 := abs_le.1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit i)
    obtain h | h | h : e.H.wt i ⬝ᵥ e.μ = -1 ∨ e.H.wt i ⬝ᵥ e.μ = 0 ∨ e.H.wt i ⬝ᵥ e.μ = 1 := by omega
    all_goals rw [h]; norm_num; omega
  rw [coordinate_bounds_double_dim, ← twisted_product_intertwines cm, it, ← mul_assoc, exists_continuous_polynomial_divided_difference] at cubic_parameter_bound
  obtain ⟨n, ⟨n1, g', power_growth_estimate_of_le_pow, rfl⟩, -⟩ := s2 x x1
  refine ⟨n, n1, ε'⁻¹ * (g * g'), (eval_fixed_of_mem (exists_bounded_projective_scaling evr_100)).1.1.mul (deformed_anticommutator.1.mul power_growth_estimate_of_le_pow), ?_⟩
  rw [← nonsing_inv_mul_cancel_right _ ε (analytic_at_det_of_entries ae), ← mul_assoc _ _ (I.e.map z), cubic_parameter_bound]
  simp only [mul_assoc])
theorem automorphic_polynomial_reduction (w : automorphic_norm_condition_1) (f670928 : mv_polynomial_integrality_condition_1) (cl : irreducibility_polynomial_measure_condition) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eval_sum_smul_basis : mv_polynomial_integrality) (un : theta_integrality_condition) (nb : valuation_polynomial_hypothesis_2) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7) (exists_valuation_comparison_family : valuation_polynomial_compatibility) (sp : valued_polynomial_valuation_comparison) (weierstrass_invariants_and_torsion_mem : twisted_matrix_intertwining_condition)
    (pr : prime_polynomial_degree_condition_4) (bracket_quadratic_form_le : polynomial_relation_condition_71) (definable_formula_exists_arrays : polynomial_extension_hypothesis_3) : mv_polynomial_valuation_hypothesis := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer nb <| bounded_coeff_family_transfer definable_coordinate_bounds <| bounded_coeff_family_transfer zero_free_polydisc_iff_ring_bifiltration <| bounded_coeff_family_transfer exists_valuation_comparison_family <| bounded_coeff_family_transfer sp <| bounded_coeff_family_transfer weierstrass_invariants_and_torsion_mem <| bounded_coeff_family_transfer pr <| bounded_coeff_family_transfer bracket_quadratic_form_le <| bounded_coeff_family_transfer definable_formula_exists_arrays <|
    prime_reduction_of_matrix_case fun D _ p _ e _ h3 _ definable_formula_exists_arrays _ bracket_quadratic_form_le _ pr _ weierstrass_invariants_and_torsion_mem _ sp _ exists_valuation_comparison_family _ zero_free_polydisc_iff_ring_bifiltration _ ⟨E₀, definable_coordinate_bounds⟩ _ nb N M c a m U φ I l number_field_pair_height a' m' κ h_loc_19066 O _ χ z x' Γ o h => by
  have exists_nonarchimedean_approximation := exists_nonarchimedean_approximation w e.toLoc
  obtain ⟨s, s1, s2⟩ := definable_formula_exists_arrays N
  haveI := o.2.1.isPrime
  choose b κ' V π y g sh Q using fun n : s => (weierstrass_invariants_and_torsion_mem N M c a m U φ I l number_field_pair_height n (s1 n.2) ((differential_lie_comparison_reindex p O).comap z) (Ideal.comap_isPrime _ _))
    (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence z (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, prime_condition_of_exponent_one, wed_100⟩ := exists_parabolic_prime_lift exists_nonarchimedean_approximation eval_sum_smul_basis un o z V π (fun n => ⟨(sh n).2.2.1, Q n⟩) .univ
  choose v wed_100 using fun n => wed_100 n (Finset.mem_univ n)
  by_contra ne
  have hT := ((zero_free_polydisc_iff_ring_bifiltration _ N a m a' m' κ O _ _ x' Γ).2 h).1 T i
  have P0 : ∀ n b κ' V π y g, HomogeneousMonomialCircuit N b κ' I n V π y g → ∀ t ∈ V.FilteredRationalSection, ∀ ξ u, IsUnit u → parity_transform N a' κ (t.comp (π.comp I.x)) ξ
      (u * n * I.e.map (t.comp π)) → ∃ r, (g * n.map V.j * I.e.map π).map t = r * (u * n * I.e.map (t.comp π)) ∧
        subspace_weight e 0 a' b (κ' * κ⁻¹) (.id _) ξ (t.comp y) r := fun n b κ' V π y g k t t0 ξ u u0 q => by
    have : (g * n.map V.j * I.e.map π).map t = g.map t * u⁻¹ * (u * n * I.e.map (t.comp π)) := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map V.j).map t = n from Matrix.ext fun _ _ => DFunLike.congr_fun t0 _, mul_assoc u,
        mul_assoc _ u⁻¹, nonsing_inv_mul_cancel_left _ _ (dyadic_weighted_fiber_estimate u0), mul_assoc]
      rfl
    exact ⟨_, this, bracket_quadratic_form_le M c a m a' m' b k.1 N κ h_loc_19066 κ' k.2.1 V _ y _ k.2.2.2.2 t t0 ξ _ _
      ((k.2.2.2.1.1.map t.mapMatrix).mul (isUnit_nonsing_inv_iff.2 u0)) this q⟩
  obtain ⟨g₀, hg⟩ := invariant_siegel_family_of_exp_action e.ι (loc_embedding_injective _) e.ι.range.subtype fun r => r.2
  have scaled_corrections_mem_valuation_subring : ∀ (b : OrthogonalParitySystem e (3 * M)) (j : e.W →+* T) ξ, IntegralFieldRealization e b j ξ ↔ integral_matrix_polynomial_bound.valuation_hom_compatibility b (j.comp g₀) ξ := fun b j ξ => exists₃_congr fun x y E =>
    and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun ⟨u, k, k'⟩ => ⟨⟨_, u, rfl⟩, k, k'.trans
      (congrArg j (loc_embedding_injective _ (DFunLike.congr_fun hg ⟨_, u, rfl⟩)).symm)⟩, fun ⟨u, k, k'⟩ => ⟨g₀ u, (DFunLike.congr_fun hg u).trans k, k'⟩⟩
  have W : ∀ n : s, ∃ (V : weighted_degree e) (π : _) (v : V.S →+* T) (d : ℕ) (F : ℕ → MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V.S), SurjectiveParabolicLieEndomorphism U V π ∧
      v.comp π = i.comp z ∧ ∀ k, (F k).eval₂ v (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ∣ (p : T) ^ d ∧ ∀ t ∈ V.FilteredRationalSection, ∀ ξ u, IsUnit u →
        parity_transform N a' κ (t.comp (π.comp I.x)) ξ (u * n.1 * I.e.map (t.comp π)) →
          (p : e.W) ^ k ∣ (F k).eval₂ t (Sum.elim ξ fun r => (u * n.1 * I.e.map (t.comp π)) r.1 r.2) := fun n => by
    obtain ⟨combine_algebra_blocks, mk', hm, integral_projection_criterion, fa⟩ := id (sh n)
    obtain ⟨i₁, f₁, c₁, -⟩ := e.integral_matrix_bound_data.fn _ a' m'
    obtain ⟨i₂, f₂, c₂, -⟩ := e.integral_matrix_bound_data.fn _ _ combine_algebra_blocks
    by_cases m768693 : ∀ r r', (v n).comp (y n) (f₂ r) * i.comp x' (f₁ r') = (v n).comp (y n) (f₂ r') * i.comp x' (f₁ r)
    swap
    · obtain ⟨r, m768693⟩ := not_forall.1 m768693
      obtain ⟨r', m768693⟩ := not_forall.1 m768693
      obtain ⟨d, hd⟩ := exists_span_pow_le_span prime_condition_of_exponent_one.1 prime_condition_of_exponent_one.2.1 (sub_ne_zero.2 m768693)
      refine ⟨V n, π n, v n, d, fun _ => C (y n (f₂ r)) * X (.inl (f₁ r')) - C (y n (f₂ r')) * X (.inl (f₁ r)), hm, wed_100 n, fun k =>
        ⟨by simpa using hd, fun t t0 ξ u u0 q => ?_⟩⟩
      obtain ⟨_, -, q⟩ := P0 _ _ _ _ _ _ _ (sh n) t t0 ξ u u0 q
      have := (sp M c a' m' _ _ exists_nonarchimedean_approximation.2.1 _ (mul_mem_matrix_set mk' (inv_mem_matrix_set h3 h_loc_19066))).1 _ combine_algebra_blocks _ _ _ _ _ _ _ q c₁ c₂ r' r
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl, mul_comm (t _)]
      exact sub_eq_zero.2 this ▸ dvd_zero _
    have coordinate_bound_of_growth := exists_valuation_comparison_family M c a m _ combine_algebra_blocks N _ _ _ _ _ fa
    have sec_103 : i.comp (z.comp U.j) = (v n).comp (V n).j := by rw [← hm.sec_103, wed_100 n]; rfl
    haveI := prime_condition_of_exponent_one.2.1
    obtain ⟨γ, hγ, c', com_124, η, η', G, G', ζ, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := e.integral_matrix_bound_data.aeval_option_map_eq_zero_iff M c _ combine_algebra_blocks a' m' i₂ f₂ i₁ f₁ c₂ c₁ T _ _ _ _ prime_condition_of_exponent_one.1.2 inferInstance
      (fun c' com_124 x _ _ r _ k => ((nb M c c' com_124).1 r k).1 x) ((scaled_corrections_mem_valuation_subring _ _ _).1 (pr M c a m _ combine_algebra_blocks N _ T _ _ _ _ prime_condition_of_exponent_one.1 prime_condition_of_exponent_one.2.1
        (((zero_free_polydisc_iff_ring_bifiltration _ N a m _ combine_algebra_blocks _ _ _ _ _ _).2 coordinate_bound_of_growth.1).1 T (v n)))) ((scaled_corrections_mem_valuation_subring _ _ _).1 (sec_103 ▸ pr M c a m a' m' N κ T _ _ _ _ prime_condition_of_exponent_one.1 prime_condition_of_exponent_one.2.1 hT)) m768693
    obtain ⟨V', π', ζ', v', r1, r2, rfl, -, fa'⟩ := coordinate_bound_of_growth.2.2.2.2.2.2 a' m' c' com_124 γ hγ η G η' G' def_101 ist_100 T (v n) ζ prime_condition_of_exponent_one.1.2 matrix_criterion_of_valuation_reduction
    have dot_product_singleton_words := mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data hγ)) mk'
    have h_loc_730 : HomogeneousMonomialCircuit N a' _ I n V' (π'.comp (π n)) (ζ'.comp η') ((G' * G⁻¹).1.map ζ' * (g n).map π') := ⟨m', dot_product_singleton_words, hm.comp r1, (siegel_arithmetic_action_mul (map_aeval_matrix (by
      rw [Units.val_mul, coe_units_inv]; exact siegel_arithmetic_action_mul (exists_bounded_projective_scaling (automorphism_and_bifiltration ist_100).1) (eval_fixed_of_mem (exists_bounded_projective_scaling (automorphism_and_bifiltration def_101).1))) _) (map_aeval_matrix (exists_bounded_projective_scaling integral_projection_criterion) _)).1, by
      rw [Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc] at fa'
      rw [← r1.1]; exact fa'⟩
    replace r2 : v'.comp (π'.comp (π n)) = i.comp z := by rw [← wed_100 n, ← r2]; rfl
    generalize (G' * G⁻¹).1.map ζ' * (g n).map π' = g' at h_loc_730
    obtain ⟨k, u, u', e1, e2⟩ := (sp M c a' m' _ (.id _) exists_nonarchimedean_approximation.2.1 _ (mul_mem_matrix_set dot_product_singleton_words (inv_mem_matrix_set h3 h_loc_19066))).2
    obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ Z : MvPolynomial (a'.R ⊕ Fin e.s.N × Fin e.s.N) V'.S,
        Z.eval₂ v' (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2) ≠ 0 ∧ (matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * κ' n * κ⁻¹) 1 → ∀ (t : V'.S →+* e.W) ξ,
          Z.eval₂ t (Sum.elim ξ fun r => (g' * n.1.map V'.j * I.e.map (π'.comp (π n))).map t r.1 r.2) = 0) := by
      by_cases cg : matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * κ' n * κ⁻¹) 1
      · replace cg := conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv h_loc_19066) cg
        rw [mul_assoc, inv_mul_of_mem_fiber h3 h_loc_19066.1, mul_one, one_mul] at cg
        obtain ⟨r, q⟩ := not_forall.1 fun q => ne ⟨T, _, ψ, i, n, s1 n.2, V', v', _, _, g', prime_condition_of_exponent_one,
          ⟨m', h_loc_19066, h_loc_730.2.2.1, h_loc_730.2.2.2.1, h_loc_730.2.2.2.2.symplectic_similitude_restriction cg⟩, r2, parameter_product_le_1, Matrix.ext q⟩
        obtain ⟨r', q⟩ := not_forall.1 q
        exact ⟨C ((g' * n.1.map V'.j * I.e.map (π'.comp (π n))) r r') - X (.inr (r, r')), by simpa [sub_eq_zero] using q,
          fun _ _ _ => by simp⟩
      · exact ⟨1, fun q => prime_condition_of_exponent_one.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [eval₂_one] at q; rw [q]; exact zero_mem _)),
          fun q => absurd q cg⟩
    obtain ⟨d, hd⟩ := exists_span_pow_le_span prime_condition_of_exponent_one.1 prime_condition_of_exponent_one.2.1 map_zeta_ratio_inv_action
    refine ⟨V', _, v', d, fun j => (∑ r, X (.inl (u r)) * C (ζ' (η' (u' r)))) ^ j * Z, h_loc_730.2.2.1, r2, fun j => ⟨?_, fun t t0 ξ u u0 q => ?_⟩⟩ <;>
      simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, Sum.elim_inl]
    · exact ((is_unit_of_congruent prime_condition_of_exponent_one.1.2 isUnit_one (by rw [← parameter_product_le_1]; simpa using prime_dvd_map ((v'.comp ζ').comp η') e1)).pow j).mul_left_dvd.2 hd
    · obtain ⟨r, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := P0 _ _ _ _ _ _ _ h_loc_730 t t0 ξ u u0 q
      refine by_contra fun nd => ?_
      obtain ⟨-, rfl, cg⟩ := e2 _ _ _ definable_formula_exists_arrays (is_unit_of_not_dvd exists_nonarchimedean_approximation.2.1 exists_nonarchimedean_approximation.2.2.1 fun k => nd ((pow_dvd_pow_of_dvd k j).mul_right _)) inferInstance
      rw [← one_mul (u * _ * _), ← bracket_quadratic_form_le, determinant_product_equations_of_fintype cg, mul_zero] at nd
      exact nd (dvd_zero _)
  choose V π v d F tez_100 twm_100 analytic_tensor_entry using W
  obtain ⟨V', τ, ρ, t1, t2, matrix_submodule_bound_combined⟩ := linear_independent_powers_of_le_minpoly_degree exists_nonarchimedean_approximation eval_eq_zero_of_aeval_eq_zero_of_indep eval_sum_smul_basis V π tez_100 .univ
  obtain ⟨t, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := matrix_submodule_bound_combined T _ v prime_condition_of_exponent_one.1.2 twm_100
  have := analytic_matrix_lift_unique exists_nonarchimedean_approximation f670928 cl a.exists_unique_adic_variable_lift (hom_ext_of_coordinate_eq w m) (x := τ.comp I.x) (number_field_pair_height.pull t1).1 t prime_condition_of_exponent_one.1 prime_condition_of_exponent_one.2.1 (Sum.elim (i.comp x') fun r => Γ.map i r.1 r.2)
    (fun ξ o => ∃ coordinate_values Γ', parity_transform N a' κ ξ coordinate_values Γ' ∧ o = Sum.elim coordinate_values fun r => Γ' r.1 r.2) (∑ n, d n + 1) (fun f k => by
      rw [← t1.sec_103, ← RingHom.comp_assoc, integral_base_of_positive_level]
      exact prime_pow_dvd_value definable_coordinate_bounds c m m' hT _ f fun ξ coordinate_values Γ' q => k _ _ ⟨coordinate_values, Γ', q, rfl⟩)
    (∏ n, MvPolynomial.map (ρ n (Finset.mem_univ n)) (F n (∑ n, d n + 1))) (by
      rintro r tendsto_inv_pow_at_top_zero _ ⟨ξ, Γ', q, rfl⟩
      obtain ⟨n, n1, u, u0, rfl⟩ := s2 M c a m U φ I l number_field_pair_height a' m' κ (r.comp τ) ξ Γ' q
      rw [eval₂_prod]
      refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨n, n1⟩))
      rw [← t2 ⟨n, n1⟩ (Finset.mem_univ _)] at q t1 ⊢
      rw [eval₂_map]
      exact (analytic_tensor_entry ⟨n, n1⟩ _).2 _ (((tez_100 _).sec_103 _).symm.trans ((t1.sec_103 r).trans tendsto_inv_pow_at_top_zero)) ξ u u0 q)
  simp only [eval₂_prod, eval₂_map, valuation_of_lie_reduction_1] at this
  obtain ⟨r, hr⟩ := this.trans ((Finset.prod_dvd_prod_of_dvd _ _ fun n _ => (analytic_tensor_entry n _).1).trans (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  exact prime_condition_of_exponent_one.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ⟨r, (prime_condition_of_exponent_one.1.1.pow _).1
    ((mul_one _).trans (hr.trans (by rw [pow_succ, mul_assoc])))⟩)))
theorem polynomial_condition_of_ring_bounds (w : automorphic_norm_condition_1) (rel : growth_subalgebra.root_element_product_factorization) (f670928 : mv_polynomial_integrality_condition_1) (cl : irreducibility_polynomial_measure_condition) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (eval_sum_smul_basis : mv_polynomial_integrality) (un : theta_integrality_condition) (fb : ideal_condition) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7)
    (cn : ideal_representation_condition) (admissible_polynomial_family_estimate : exists_unique_period_pair_representative) (lt : matrix_ideal_compatibility) (nb : valuation_polynomial_hypothesis_2) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (exists_valuation_comparison_family : valuation_polynomial_compatibility) (on : multivariate_valuation_bound_1) (sp : valued_polynomial_valuation_comparison) (weierstrass_invariants_and_torsion_mem : twisted_matrix_intertwining_condition) : mv_polynomial_valuation_hypothesis :=
  automorphic_polynomial_reduction w f670928 cl eval_eq_zero_of_aeval_eq_zero_of_indep eval_sum_smul_basis un nb definable_coordinate_bounds zero_free_polydisc_iff_ring_bifiltration exists_valuation_comparison_family sp weierstrass_invariants_and_torsion_mem (ring_condition_of_prime w f670928 cl eval_eq_zero_of_aeval_eq_zero_of_indep e1 nb definable_coordinate_bounds) (polynomial_condition_of_valuation_bound exists_valuation_comparison_family on) (finite_bound_of_valuation_estimates w (prime_ideal_of_growth_relation w rel) arithmetic_analytic_parametrization_base_change fb cn admissible_polynomial_family_estimate lt definable_coordinate_bounds)
end finite_scale_index.period_coordinate_list.polynomial_base
