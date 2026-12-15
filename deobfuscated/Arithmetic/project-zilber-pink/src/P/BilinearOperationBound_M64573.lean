import P.ExistsBallEventuallyRegular_M22458
import P.TrdegOfIndependentCoordinatePolynomial_M09467
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem exists_matrix_denominator {m n : Type} [Fintype m] [Fintype n] (α : Matrix m n ℚ) : ∃ q, polynomial_ideal_point_set_condition q α :=
  ⟨∏ p : m × n, (α p.1 p.2).den, ideal_point_iff_norm_bounds.2 ⟨Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (α p.1 p.2).den) (Finset.mem_univ (i, j))
    exact ⟨c * (α i j).num, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩⟩
theorem polynomial_ideal_point_set_condition.add {m n : Type} {D : ℕ} {α β : Matrix m n ℚ} (h : polynomial_ideal_point_set_condition D α) (h' : polynomial_ideal_point_set_condition D β) : polynomial_ideal_point_set_condition D (α + β) := by
  simpa using h.fg_adjoin_and_is_transcendence_basis h'.exi_106
theorem polynomial_ideal_point_set_condition.bilinear_operation_bound {a b : ℕ} {p q : is_admissible_matrix.is_projective_tensor_power g r ℚ} (h : polynomial_ideal_point_set_condition a p) (h' : polynomial_ideal_point_set_condition b q) : polynomial_ideal_point_set_condition (a * b) (tensor_power_pairing ℚ p q) :=
  (((h'.trdeg_of_independent_coordinate_polynomials.mul standard_symplectic_ideal_point).mul h).galois_prime_set_estimate (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩).fg_adjoin_and_is_transcendence_basis
    (((h.trdeg_of_independent_coordinate_polynomials.mul standard_symplectic_ideal_point).mul h').galois_prime_set_estimate (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩)
theorem polynomial_ideal_point_set_condition.trace {a : ℕ} {Y : IteratedIdealBounds r ℚ} (h : polynomial_ideal_point_set_condition a Y) (χ : IteratedIdealBounds r ℤ) :
    ∃ z : ℤ, (z : ℚ) = a * (χ.map (Int.cast : ℤ → ℚ) * Y).trace := by
  obtain ⟨-, A, e⟩ := h
  refine ⟨(χ * A).trace, (automorphic_translation_sign (Int.castRingHom ℚ) χ A).trans ?_⟩
  erw [e]
  rw [Matrix.mul_smul, trace_smul]; rfl
theorem matrix_base_change_compatible {K : Type} [Field K] [CharZero K] (p q : is_admissible_matrix.is_projective_tensor_power g r ℚ) : arithmetic_analytic_parametrization_base_change K (tensor_power_pairing ℚ p q) = tensor_power_pairing K (arithmetic_analytic_parametrization_base_change K p) (arithmetic_analytic_parametrization_base_change K q) :=
  map_tensor_pair (Rat.castHom K) p q

theorem conjugate_lift_matrix_comparison (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : WittCoordinateLift (g + r)} {u} (mm : ConjugateLiftConditions σ T T' u) {𝔨 B L} (t : IndicatorDecomposition 𝔨 B L)
    (ad : is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ ThetaLevelHypotheses D P w) (hP : ∀ N : ℕ, 0 < N → weighted_degree_sequence_condition.Isr_100 N (norm_sq_mul_pow_le_sum_of_squares (Fin r) (algebraic_descent_of_valuation_tests (u N)) * P - P' * norm_sq_mul_pow_le_sum_of_squares (Fin r) (algebraic_descent_of_valuation_tests (u N))))
    (padic_field_derivation : 0 < D) : (∀ χ : IteratedIdealBounds r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y, ThetaLevelHypotheses D P' x → ThetaLevelHypotheses D P' y →
      (χ.map (Int.cast : ℤ → ℚ) * tensor_power_pairing ℚ x y).trace = 0) ∧ ∀ (c : ℤ) v X, bounded_aeval_of_common_denominator (c : ℚ) 0 v X ∈ witt_lie_lift ⊥ T' → ∀ N : ℕ, 0 < N →
      ∃ (b z : is_admissible_matrix.is_projective_tensor_power g r ℚ) (n : IteratedIdealBounds r ℚ), polynomial_ideal_point_set_condition 1 b ∧ polynomial_ideal_point_set_condition 1 z ∧ polynomial_ideal_point_set_condition 1 n ∧
        (D : ℚ) • (v - (c : ℚ) • b) - exists_ball_eventually_regular (P'.map (Int.castRingHom ℚ)) (v - (c : ℚ) • b) = (N : ℚ) • z ∧ ∀ χ : IteratedIdealBounds r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) →
          ∃ s : ℤ, (χ.map (Int.cast : ℤ → ℚ) * (X + tensor_power_pairing ℚ v b - (c : ℚ) • n)).trace = (N : ℚ) * (s : ℚ) := by
  have k := conjugate_witt_matrix_relation E mm t ad pp hB hP
  let ψ := Int.castRingHom ℚ
  refine ⟨fun χ h x y hx hy => ?_, fun c v X h N is_compatible_lie_extension => ?_⟩
  · obtain ⟨a, a0, x', ex⟩ := exists_matrix_denominator x
    obtain ⟨b, exi_122, y', specialize_coefficients⟩ := exists_matrix_denominator y
    have z : ψ (χ * tensor_pair_data (exists_ball_eventually_regular P' x') (exists_ball_eventually_regular P' y')).trace = 0 :=
      rat_eq_zero_of_all_dvd fun N is_compatible_lie_extension => ((k N is_compatible_lie_extension).1 χ h x' y').imp fun s e => by rw [e]; simp
    rw [automorphic_translation_sign, map_tensor_pair, map_regular_specialization, map_regular_specialization, show x'.map ψ = _ from ex, show y'.map ψ = _ from specialize_coefficients, map_smul, map_smul,
      theta_level_iff_smul.1 hx, theta_level_iff_smul.1 hy] at z
    change (_ * tensor_power_pairing ℚ _ _).trace = 0 at z
    simp only [map_smul, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_zero, Nat.cast_eq_zero, a0.ne', exi_122.ne',
      padic_field_derivation.ne', false_or] at z
    exact z
  obtain ⟨a, ha⟩ := exists_matrix_denominator v
  obtain ⟨a', ha'⟩ := exists_matrix_denominator X
  obtain ⟨q0, V, polynomial_eval_at_point⟩ := ha.up ha'.1
  obtain ⟨-, X', residue_coordinate_1⟩ := ha'.galois_prime_set_estimate q0 (dvd_mul_left _ _)
  generalize a * a' = q at q0 polynomial_eval_at_point residue_coordinate_1
  replace polynomial_eval_at_point : V.map ψ = _ := polynomial_eval_at_point
  replace residue_coordinate_1 : X'.map ψ = _ := residue_coordinate_1
  have bracket_quadratic_form_le : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have qc : ψ (q * c) = q * c := by simp
  obtain ⟨-, b, n, k⟩ := k (q * N) (Nat.mul_pos q0 is_compatible_lie_extension)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := k (q * c) V X' (by
    have := (witt_lie_lift ⊥ T').smul_mem (q : ℚ) h
    rw [smul_bounded_aeval _ _ _ _ _ E.scaled_det_eq_of_mem_span.1, smul_zero] at this
    rwa [show exists_derivation_over_algebraic_extension (period_block_matrix_1 _ V X') = bounded_aeval_of_common_denominator _ 0 _ _ from map_matrix_expression ψ _ V X', polynomial_eval_at_point, residue_coordinate_1, qc])
  choose z hz using shifted_commutator_sandwich_eq_zero
  refine ⟨b.map ψ, (of z).map ψ, n.map ψ, polynomial_ideal_point_set_condition.int _, polynomial_ideal_point_set_condition.int _, polynomial_ideal_point_set_condition.int _, smul_right_injective _ bracket_quadratic_form_le ?_,
    fun χ h => (mul_106 χ h).imp fun s e => mul_left_cancel₀ bracket_quadratic_form_le ?_⟩
  · have := congrArg (·.map ψ) (show _ = ((q * N : ℕ) : ℤ) • of z from Matrix.ext hz)
    have e1 : (V - ((q : ℤ) * c) • b).map ψ = (q : ℚ) • (v - (c : ℚ) • b.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), map_smul_comm, polynomial_eval_at_point, qc, smul_sub, smul_smul]
    clear * - this e1
    beta_reduce at this
    rwa [Matrix.map_sub _ (map_sub ψ), map_smul_comm, map_regular_specialization, e1, map_smul_comm, map_natCast, map_natCast, map_smul, smul_comm,
      ← smul_sub, Nat.cast_mul, mul_smul] at this
  · have := congrArg ψ e
    clear * - this polynomial_eval_at_point residue_coordinate_1 qc
    rw [automorphic_translation_sign, Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), map_smul_comm, map_tensor_pair, polynomial_eval_at_point, residue_coordinate_1, qc] at this
    change (_ * (_ + tensor_power_pairing ℚ _ _ - _)).trace = _ at this
    rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add, ← smul_sub, Matrix.mul_smul, trace_smul] at this
    exact this.trans (by simp [mul_assoc])

theorem eighth_power_derivation_relation {b v w z b₁ v₁ : is_admissible_matrix.is_projective_tensor_power g r ℚ} {x y : ℚ} (h : b = w - x • y • z + b₁) (e : v - v₁ = w) (S n : IteratedIdealBounds r ℚ) :
    S + tensor_power_pairing ℚ v w = (S + tensor_power_pairing ℚ v b - n) + (n + x • tensor_power_pairing ℚ (y • v) z - tensor_power_pairing ℚ w b₁) - tensor_power_pairing ℚ v₁ b₁ := by
  rw [h, ← e]
  simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
  abel
theorem eighth_power_derivation_identity {p w v₁ : is_admissible_matrix.is_projective_tensor_power g r ℚ} {s X c : IteratedIdealBounds r ℚ} {v : is_admissible_matrix.is_projective_tensor_power g r ℝ} (e : -p - v₁ = w)
    (residue_coordinate_1 : -((2 : ℚ) • s) + tensor_power_pairing ℚ (-p) w = X) : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (-c) + (2 : ℝ)⁻¹ • tensor_power_pairing ℝ (arithmetic_analytic_parametrization_base_change ℝ (-w)) v) =
      exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio p) v) + exists_nonzero_twisted_power_sum (arithmetic_analytic_parametrization_base_change ℝ ((2 : ℚ)⁻¹ • X - c) + (2 : ℝ)⁻¹ • tensor_power_pairing ℝ (arithmetic_analytic_parametrization_base_change ℝ v₁) (v + arithmetic_analytic_parametrization_base_change ℝ (-w))) := by
  have polynomial_family_relation_of_det_bound : ∀ {m n : Type} (a : Matrix m n ℚ), arithmetic_analytic_parametrization_base_change ℝ (-a) = -arithmetic_analytic_parametrization_base_change ℝ a := fun a => by ext; simp
  rw [exists_nonzero_twisted_power_sum, exists_nonzero_twisted_power_sum, exists_nonzero_twisted_power_sum, ← Matrix.map_add _ ofReal_add, ← residue_coordinate_1, show v₁ = -p - w by rw [← e]; abel]
  congr 1
  change arithmetic_analytic_parametrization_base_change ℝ _ + _ = arithmetic_analytic_parametrization_base_change ℝ s + _ • tensor_power_pairing ℝ (arithmetic_analytic_parametrization_base_change ℝ p) _ + _
  simp only [galois_equivariant_correspondence_growth.G.matrix_base_change_sub, galois_equivariant_correspondence_growth.G.matrix_base_change_add, galois_equivariant_correspondence_growth.G.matrix_base_change_smul, matrix_base_change_compatible, polynomial_family_relation_of_det_bound, map_add, map_sub, map_neg, LinearMap.sub_apply,
    LinearMap.neg_apply, bilinear_self_eq_zero, Rat.cast_inv, Rat.cast_ofNat]
  module

theorem matrix_submodule_criterion_6 : matrix_submodule_compatibility_1 := by
  intro E hO hR hS hK g r
  obtain ⟨h_mem_1919, hO⟩ := hO r
  obtain ⟨nat_matrix_to_real, hR⟩ := hR g r
  obtain ⟨cS, hS⟩ := hS g r
  have evr_100 := weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.pow nat_matrix_to_real
  have blm_100 := ((weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const 2).mul (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.pow h_mem_1919)).mul (evr_100.mul evr_100)
  obtain ⟨c, hc⟩ := ((((weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const 2).mul blm_100).mul blm_100).add ((evr_100.add (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const 2)).pow cS)).add weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of
  clear evr_100 blm_100
  refine ⟨c, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, core_condition_22, linear_independence_eq, analytic_compatibility⟩ := E.scaled_det_eq_of_mem_span
  obtain ⟨D₀, χ, h_arg_9822, h_arg_607, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, Ana_100, pj, hB⟩ := hR (local_component_lifting T) mm.src.2 B Y t.2.2.1 fun w h => map_scalar_extension_mem (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (exists_positive_trace_ratio w)) _ (fun a x => by
      have := map_mem_matrix_span (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul] at this) _ (((analytic_compatibility g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_loc_10035, B', add_lt_of_lt_1, st, s1, s2, hB'⟩ := hS (local_component_lifting T') mm.tgt.2 D P' pj'
  obtain ⟨map_zeta_ratio_inv_action, k⟩ := conjugate_lift_matrix_comparison E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_arg_9822.ne'
  have hq : ∀ X : IteratedIdealBounds r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_of_matrix_base_change_mem (K := ℚ) (ho ℚ X x)
  have generated_algebra_1 : ∀ X : IteratedIdealBounds r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have auxiliary_polynomial_substitution_1 : ∀ a b : is_admissible_matrix.is_projective_tensor_power g r ℚ, (tensor_power_pairing ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, ThetaLevelHypotheses D P' a → ThetaLevelHypotheses D P' b → tensor_power_pairing ℚ a b ∈ L := fun a b x y =>
    generated_algebra_1 _ (auxiliary_polynomial_substitution_1 a b) fun i j => map_zeta_ratio_inv_action _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, add_le_mul_add_div⟩ : ∃ pr : is_admissible_matrix.is_projective_tensor_power g r ℚ →ₗ[ℚ] is_admissible_matrix.is_projective_tensor_power g r ℚ, (∀ w, ThetaLevelHypotheses D P' (pr w)) ∧
      (∀ w, exists_ball_eventually_regular (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, polynomial_ideal_point_set_condition 1 w → polynomial_ideal_point_set_condition D (pr w) :=
    ⟨(D : ℚ)⁻¹ • exists_ball_eventually_regular (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact theta_level_of_polynomial_map pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, exists_ball_eventually_regular P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact map_regular_specialization (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (analytic_compatibility g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, exists_torus_unipotent_conjugate⟩ := symmetric_period_translation E (one_mem _) p hs mm.tgt
  have exists_alg_equiv_of_fixed_values := (linear_independence_eq g r _ (group_condition_of_symmetric E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : upper_half_plane_relation g ℚ) = 1 from galois_equivariant_correspondence_growth.G.matrix_base_change_one, Matrix.one_mul] at v1 exists_torus_unipotent_conjugate
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 p s) T' = T₁ at hw n₁ v1 exists_torus_unipotent_conjugate exists_alg_equiv_of_fixed_values
  have a₁ := ((core_condition_22 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (analytic_compatibility g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, wed_100, hss⟩ := ((analytic_compatibility g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, bounded_aeval_of_common_denominator (c : ℚ) 0 (v + (c : ℚ) • p) (X + tensor_power_pairing ℚ p v + (2 * c : ℚ) • s) ∈ is_admissible_matrix.subobject_of_weighted_submodule T₁ →
      bounded_aeval_of_common_denominator (c : ℚ) 0 v X ∈ witt_lie_lift ⊥ T' := fun c v X h => (exists_alg_equiv_of_fixed_values _).2 (by
    rw [common_denominator_conjugate E (one_mem _) p hs c galois_equivariant_correspondence_growth.G.zero_family_of_tendsto_at_top]
    simpa [block_sum_eq_reindex_1, witt_lie_lift] using le_sup_left (b := bounded_doubled_coordinates g ⊥) h)
  have h_loc_23199 : analytic_composition_bound (is_admissible_matrix.subobject_of_weighted_submodule T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1)) := fun v h => (hB' v).2 (theta_level_iff_smul.2
    (sub_eq_zero.1 (Matrix.ext fun i j => rat_eq_zero_of_all_dvd fun N is_compatible_lie_extension => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-tensor_power_pairing ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((mem_zero_block_iff E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N is_compatible_lie_extension
      obtain ⟨x, hx⟩ := (ideal_point_iff_norm_bounds.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : ana_101 (is_admissible_matrix.subobject_of_weighted_submodule T₁) ≤ L := fun S h => generated_algebra_1 S (t₁.2.1 S h) fun i j => rat_eq_zero_of_all_dvd fun N is_compatible_lie_extension => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((mem_zero_block_iff E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N is_compatible_lie_extension
    simpa using e _ (hχ i j).2.2.2
  have symmetric_shear_conjugation := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [bilinear_self_eq_zero, quotient_curve_label] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at symmetric_shear_conjugation
  obtain ⟨w, weighted_idempotent_presentation⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have exists_diagonalizing_matrix : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← weighted_idempotent_presentation, map_sub]; abel
  have iterated_directional_deriv : polynomial_ideal_point_set_condition D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := symmetric_shear_conjugation 1 one_pos
    have := ((hb.galois_prime_set_estimate pj.1 (one_dvd _)).fg_adjoin_and_is_transcendence_basis (add_le_mul_add_div b hb)).add ((hz.hol_100 pj.1).galois_prime_set_estimate pj.1 (by simp))
    nth_rewrite 1 [exists_diagonalizing_matrix b z 1 e] at this
    simpa using this
  have block_diagonal_sum := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, residue_coordinate_1⟩ : ∃ X, -((2 : ℚ) • s) + tensor_power_pairing ℚ (-p) w = X := ⟨_, rfl⟩
  have product_mem_shifted_level : X.IsSymm := residue_coordinate_1 ▸ (hs.smul _).neg.add (auxiliary_polynomial_substitution_1 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_loc_8828 : polynomial_ideal_point_set_condition (D * D) Ω := eΩ ▸ ideal_point_iff_norm_bounds.2 ⟨block_diagonal_sum, fun i j => by
    obtain ⟨q, q0, V, polynomial_eval_at_point⟩ := exists_matrix_denominator (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := symmetric_shear_conjugation q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.galois_prime_set_estimate block_diagonal_sum (one_dvd _)).add ((((polynomial_ideal_point_set_condition.int V).bilinear_operation_bound hz).hol_100 pj.1).galois_prime_set_estimate block_diagonal_sum (by simp))).fg_adjoin_and_is_transcendence_basis
      (iterated_directional_deriv.bilinear_operation_bound (add_le_mul_add_div b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + tensor_power_pairing ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • tensor_power_pairing ℚ (V.map Int.cast) z - tensor_power_pairing ℚ w (pr b)) -
        tensor_power_pairing ℚ (pr (-p)) (pr b) := by
      rw [← residue_coordinate_1, polynomial_eval_at_point]
      exact eighth_power_derivation_relation (exists_diagonalizing_matrix b z q e) weighted_idempotent_presentation _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, map_zeta_ratio_inv_action _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, bounded_polynomial_projection, aeval_tower_eq_eval_map⟩ : ∃ c₀ : IteratedIdealBounds r ℚ, c₀.IsSymm ∧ polynomial_ideal_point_set_condition (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_loc_8828.hol_100 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X product_mem_shifted_level)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_loc_12205 := ((E.fr.hL2 g).2.1 γ).1
  have h_loc_12175 := SymplecticGroup.mem_iff'.1 h_loc_12205
  have exi_200 : IndicatorDecomposition h_loc_10035 B' L := ⟨add_lt_of_lt_1.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_loc_12205)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_loc_12205)] at y ⊢
    change tensor_pair_data _ _ ∈ L
    rw [pairing_mul_similitude (h_loc_12175.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, exists_invertible_orbit_representative⟩ := symmetric_period_translation E h_loc_12205 (exists_derivation_over_algebraic_extension γ.1 * -w) sc.neg mm.tgt
  have frame_residual : elliptic_quotient_parameter T' + arithmetic_analytic_parametrization_base_change ℝ (-w) ∈ extend_matrix_subspace ℝ (B'.comap (mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1))) := by
    have := add_mem (extend_matrix_subspace_mono h_loc_23199 wed_100) (map_mem_matrix_span (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show exists_positive_trace_ratio p = arithmetic_analytic_parametrization_base_change ℝ p from rfl, ← galois_equivariant_correspondence_growth.G.matrix_base_change_add, show p + pr (-p) = -w by rw [← weighted_idempotent_presentation]; abel] at this
  have bracket_quadratic_form_le : exists_positive_trace_ratio (exists_derivation_over_algebraic_extension γ.1 * -w) = toR (exists_derivation_over_algebraic_extension γ.1) * arithmetic_analytic_parametrization_base_change ℝ (-w) := galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_loc_10035, B', group_condition_of_symmetric E h_loc_12205 _ sc.neg, ideal_point_combination ((polynomial_ideal_point_set_condition.int γ.1).galois_prime_set_estimate bounded_polynomial_projection.1 (one_dvd _))
    (((polynomial_ideal_point_set_condition.int γ.1).mul iterated_directional_deriv.exi_106).galois_prime_set_estimate bounded_polynomial_projection.1 ⟨2 * D₀ * D, by ring⟩) bounded_polynomial_projection.exi_106,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨exi_200, finite_index_span_condition_mono s1 up, finite_index_span_condition_mono s2 up, finite_index_span_condition_mono t.2.2.2 (by omega)⟩, ((analytic_compatibility g r _ n₂).2.1 _ _ _ exi_200).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact add_lt_of_lt_1, ?_, ?_⟩⟩
  · rw [v2, bracket_quadratic_form_le, ← Matrix.mul_add]
    exact map_scalar_extension_mem (mulLeftLinearMap _ ℝ (toR (exists_derivation_over_algebraic_extension γ.1))) _ (fun a x => by
      have := map_mem_matrix_span (K := ℝ) (U := B') (A := exists_derivation_over_algebraic_extension γ.1 * a) x
      rwa [galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul] at this) _ frame_residual
  · have evr_100 : tensor_power_pairing ℝ (arithmetic_analytic_parametrization_base_change ℝ (pr (-p))) (elliptic_quotient_parameter T' + arithmetic_analytic_parametrization_base_change ℝ (-w)) ∈ extend_matrix_subspace ℝ L := map_scalar_extension_mem (tensor_power_pairing ℝ _) _
      (fun a x => matrix_base_change_compatible (K := ℝ) _ a ▸ map_mem_matrix_span (bL _ a (r1 _) ((hB' a).1 x))) _ frame_residual
    have blm_100 := add_mem (extend_matrix_subspace_mono lL hss) (galois_equivariant_correspondence_growth.G.mem_extended_matrix_subspace.2 (add_mem (map_mem_matrix_span (K := ℝ) aeval_tower_eq_eval_map) (Submodule.smul_mem _ (2 : ℝ)⁻¹ evr_100)))
    have def_100 : bilinear_operation_bound (toR (exists_derivation_over_algebraic_extension γ.1) * arithmetic_analytic_parametrization_base_change ℝ (-w)) (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T') = tensor_power_pairing ℝ (arithmetic_analytic_parametrization_base_change ℝ (-w)) (elliptic_quotient_parameter T') :=
      (pairing_mul_similitude (k := 1) (by
        have := congrArg (arithmetic_analytic_parametrization_base_change ℝ) h_loc_12175
        rw [galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul, galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul, galois_equivariant_correspondence_growth.G.base_change_symplectic_form] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [exists_invertible_orbit_representative, bracket_quadratic_form_le, def_100, eighth_power_derivation_identity weighted_idempotent_presentation residue_coordinate_1, ← add_assoc, ← exists_torus_unipotent_conjugate]
end is_admissible_matrix.PointedDifferentialAlgebra
