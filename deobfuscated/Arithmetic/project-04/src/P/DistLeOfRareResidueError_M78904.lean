import P.ScaleDominates_M61470
import P.TrdegOfIndependentCoordinatePolynomial_M10301
import P.ExistsBaseCoordinatesOfGaloisStableLin_M88234
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuationTower_2.C
open IntermediateField Set UniformBounds_1 UniformPoints_1.C
open DynamicalSetting_1 (base_field)
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n w m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {μ : ValuationSubring K → ℕ}

theorem growth_subalgebra_mono {U V : Set K} (h : U ⊆ V) (a : ideal_set_condition k U) : ideal_set_condition k V := PlaneCurveCoordinates.scalar_of_preserves_annihilator one_ne_zero (fun g q => (one_mul g).symm ▸ h q) a

theorem mid (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (integrality_of_measure_bound : UniformPoints_1.C.intertwining_dedekind_field_condition) (all : UniformPoints_1.C.square_corner_polynomial_condition) (uniform_points_of_submodule_bound : UniformPoints_1.C.valuation_filtration_ideal_criterion) [Algebra base_field k] (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) (p : ∀ O, 0 < μ O)
    (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : ideal_set_condition k (valuation_filtration_piece D μ m : Set K) := by
  obtain ⟨wei_121, y, g, ty, symmetric_shear_conjugation, h⟩ := lw
  obtain ⟨k₁, K₁, A, fr, f₁, f₂, h_arg_12190⟩ := lifted_constraint_subspace base_field exists_valuation_comparison_family.fg exists_iterate_stable_prime_subset (((finite_range z).union (finite_range y)).insert g)
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k₁
  obtain ⟨z₁, rfl⟩ : ∃ z₁ : Fin n → K₁, K₁.val ∘ z₁ = z := ⟨fun i => ⟨z i, A _ (.inr (.inl ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : Fin n → K₁, K₁.val ∘ y₁ = y := ⟨fun i => ⟨y i, A _ (.inr (.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : K₁, K₁.val g₁ = g := ⟨⟨g, A _ (.inl rfl)⟩, rfl⟩
  obtain ⟨D₁, h_arg_977, -⟩ := (exists_homogeneous_of_bounded_polynomial k₁ K₁ f₂ (Fin n) z₁ ((transcendence_under_algebraic_extension fr z₁).2 exists_valuation_comparison_family.tb)).1
  obtain ⟨b, exi_122, evr_100⟩ : ∃ b : Option (Fin n) → K₁, b none = g₁ * 1 ∧ ∀ i, b (some i) = g₁ * y₁ i := ⟨fun o => g₁ * o.elim 1 y₁, rfl, fun _ => rfl⟩
  obtain ⟨kl, up⟩ := (integrality_of_measure_bound k₁ k K K₁ K₁.val h_arg_12190 fr (Fin n) z₁ D₁ D h_arg_977 exists_valuation_comparison_family).2 _ b μ w wei_121 p (by
    rintro (_ | i)
    · rw [exi_122, map_mul, map_one]
      exact h 1 (.inl rfl)
    · rw [evr_100, map_mul]
      exact h _ (.inr ⟨i, rfl⟩))
  obtain ⟨group_action_of_lie_data, mem⟩ := (uniform_points_of_polynomial_bounds k₁ K₁ f₂ (Fin n) z₁ D₁ h_arg_977).2.1 _ b w wei_121
  have p₁ : ∀ O, 0 < combine_algebra_blocks D₁ w b O := fun O => one_pos.trans_le (le_max_left _ _)
  obtain ⟨l, h_le_5680, h_arg_8614⟩ := all n k₁ K₁ f₂ (Fin n) z₁ D₁ h_arg_977 _ w f₁ False.elim (Fintype.card_fin n) p₁ group_action_of_lie_data ⟨wei_121, y₁, g₁, (transcendence_under_algebraic_extension fr y₁).2 ty, fun e => symmetric_shear_conjugation (by rw [e, map_zero]), by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact exi_122 ▸ mem kl none
    · exact evr_100 i ▸ mem kl (some i)⟩
  refine growth_subalgebra_mono (Submodule.span_le.2 ?_) (PlaneCurveCoordinates.up K₁.val fr.1 (uniform_points_of_submodule_bound k₁ K₁ f₂ (Fin n) z₁ D₁ h_arg_977 _ l f₁ p₁ h_arg_8614 m (by rw [Fintype.card_fin]; exact exists_exponential_counting_parameters n _ m l rfl h_le_5680 hm)))
  rintro _ ⟨a, q, rfl⟩
  exact up m a q

theorem top (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (integrality_of_measure_bound : UniformPoints_1.C.intertwining_dedekind_field_condition) (all : UniformPoints_1.C.square_corner_polynomial_condition) (uniform_points_of_submodule_bound : UniformPoints_1.C.valuation_filtration_ideal_criterion) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) (p : ∀ O, 0 < μ O)
    (group_action_of_lie_data : coordinate_expansion_condition k μ) (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : ideal_set_condition k (valuation_filtration_piece D μ m : Set K) := by
  obtain ⟨wei_121, y, G, ty, period_function_space, hG⟩ := lw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra base_field F) := by
    have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨(IsAlgClosed.lift : base_field →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K exists_valuation_comparison_family.fg F
  obtain ⟨D', h_loc_15331, -⟩ := (exists_homogeneous_of_bounded_polynomial F L (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 exists_valuation_comparison_family.fg) (Fin n) _ ((transcendence_under_algebraic_extension fr z).1 exists_valuation_comparison_family.tb)).1
  obtain ⟨ν, p', u⟩ : ∃ ν : ValuationSubring L → ℕ, (∀ O, 0 < ν O) ∧ ∀ m, valuation_filtration_piece D' ν m = Submodule.span F (j '' valuation_filtration_piece D μ m) :=
    ⟨pull μ j.toRingHom, fun O => by
      unfold pull
      split_ifs
      exacts [one_pos, p _], fun m => (integrality_of_measure_bound k F L K j exists_iterate_stable_prime_subset fr (Fin n) z D D' exists_valuation_comparison_family h_loc_15331).1 μ m group_action_of_lie_data⟩
  have t := mid (w := w) exists_homogeneous_of_bounded_polynomial uniform_points_of_polynomial_bounds integrality_of_measure_bound all uniform_points_of_submodule_bound h_loc_15331 (exists_ring_model_of_product_independence.1 k F L K j exists_valuation_comparison_family.fg exists_iterate_stable_prime_subset fr).1 p' ⟨wei_121, j ∘ y, j G, (transcendence_under_algebraic_extension fr y).1 ty, (map_ne_zero j).2 period_function_space, by
      rw [u]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨_, hG 1 (.inl rfl), by rw [mul_one, mul_one]⟩
      · exact Submodule.subset_span ⟨_, hG _ (.inr ⟨i, rfl⟩), map_mul j G (y i)⟩⟩ hm
  rw [u] at t
  exact PlaneCurveCoordinates.exists_prime_le_of_derivative_det_not_mem j (exists_ring_model_of_product_independence.1 k F L K j exists_valuation_comparison_family.fg exists_iterate_stable_prime_subset fr).2.1 t

attribute [local irreducible] valuation_filtration_piece
theorem pow_mul_mem_of_span_mul_le (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) {g : K} : g ∈ valuation_filtration_piece D μ m ↔ ConvexEquivariantParametrization D μ m (fun _ => 1) g := ((uniform_points_of_polynomial_bounds k K exists_valuation_comparison_family.fg (Fin n) z D exists_valuation_comparison_family).1 μ m).1 g

theorem exists_intermediate_field_with_indep_generators (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) : UniformPoints_1.ValuedFieldPolynomials_2.adjoin_ratios_of_span D μ m = adjoin k {a | ∃ g ∈ valuation_filtration_piece D μ m, ∃ g' ∈ valuation_filtration_piece D μ m, a = g / g'} := by
  simp only [UniformPoints_1.ValuedFieldPolynomials_2.adjoin_ratios_of_span, valuation_bound_of_derivation_stability, pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family, exists_and_left]

theorem equivariant_parametrization_mul (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) {a b : K} (p : ConvexEquivariantParametrization D μ 0 (fun _ => 1) a) (q : ConvexEquivariantParametrization D μ 0 (fun _ => 1) b) : ConvexEquivariantParametrization D μ 0 (fun _ => 1) (a * b) := by
  have := ((intermediate_valuation_condition_holds_4 k K exists_valuation_comparison_family.fg (Fin n) z D exists_valuation_comparison_family μ 0 fun _ => 1).2.2 a p).1 0 (fun _ => 1) b q
  rw [add_zero] at this
  exact fun O o π u => (this O o π u).mono (mul_one 1).le

theorem dist_le_of_rare_residue_error (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (lw : Lw D μ w) :
    ∃ ν v, (∀ O, 0 < ν O) ∧ coordinate_expansion_condition k ν ∧ Lw D ν v ∧ ∀ m, valuation_filtration_piece D ν m ≤ valuation_filtration_piece D μ m := by
  obtain ⟨analytic_at_of_local_condition, y, g, ty, symmetric_shear_conjugation, h⟩ := lw
  obtain ⟨v, wei_121, G, period_function_space, hG⟩ := exists_base_coordinates_of_galois_stable_line intermediate_valuation_condition_holds_4 norm_kronecker_eq_mul exists_valuation_comparison_family hT analytic_at_of_local_condition ty symmetric_shear_conjugation fun a q => (pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family).1 (h a q)
  obtain ⟨ν, h_loc_12029⟩ : ∃ ν : ValuationSubring K → ℕ, (fun O => if μ O = 0 then v else μ O) = ν := ⟨_, rfl⟩
  have shifted_commutator_sandwich_eq_zero : ∀ O, 0 < ν O ∧ (μ O = 0 ∨ ν O = μ O) := fun O => by
    rw [← h_loc_12029]
    beta_reduce
    split_ifs with c
    exacts [⟨wei_121, .inl c⟩, ⟨Nat.pos_of_ne_zero c, .inr rfl⟩]
  rw [h_loc_12029] at hG
  exact ⟨ν, v, fun O => (shifted_commutator_sandwich_eq_zero O).1, ⟨T, fun O _ c => ((shifted_commutator_sandwich_eq_zero O).2.resolve_left ((hT O c).trans_ne one_ne_zero)).trans (hT O c)⟩, ⟨wei_121, y, G, ty, period_function_space, fun a q => (pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family).2 (hG a q)⟩,
    fun m a q => (pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family).2 (((intermediate_valuation_condition_holds_4 k K exists_valuation_comparison_family.fg (Fin n) z D exists_valuation_comparison_family ν m fun _ => 1).2.2 a ((pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family).1 q)).2.1 (fun _ => 1) μ
      fun O => ⟨le_rfl, (shifted_commutator_sandwich_eq_zero O).2.imp_right fun c => ⟨(shifted_commutator_sandwich_eq_zero O).1, c.le⟩⟩)⟩

theorem low (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) (group_action_of_lie_data : coordinate_expansion_condition k μ) (al : Algebra.IsAlgebraic (UniformPoints_1.ValuedFieldPolynomials_2.adjoin_ratios_of_span D μ w) K) :
    Lw D μ w ∨ ∀ E : IntermediateField k K, E = ⊤ := by
  rw [exists_intermediate_field_with_indep_generators uniform_points_of_polynomial_bounds exists_valuation_comparison_family] at al
  obtain ⟨-, a, -, c⟩ := (uniform_points_of_polynomial_bounds k K exists_valuation_comparison_family.fg (Fin n) z D exists_valuation_comparison_family).1 μ w
  rcases w.eq_zero_or_pos with rfl | analytic_at_of_local_condition
  · exact .inr (triv exists_iterate_stable_prime_subset al (.inr ⟨a group_action_of_lie_data, fun a p b q => (pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family).2 (equivariant_parametrization_mul intermediate_valuation_condition_holds_4 exists_valuation_comparison_family ((pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family).1 p) ((pow_mul_mem_of_span_mul_le uniform_points_of_polynomial_bounds exists_valuation_comparison_family).1 q))⟩))
  · exact (Classical.em (valuation_filtration_piece D μ w = ⊥)).elim (fun n0 => .inr (triv exists_iterate_stable_prime_subset al (.inl n0))) fun n0 => .inl (c analytic_at_of_local_condition n0 al)

theorem valuation_bound_of_dehomogenization (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (integrality_of_measure_bound : UniformPoints_1.C.intertwining_dedekind_field_condition) (all : UniformPoints_1.C.square_corner_polynomial_condition) (uniform_points_of_submodule_bound : UniformPoints_1.C.valuation_filtration_ideal_criterion) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K)
    {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (al : Algebra.IsAlgebraic (UniformPoints_1.ValuedFieldPolynomials_2.adjoin_ratios_of_span D μ w) K) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : UniformPoints_1.ValuedFieldPolynomials_2.adjoin_ratios_of_span D μ m = ⊤ := by
  rcases low intermediate_valuation_condition_holds_4 uniform_points_of_polynomial_bounds exists_valuation_comparison_family exists_iterate_stable_prime_subset ⟨T, fun O _ => hT O⟩ al with lw | t
  · obtain ⟨ν, v, a, b, c, d⟩ := dist_le_of_rare_residue_error norm_kronecker_eq_mul intermediate_valuation_condition_holds_4 uniform_points_of_polynomial_bounds exists_valuation_comparison_family hT lw
    have g := growth_subalgebra_mono (SetLike.coe_subset_coe.2 (d m)) (top exists_homogeneous_of_bounded_polynomial exists_ring_model_of_product_independence uniform_points_of_polynomial_bounds integrality_of_measure_bound all uniform_points_of_submodule_bound exists_valuation_comparison_family exists_iterate_stable_prime_subset a b c hm)
    rw [exists_intermediate_field_with_indep_generators uniform_points_of_polynomial_bounds exists_valuation_comparison_family]
    simpa only [ideal_set_condition, SetLike.mem_coe] using g
  · exact t _

omit [CharZero k] in
theorem valuation_comparison_of_linear_forms (fg : (⊤ : IntermediateField k K).FG) (tendsto_padic_of_pow_dvd_sub : IsTranscendenceBasis k z) (du : (Matrix.of fun i j => D i (z j)) = 1) : OrthogonalTripotentDecomposition z D :=
  ⟨fg, tendsto_padic_of_pow_dvd_sub, fun a b => by rw [← Matrix.one_apply, ← du, Matrix.of_apply]⟩

theorem sum_vanishes_iff_on_uniqueness_sets (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (integrality_of_measure_bound : UniformPoints_1.C.intertwining_dedekind_field_condition) (all : UniformPoints_1.C.square_corner_polynomial_condition) (uniform_points_of_submodule_bound : UniformPoints_1.C.valuation_filtration_ideal_criterion) : UniformPoints_1.C.descends_to_subfield := by
  intro n k K _ _ _ _ z D fg exists_iterate_stable_prime_subset tendsto_padic_of_pow_dvd_sub du μ T hT hl m hm
  obtain ⟨l, al⟩ := hl
  refine valuation_bound_of_dehomogenization exists_homogeneous_of_bounded_polynomial norm_kronecker_eq_mul exists_ring_model_of_product_independence intermediate_valuation_condition_holds_4 uniform_points_of_polynomial_bounds integrality_of_measure_bound all uniform_points_of_submodule_bound (valuation_comparison_of_linear_forms fg tendsto_padic_of_pow_dvd_sub du) exists_iterate_stable_prime_subset hT al (le_of_eq_of_le ?_ (ge_iff_le.1 hm))
  with_reducible_and_instances rfl

end UniformPoints_1.ValuationTower_2.C
