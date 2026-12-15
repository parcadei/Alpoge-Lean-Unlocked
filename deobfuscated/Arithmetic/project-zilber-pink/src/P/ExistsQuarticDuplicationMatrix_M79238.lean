import P.ConvexCoordinateChart_M24587
import P.DefinableVectorCombination_M24252
import P.PowerSeriesMapOfDerivations_M77520

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q.PolynomialEvaluation_4
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial PolynomialMethods.K Set analytic_on_complex_ball
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration bounded_automorphy_condition joint_value_condition)
open PolynomialMatrix_4 (Le E)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open PolynomialMethods.K.P (expression_bound_condition_mono)

theorem homogeneous_relation_matrix {P : Type} {X V W Z : Set P} {𝓕 : Set (P → ℂ)} {is_subalgebra_orbit_image : Set P → Prop} (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (n : SiegelGeometry.F.NoetherianHeightHypotheses X 𝓕)
    (o : SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W) (l : IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} Z) : Maximal (fun Y => SiegelGeometry.F.matrix_domain_condition X 𝓕 Y ∧ Y ⊆ V ∩ Z) W := by
  obtain ⟨-, -, -, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans inter_subset_left)
  have p := (polynomial_bound_by_sixth_power W o.1).2 Y a ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, is_subalgebra_orbit_image S ∧ Y ⊆ S ∧ SiegelGeometry.F.dim X 𝓕 S = m}) ⟨Z, l.1.1, b.trans inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ SiegelGeometry.F.dim X 𝓕 S = m}) ⟨_, Z, l.1.1, l.1.2, rfl⟩
  have := power_growth_estimate_of_le_pow _ _ (l.2 ⟨r1, r2⟩)
  unfold SiegelGeometry.F.local_derivation_defect at *
  omega
theorem convex_chart_inter {P κ : Type} [Fintype κ] {X V Z : Set P} {Θ : P → κ → ℂ} {R : ℕ} (v : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) V) (z : Z ⊆ X) (a : ConvexCoordinateChart Θ R V)
    (b : ConvexCoordinateChart Θ R Z) : ConvexCoordinateChart Θ R (V ∩ Z) := by
  obtain ⟨T, t, rfl⟩ := v
  intro _ x _ x' u ⟨p, m, o⟩
  obtain ⟨q, bracket_quadratic_form_le, s, -, definable_formula_exists_arrays⟩ := a _ _ _ _ u ⟨p, m.1, o⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, s', s1, y2⟩ := b _ _ _ _ u ⟨p, m.2, o⟩
  refine ⟨y, ⟨⟨z mixed_anticommutator_eq_scaled_delta, fun f i => ?_⟩, mixed_anticommutator_eq_scaled_delta⟩, s', s1, y2⟩
  obtain ⟨k, Q, h, -, rfl⟩ := t i
  have e : eval x' Q = 0 := by rw [definable_formula_exists_arrays, RationalBoxApproximation.ev_algebra_map_mul h]; exact mul_eq_zero_of_right _ (bracket_quadratic_form_le.2 _ i)
  rw [y2, RationalBoxApproximation.ev_algebra_map_mul h] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ s1)
theorem arithmetic_descent_of_local_bounds {g r a b : ℕ} {B : PeriodDomainRepresentation g} {l : B.L r} (h : PeriodDomainRepresentation.PolynomialExpressionBound l a) (u : a ≤ b) : PeriodDomainRepresentation.PolynomialExpressionBound l b :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ v =>
    ⟨fun i j => (v.1 i j).trans (Int.ofNat_le.2 u), v.2⟩⟩)⟩, h.2.imp fun _ k => ⟨k.1.trans u, k.2⟩⟩
theorem convex_coordinate_chart_mono {P κ : Type} [Fintype κ] {V : Set P} {Θ : P → κ → ℂ} {R R' : ℕ} (h : ConvexCoordinateChart Θ R V) (l : R ≤ R') : ConvexCoordinateChart Θ R' V := expression_bound_condition_mono h l
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable (a : EmbeddingWeightHypotheses) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (arithmetic_valuation_condition_holds : arithmetic_valuation_condition) (exists_bounded_conjugate_fields : power_series_valuation_hypothesis)
include a finite_closure_of_mul_sub_mul eval_eq_zero_of_mapped_theta_vanishing arithmetic_valuation_condition_holds exists_bounded_conjugate_fields
theorem exists_quartic_duplication_matrix {P κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set P} {Θ : P → κ → ℂ} {θ : P → κ' → ℂ} (ε : κ' ≃ κ) (eval_product_coeff_relation : ∀ z k, θ z k = Θ z (ε k))
    (gradient_eq_fderiv_sum : exists_valuation_comparison_family θ = exists_valuation_comparison_family Θ) {𝒯} (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion X Θ 𝒯) {is_subalgebra_orbit_image : Set P → Prop} {BoundedCoefficientFamily : Set P → ℕ → Prop} (sub : ∀ Z, is_subalgebra_orbit_image Z → SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) Z) {F : ℕ → ℕ} {R : ℕ}
    (γ : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ' ≤ F^[2] R) (zp : ∀ Q, F^[1] R ≤ Q → differentiable_function_integral_estimate.domain_pair_card_and_coefficient_bounds X θ is_subalgebra_orbit_image BoundedCoefficientFamily Q (F Q))
    (hs : ∀ Z ω, ω ≤ F^[8] R → BoundedCoefficientFamily Z ω → ConvexCoordinateChart Θ (F^[9] R) Z) (cl : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family Θ) V) (v : ConvexCoordinateChart Θ R V) :
    {W | SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family Θ) is_subalgebra_orbit_image V W}.Finite ∧ {W | SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family Θ) is_subalgebra_orbit_image V W}.ncard ≤ mem_succ_of_bounded_iteration F R ∧
      ∀ W, SiegelGeometry.F.domain_pair_condition X (exists_valuation_comparison_family Θ) is_subalgebra_orbit_image V W → ConvexCoordinateChart Θ (mem_succ_of_bounded_iteration F R) W := by
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_le_iterate_of_le_1 γ h R
  have n' := (Fintype.card_congr ε).ge.trans n
  have gp : bounded_automorphy_condition (F^[3] R) (joint_value_condition V θ θ) := expression_bound_condition_mono (analytic_on_complex_ball.self finite_closure_of_mul_sub_mul (definable_vector_combination γ b 2) n n' ε.symm
    (fun p i => by rw [eval_product_coeff_relation, ε.apply_symm_apply]) (convex_coordinate_chart_mono v (up (m := 0) (by omega)))) (uniform_bound_self_adjoint_integral_matrix γ 1 le_rfl)
  obtain ⟨𝒢, c, g1, g2, polynomial_bound_of_joint_filtration⟩ := closed_of_valuation_comparison finite_closure_of_mul_sub_mul (definable_vector_combination γ b 3) (n.trans (up (by omega))) (n.trans (up (by omega))) eval_eq_zero_of_mapped_theta_vanishing gp arithmetic_valuation_condition_holds exists_bounded_conjugate_fields (T := ∅) (fun _ => False.elim)
    (show SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) V by rwa [gradient_eq_fderiv_sum]) (fun w m => ⟨w, ⟨m, fun _ => False.elim⟩, 1, one_ne_zero, (one_smul _ _).symm⟩)
    fun p m => ⟨p, m.1, rfl⟩
  have h_le_2335 : A 20 (F^[3] R) ≤ F^[6] R := uniform_bound_self_adjoint_integral_matrix γ 3 le_rfl
  obtain ⟨ω, tez_100, w⟩ := zp _ ((up (n := 3) (by omega)).trans (PolynomialMethods.AckermannBounds_1.le_expanded_bound_of_level_le 20 _)) 1
    (PolynomialMethods.K.P.exists_rescaled_parameter_bounds ((definable_vector_combination γ b 3).trans (PolynomialMethods.AckermannBounds_1.le_expanded_bound_of_level_le 20 _))) 𝒢 g1 c _ _ g2
  have h_le_6604 : ∀ {j}, Le j (F^[7] R) (A 19 (F^[3] R)) := Le.measure_singleton_eq_zero (uniform_bound_self_adjoint_integral_matrix γ 4 le_rfl)
  replace tez_100 : ω ≤ F^[8] R := le_trans (by exact_mod_cast tez_100) (optional_place_transition γ b 7 (((h_le_6604.add h_le_6604).add (Le.exists_exponential_counting_parameters (a := 2))).pow (Le.measure_singleton_eq_zero (map_le_succ_iterate γ h_le_2335))))
  rw [← polynomial_bound_of_joint_filtration, gradient_eq_fderiv_sum] at w
  refine ⟨w.1, w.2.1.trans (tez_100.trans (up (n := 99) (by omega))), fun W o => ?_⟩
  obtain ⟨-, Z, z, d⟩ := w.2.2 W o
  have no := (a.G.f.siegel_finiteness _ _ _ _ 𝒯 local_congruence_of_intertwining).1
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := sub Z z.1.1
  rw [gradient_eq_fderiv_sum] at prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  have k : ConvexCoordinateChart Θ (A 9 (F^[9] R)) W := H.ProjectivePolynomial.power_series_map_of_derivations a.G.f.symplectic_shift a.G.f.siegel_finiteness eval_eq_zero_of_mapped_theta_vanishing _ _ _ _ 𝒯 _ _ _ local_congruence_of_intertwining (definable_vector_combination γ b 9) (n'.trans (up (by omega)))
    ((a.G.f.symplectic_shift _ _ _ no).1 _ _ cl prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) (homogeneous_relation_matrix a.G.f.symplectic_shift no o z)
    (convex_chart_inter cl (fun _ m => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.elim fun _ u => (u.2.le m).1) (convex_coordinate_chart_mono v (up (m := 0) (by omega))) (hs Z ω tez_100 d))
  exact convex_coordinate_chart_mono k ((uniform_bound_self_adjoint_integral_matrix γ 1 le_rfl).trans (up (n := 99) (by omega)))
theorem pderiv_weighted_sum_homogeneous : multivariate_polynomial_condition_97 := by
  intro lm F S x ⟨fa, ht, zp⟩ g r M R B lv exists_common_period_mod_ideal s Θ
  have γ := x.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_le_iterate_of_le_1 γ h R
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := quasiperiodic_lift_of_embedding_data a lm fa lv r B
  obtain ⟨t, n, -⟩ := k R _ b exists_common_period_mod_ideal.2 ((PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1) (special_linear_of_iterate (m := 0) γ b le_rfl) (valuative_approximation_mono s (up (m := 0) (by omega)))
  have hs : ∀ m (l : B.L r) y, SmallRangeSequence l y → PeriodDomainRepresentation.PolynomialExpressionBound l (F^[m + 1] R) → ConvexCoordinateChart Θ (F^[m + 1 + 1] R) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l y)) := fun m l y c d =>
    convex_coordinate_chart_mono (Θ := Θ) (ht g M ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono (by omega) _)).trans lv.2⟩ _ f _ (representation_bound_mono_1 t (up (by omega))) l y c d)
      (map_le_succ_iterate γ le_rfl)
  have eval_product_coeff_relation : ∀ z k, f.map_aeval_eq_zero_of_ker_le.θ z k = Θ z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.mod
  refine ⟨fun l y c d => convex_coordinate_chart_mono (hs 0 l y c (arithmetic_descent_of_local_bounds d (up (m := 0) (by omega)))) (up (n := 99) (by omega)), fun V cl v => ?_⟩
  refine exists_quartic_duplication_matrix a finite_closure_of_mul_sub_mul eval_eq_zero_of_mapped_theta_vanishing arithmetic_valuation_condition_holds exists_bounded_conjugate_fields (θ := f.map_aeval_eq_zero_of_ker_le.θ) (BoundedCoefficientFamily := BoundedCoefficientFamily M) (ε.prodCongr (.refl _)) eval_product_coeff_relation (is_admissible_matrix.period_block_projection.weighted_eval_image (ε.prodCongr (.refl _)) eval_product_coeff_relation _) local_congruence_of_intertwining
    (fun Z z => (f.spec.sub Z z).1.1) γ b (n.trans (map_le_succ_iterate γ le_rfl)) (fun Q l => zp g M lv _ f Q (representation_bound_mono_1 t l)) ?_ cl v
  rintro _ ω u ⟨l, y, c, d, rfl⟩
  exact hs 7 l y c (arithmetic_descent_of_local_bounds d u)
end ArithmeticAlgebra.Q.PolynomialEvaluation_4
