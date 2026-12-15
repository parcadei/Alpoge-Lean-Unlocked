import P.ConnectedUniformizationIdentity_M27032
import P.ExistsIntermediateFieldWithIndepGenera_M80035
import P.ExistsIntermediateFieldDescent_M42255
import P.ExistsPullbackGraphSubgroup_M34613
import P.TrdegOfIndependentCoordinatePolynomial_M91825
import P.HomogeneousVanishingBound_M94583
import P.PowerSeriesEvaluationCondition_M24435

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticAlgebra.BoundedPolynomialData
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.exponential_coordinate_list Set Filter MvPolynomial
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart)
theorem finite_height_axioms (n δ : ℕ) : {χ : complex_coordinate_condition n ℚ | HeightAxioms δ χ}.Finite := Finite.pi' fun _ => (((finite_Icc (-δ : ℤ) δ).prod (finite_le_nat δ)).preimage
  (f := fun q : ℚ => (q.num, q.den)) fun _ _ _ _ e => Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).subset
    fun q (u : q.num.natAbs ≤ δ ∧ q.den ≤ δ) => ⟨⟨show _ ≤ q.num by omega, show q.num ≤ _ by omega⟩, u.2⟩
theorem polynomial_bound_of_real_estimate (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (mollify_support_and_fderiv : local_conjugate_weight_compatibility) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (ch : intermediate_valuation_condition_2) (exi_145 : intermediate_field_polynomial_condition_5) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15)
    (he : PolynomialMethods.K.polynomial_matrix_kernel_and_preimage_bounds) : exists_monotone_family_parameter := fun n D μ₀ h₀ g r B 𝔲 e M κ _ θ Γ lm gp => by
  obtain ⟨M0, lie_word_functional_list, ⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩, h_arg_1630, b⟩ := lm.norm_kronecker_eq_mul
  obtain ⟨𝒯, dyadic_quadratic_valuation_bound⟩ := lm.mod
  obtain ⟨B₀, k₀, χ₀, E, K⟩ := ZeroFreePolydisc.addition_formula_derivatives y.cone ch weighted_projectors_mul_inverse h₀
  have top : exists_uniform_specialization_bounds D μ₀ ⊤ = prime_quotient_substitution_relations D μ₀ := Set.ext fun μ => and_iff_left (finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun _ => trivial)
  obtain ⟨ad, -, weighted_idempotent_presentation⟩ := (mollify_support_and_fderiv n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have galois_valuation_estimate : lie_subspace_compatible (e.root_system_element ⊤) (e.σ μ₀) := ⟨ad.1.exists_spanning_field_generators a.l, finite_scale_index.L.lie_compatible_of_small_range ad.2⟩
  obtain ⟨G, Φ, π, exists_congruent_lift_of_small_coordinates⟩ := exists_iterate_stable_prime_subset a y d t lc (analytic_action_of_algebraic_data a).deriv_eq_sub_base_value M0 lie_word_functional_list galois_valuation_estimate
  have sum_mul_map_sub_sum := (lm.alg _ _ galois_valuation_estimate).1
  rw [weighted_idempotent_presentation, top] at exists_congruent_lift_of_small_coordinates sum_mul_map_sub_sum
  have X := fun μ m => exists_congruent_lift_of_small_coordinates.im.2 ⟨μ, m, rfl⟩
  have sp : ∀ δ, ∀ᶠ c in atTop, ∀ F ∈ bounded_degree_functions_1 D.box_parametrization_bot μ₀ Γ δ, ∀ p ∈ prime_quotient_substitution_relations D μ₀, F p ≠ 0 → ∃ P, CommonFormallyEtaleHypersurfaceChart univ c P ∧
      eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ ∈ prime_quotient_substitution_relations D μ₀, F μ = 0 → eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (e.σ μ)) P = 0 := fun δ =>
    ((eventually_all_finite (finite_le_nat δ)).2 fun k _ => (finite_height_axioms n δ).toFinset.powerset.eventually_all.2 fun s _ =>
      uniformization_orbit_comparison weighted_projectors_mul_inverse fx im h₀ e a y exi_145 gp g_of_lefschetz_and_symmetric_operators b k s exists_congruent_lift_of_small_coordinates (fun R => ⟨_, fun σ μ ν _ _ N u v w => (he ℂ σ μ ν (R + 65536) N le_add_self (le_add_right u)
        (le_add_right v) fun i j => le_add_right (w i j)).1⟩) (analytic_action_of_algebraic_data a) M0 dyadic_quadratic_valuation_bound sum_mul_map_sub_sum).mono fun c u F ⟨k, l, s, f, f1, f2⟩ p m z =>
      let ⟨F', v⟩ := K.ex p m
      (u k l s (Finset.mem_powerset.2 fun χ o => (Finite.mem_toFinset _).2 (f1 χ o).1) f (fun χ o => ⟨(f1 χ o).2.1.1, (f1 χ o).2.1.2,
        (f1 χ o).2.1.3, (f1 χ o).2.1.4, (f1 χ o).2.1.5⟩) p F' v (mt (f2 p F' v).2 z)).imp fun P w => ⟨w.1, w.2.1, fun μ m z =>
          let ⟨F', v⟩ := K.ex μ m; w.2.2 μ F' v ((f2 μ F' v).1 z)⟩
  obtain ⟨T₀, s₀, z₀⟩ := sum_mul_map_sub_sum.1
  choose k Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun f : T₀ => s₀ f.2
  obtain ⟨T, q⟩ := finite_extension_valuation_criterion Q
  have dependent_pair_germ_bound : ∀ {c P}, CommonFormallyEtaleHypersurfaceChart univ c P → ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ z ∈ mem_of_iterate_smul_relation M {e.σ μ},
      (eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) P = 0 ↔ eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (e.σ μ)) P = 0) := fun ⟨⟨_, _, h⟩, h'⟩ μ m z u =>
    is_admissible_matrix.vanishes_iff_of_homogeneous_elimination ⟨_, _, h, h', rfl⟩ (exists_homogeneous_elimination_1 y (a.b.adm_100 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators) b (X μ m) u).1
  choose N h using fun δ => eventually_atTop.1 (((sp δ).and (T.eventually_all.2 fun j _ => eventually_ge_atTop (k j))).and
    (valuation_of_transcendence_basis K gp.1 (Θ := fun μ => exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (e.σ μ)) (fun i => ⟨_, ((matrix_index_condition.root_action_weight_condition weighted_projectors_mul_inverse h₀ e a y M i.1).mul
      (matrix_index_condition.paired_bounds_of_pullback weighted_projectors_mul_inverse h₀ e a y (b.integral_of_derivation_valuation_bounds i.2))).is_integral_quotient_of_prime_tests weighted_projectors_mul_inverse h₀⟩) (fun μ m => dyadic_quadratic_valuation_bound.ne _ (X μ m)) (fun γ u μ m => (exists_homogeneous_elimination_1 y (a.b.adm_100 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators) b (X μ m)
        ((gp.2.2 μ m _ (lifted_field_basis_transform (F := 0) (gp.1.1 γ u) m).1).1.2 ⟨γ, u, 0, zero_mem _, by rw [finite_scale_index.L.ad_zero_2, add_zero, mul_one]⟩)).1)
          (H := HeightAxioms) (fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)) (fun c F u p m z => (sp c).exists.elim fun _ v => (v F u p m z).imp fun _ => And.right) δ))
  refine ⟨partialSups N, (partialSups N).monotone, fun δ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h δ _ (le_partialSups N δ)
  refine ⟨fun V ⟨S, s, w⟩ => ?_, fun Z ⟨𝒢, s, w⟩ => ⟨{F ∈ bounded_degree_functions_1 D.box_parametrization_bot μ₀ Γ _ | ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ Z → F μ = 0}, fun _ u => u.1,
    Set.ext fun p => and_congr_right fun m => ⟨fun u F v => v.2 p m u, fun u => w.ge ⟨X p m, fun P v => by_contra fun z =>
      let ⟨F, i, j, l⟩ := h3 P (s P v) p m z; j (u F ⟨i, fun μ m o => l μ m ((w.le o).2 P v)⟩)⟩⟩⟩⟩
  have o := fun z (u : z ∈ mem_of_iterate_smul_relation M (e.σ '' V)) => z₀.le (orbit_locus_mono (image_mono fun μ m => (w.le m).1) u)
  refine ⟨{P | CommonFormallyEtaleHypersurfaceChart univ _ P ∧ ∀ z ∈ mem_of_iterate_smul_relation M (e.σ '' V), eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) P = 0}, fun _ u => u.1, Set.ext fun z =>
    ⟨fun u => ⟨(o z u).1, fun P v => v.2 z u⟩, fun ⟨m, u⟩ => ?_⟩⟩
  obtain ⟨γ, i, β, j, _, ⟨p, m', rfl⟩, l⟩ := z₀.ge ⟨m, fun f v => by_contra fun x =>
    let ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := q _ ⟨f, v⟩ ((congrFun (eva_104 ⟨f, v⟩) z).symm.trans_ne x)
    deriv_eq_sub_base_value (u _ ⟨⟨⟨_, h2 j derivation_coordinate_eq_sum, bracket_quadratic_form_le j⟩, definable_formula_exists_arrays j⟩, fun z v => (congrFun (eva_104 j) z).symm.trans ((o z v).2 _ j.2)⟩)⟩
  refine ⟨γ, i, β, j, _, ⟨p, w.ge ⟨m', fun F v => by_contra fun x => ?_⟩, rfl⟩, l⟩
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h1 F (s v) p m' x
  refine p2 ((dependent_pair_germ_bound p1 p m' z ⟨γ, i, β, j, _, rfl, l⟩).1 (u P ⟨p1, ?_⟩))
  rintro z ⟨γ, i, β, j, _, ⟨μ, m, rfl⟩, l⟩
  exact (dependent_pair_germ_bound p1 μ (w.le m).1 z ⟨γ, i, β, j, _, rfl, l⟩).2 (projection_eq_of_bracket_eq_zero μ (w.le m).1 ((w.le m).2 F v))
end ArithmeticAlgebra.BoundedPolynomialData
