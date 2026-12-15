import P.FilteredSectionOneIff_M65708
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81660
import P.ValuationCriterionOfAuxiliaryHypothese_M40387
import P.AdMulResidueEqZero_M41786
import P.PairingRadicalEqZero_M95035
import P.ExistsIndependentSubfamilySpanEq_M42312

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open Matrix MvPolynomial Filter Topology finite_scale_index.analytic_on_complex_ball.P finite_scale_index.L
open finite_scale_index.weight_submonoid (is_dependent_over_set)
open finite_scale_index.weight_submonoid.P (mem_algebraic_numbers_iff_1)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open W (valuative_differential_condition TaggedMatrixPreservation coordinate_set_bound_1 bounded_complex_family integral_matrix_candidates)
variable {D : IsHypersurfacePresentation} {M k k' : ℕ} {f f' : complex_coordinate_condition D.n ℝ → ℂ}

theorem field_tower_polynomial_criterion (p : 0 < M) (d : 3 ∣ M) : Sig_100 D (D.norm_kronecker_eq_mul M) ((D.norm_kronecker_eq_mul M).relIndex (D.norm_kronecker_eq_mul 3)) := by
  have : NeZero M := ⟨p.ne'⟩
  let ψ : transform_compatible D.n ℤ →+* transform_compatible D.n (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix
  have : Finite (transform_compatible D.n (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
  have le : ((Units.map ψ.toMonoidHom).comp (D.norm_kronecker_eq_mul 3).subtype).ker ≤ (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 3) := fun γ h => by
    have z : ψ (γ.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h
    exact Subgroup.subset_closure ⟨admissible_of_mem_level γ.2, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (congrFun₂ z i j)⟩
  exact ⟨Subgroup.closure_mono fun γ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩,
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le).index_ne_zero, le_rfl⟩
theorem tripotent_decomposition_mul (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M k' f') : D.OrthogonalTripotentDecomposition M (k + k') fun y => f y * f' y :=
  ⟨(intertwining_condition D).mul_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, pow_add, mul_mul_mul_comm]⟩
theorem tripotent_decomposition_sub (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M k f') : D.OrthogonalTripotentDecomposition M k fun y => f y - f' y :=
  ⟨(intertwining_condition D).sub_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, mul_sub]⟩
theorem orthogonal_decomposition_pow (h : D.OrthogonalTripotentDecomposition M k f) (a : ℕ) : D.OrthogonalTripotentDecomposition M (k * a) fun y => f y ^ a :=
  ⟨(intertwining_condition D).pow_mem h.1 a, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, mul_pow, pow_mul]⟩
theorem span_maximal_ideal_iff {r : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (s : Span D D.X (D.OrthogonalTripotentDecomposition M k) z) :
    D.OrthogonalTripotentDecomposition M k f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X := by
  refine ⟨fun h => ?_, fun ⟨f', m, e⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := s.2 f h
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, rfl⟩, fun y hy => (hb y hy).trans (Finset.sum_apply y _ fun i => b i • fun y => z y i).symm⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  refine ⟨mem_of_eq_on_domain (sum_mem (S := intertwining_condition D) fun i _ => (intertwining_condition D).smul_mem (s.1 i).1 (b i)) e, fun γ m y hy => ?_⟩
  rw [e hy, e (matrix_action_mem_of_maps_le (admissible_of_mem_level m) hy), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (b i * ·) ((s.1 i).2 γ m y hy)).trans (mul_left_comm _ _ _)
theorem polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4 := polynomial_continuity_of_matrix_extension lie_norm_bound lie_matrix_norm_bound
theorem subset_closure_analytic_locus : D.X ⊆ closure {x | D.complex_matrix_function_condition x} := fun x hx =>
  closure_mono (fun _ => And.right) ((polynomial_continuity_condition_holds_1 D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩)
theorem power_series_lift_of_generators {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {x : complex_coordinate_condition D.n ℝ} {i : κ} (n : θ x i ≠ 0) {Q : MvPolynomial κ ℂ}
    (q : Q.IsHomogeneous k) : eval (θ x) Q = θ x i ^ k * eval (exists_intermediate_field_with_indep_generators θ i x) Q :=
  (congrArg (eval · Q) (show θ x = θ x i • exists_intermediate_field_with_indep_generators θ i x from _root_.funext fun _ => (mul_div_cancel₀ _ n).symm)).trans (BoundedIntegralSolution.homogeneous_ideal_vanishes_smul q _ _)

theorem coordinate_set_estimate (pairing_eq_zero_of_weight_sum_ne_zero_1 : valuation_regularity_condition) (c : HomogeneousConePresentation D) (b : ContainsSpecialLinear_1 D) {w r Δ g e : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (E : TaggedMatrixPreservation D M w z Δ) (matrix_transform_complexity : ∀ y ∈ D.X, z y ≠ 0)
    {A : Set _} {B : ℝ} (matrix_transform_bound_mono_1 : coordinate_set_bound_1 D M (2 * w) A) (hA : ∀ y ∈ A, D.sd y = 0 ∧ bounded_complex_family B (z y)) {κ ι : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ}
    (wt : RationalBoxApproximation.DifferentialHeightData D M θ k) (al : ∀ x, D.complex_matrix_function_condition x → ∃ i, θ x i ≠ 0 ∧ ∀ j, is_dependent_over_set (exists_intermediate_field_with_indep_generators θ i x j)) {G : ι → complex_coordinate_condition D.n ℝ → ℂ} (g1 : ∀ J, D.OrthogonalTripotentDecomposition M g (G J))
    (g2 : ∀ y ∈ D.X, ∃ J, G J y ≠ 0) (lift_compatibility_of_intertwining : ∀ x, D.complex_matrix_function_condition x → ∀ I J, is_dependent_over_set (G I x / G J x)) (theta_valuation_criterion : w + g = k * e) :
    ∃ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
      (∃ y ∈ D.X, ∃ i, eval (θ y) (P i) ≠ 0) ∧ ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (θ y) (P i)) = s • z y := by
  choose P p1 p2 using fun i J => (wt.2 e _).1 (theta_valuation_criterion ▸ tripotent_decomposition_mul (E.exists_valuation_comparison_family i) (g1 J))
  obtain ⟨x₀, x0⟩ := closure_nonempty_iff.1 ⟨_, subset_closure_analytic_locus (exists_bounded_polynomial_coefficients (D := D))⟩
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (matrix_transform_complexity x₀ x0.1)
  obtain ⟨J₀, power_growth_estimate_of_le_pow⟩ := g2 x₀ x0.1
  obtain ⟨c₀, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := al x₀ x0
  obtain ⟨l, Λ, l1, exists_square_decomposition_of_quartic, exi_119⟩ := weight_submonoid.P.proj κ (right_ne_zero_of_mul (((p2 i₀ J₀ x₀ x0.1).trans (power_series_lift_of_generators polynomial_bound_by_sixth_power (p1 i₀ J₀))).symm.trans_ne
    (mul_ne_zero n1 power_growth_estimate_of_le_pow)))
  have bracket_quadratic_form_le := fun i J => (exi_119 (P i J)).1 e (p1 i J)
  have key : ∀ x, D.complex_matrix_function_condition x → ∀ i I j J α β, is_dependent_over_set α → is_dependent_over_set β → z x i * G I x * α = z x j * G J x * β →
      eval (θ x) (map Alg_100.subtype (Λ (P i I))) * α = eval (θ x) (map Alg_100.subtype (Λ (P j J))) * β := fun x h i I j J α β a a' u => by
    obtain ⟨t, t1, t2⟩ := al x h
    rw [p2 i I x h.1, p2 j J x h.1, power_series_lift_of_generators t1 (p1 i I), power_series_lift_of_generators t1 (p1 j J), mul_assoc, mul_assoc] at u
    rw [power_series_lift_of_generators t1 (bracket_quadratic_form_le i I), power_series_lift_of_generators t1 (bracket_quadratic_form_le j J), mul_assoc, mul_assoc, (exi_119 _).2 _ t2, (exi_119 _).2 _ t2, ← exists_square_decomposition_of_quartic _ _ a, ← exists_square_decomposition_of_quartic _ _ a',
      mul_left_cancel₀ (pow_ne_zero _ t1) u]
  have mixed_sum_le_cube : eval (θ x₀) (map Alg_100.subtype (Λ (P i₀ J₀))) ≠ 0 := by
    rw [power_series_lift_of_generators polynomial_bound_by_sixth_power (bracket_quadratic_form_le _ _), (exi_119 _).2 _ eight_mul_sq_le_add_three_cube, l1, mul_one]; exact pow_ne_zero _ polynomial_bound_by_sixth_power
  have definable_formula_exists_arrays : ∀ i μ, IsAlgebraic ℚ ((map Alg_100.subtype (Λ (P i J₀))).coeff μ) := fun i μ => by
    rw [coeff_map]; exact mem_algebraic_numbers_iff_1.1 (Subtype.prop _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → ι → MvPolynomial κ ℂ, ∀ i J, map Alg_100.subtype (Λ (P i J)) = Q i J := ⟨_, fun _ _ => rfl⟩
  simp only [hQ] at bracket_quadratic_form_le definable_formula_exists_arrays key mixed_sum_le_cube
  have projective_realization_bound : ∀ i J, D.OrthogonalTripotentDecomposition M (w + g) fun y => eval (θ y) (Q i J) := fun i J => theta_valuation_criterion ▸ (wt.2 e _).2 ⟨_, bracket_quadratic_form_le i J, fun _ _ => rfl⟩
  have : Nonempty ι := ⟨J₀⟩
  choose! τ hτ using g2
  have con : ∀ i I J, Set.EqOn (fun x => eval (θ x) (Q i I) * G J x) (fun x => eval (θ x) (Q i J) * G I x) D.X := fun i I J =>
    Set.EqOn.of_subset_closure (s := {x | D.complex_matrix_function_condition x}) (fun x h => by
      have := key x h i I i J _ _ (lift_compatibility_of_intertwining x h J (τ x)) (lift_compatibility_of_intertwining x h I (τ x)) (by ring)
      rwa [mul_div_assoc', mul_div_assoc', div_left_inj' (hτ x h.1)] at this) (continuous_on_directional_derivative c (tripotent_decomposition_mul (projective_realization_bound i I) (g1 J)).1.1)
      (continuous_on_directional_derivative c (tripotent_decomposition_mul (projective_realization_bound i J) (g1 I)).1.1) (fun _ q => q.1) subset_closure_analytic_locus
  obtain ⟨u, hu⟩ : ∃ u : Fin r → complex_coordinate_condition D.n ℝ → ℂ, ∀ i J, ∀ y ∈ D.X, eval (θ y) (Q i J) = u i y * G J y :=
    ⟨fun i y => eval (θ y) (Q i (τ y)) / G (τ y) y, fun i J y hy => by
      rw [div_mul_eq_mul_div, eq_div_iff (hτ y hy)]; exact con i J (τ y) hy⟩
  have transform_polynomial_pair : ∀ i, D.OrthogonalTripotentDecomposition M w (u i) := fun i => filtered_section_one_iff.1 (pairing_eq_zero_of_weight_sum_ne_zero_1 D _ _ w g _ _ _ E.pos.1 b (field_tower_polynomial_criterion E.pos.2.1 E.pos.2.2.1) (filtered_section_one_iff.2 (projective_realization_bound i J₀))
    (filtered_section_one_iff.2 (g1 J₀)) ⟨x₀, x0.1, power_growth_estimate_of_le_pow⟩ ((pull_differentiable_germ_iff c).2 fun v wed_100 => by
      have n := hτ _ (c.bij.1 v wed_100).1
      have a := analytic_at_cone_coordinates c (g1 (τ (c.pt v))).1.1 v wed_100
      exact (((analytic_at_cone_coordinates c (projective_realization_bound i (τ (c.pt v))).1.1 v wed_100).div a n).congr (((a.continuousAt.eventually_ne n).and
        (c.op.1.eventually_mem wed_100)).mono fun v' m => (div_eq_iff m.1).2
          (hu i _ _ (c.bij.1 v' m.2).1))).differentiableAt.differentiableWithinAt) (hu i J₀))
  refine ⟨fun i => Q i J₀, fun i => ⟨bracket_quadratic_form_le i J₀, definable_formula_exists_arrays i⟩, ⟨x₀, x0.1, i₀, mixed_sum_le_cube⟩, fun y hy => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (matrix_transform_complexity y hy)
  refine ⟨u j y * G J₀ y / z y j, _root_.funext fun i => ?_⟩
  have par := matrix_transform_bound_mono_1.2 _ (two_mul w).ge _ (tripotent_decomposition_sub (tripotent_decomposition_mul (transform_polynomial_pair i) (E.exists_valuation_comparison_family j)) (tripotent_decomposition_mul (transform_polynomial_pair j) (E.exists_valuation_comparison_family i))) (fun x m => by
    obtain ⟨a1, -, s, s0, a2⟩ := hA x m
    have hx := matrix_transform_bound_mono_1.1 m
    have := key x (((polynomial_continuity_condition_holds_1 D).2.1 x hx).2 a1) i (τ x) j (τ x) _ _ ((a2 j).1.isAlgebraic.extendScalars Int.cast_injective)
      ((a2 i).1.isAlgebraic.extendScalars Int.cast_injective) (by ring)
    rw [hu _ _ x hx, hu _ _ x hx] at this
    exact mul_left_cancel₀ (mul_ne_zero (hτ x hx) s0) (by linear_combination this)) y hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hu _ _ y hy]
  linear_combination G J₀ y * par

theorem bounded_complexity_polynomial_locus (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (wo : holds_after_finite_extension.analytic_regularity_3) (analytic_comparison_of_trace : fib_100.analytic_condition_on_polynomials) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility) (pairing_eq_zero_of_weight_sum_ne_zero_1 : valuation_regularity_condition) (S : DerivationEmbeddingInvariance) : theta_relation_condition_2 S :=
  fun D M w r z Δ A B b E sp matrix_transform_bound_mono_1 hA => by
  generalize S.C D = C
  obtain ⟨-, p, d, wei_121, -⟩ := E.pos
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have count_le_succ_height_mul_pi := lie_trace_nondegeneracy_of_extension lie_norm_bound lie_matrix_norm_bound hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2
  have wz := fib_100.Ab.analytic_condition_of_trace lie_norm_bound lie_matrix_norm_bound count_le_succ_height_mul_pi
  have bs := (C.base M p d).1
  obtain ⟨k, wt⟩ := bs.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  obtain ⟨a, a0, ha⟩ := weight_submonoid.P.exists_homogeneous_auxiliary_family c a2 canonical_heights count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace pc hk p d wt
  obtain ⟨⟨β, hβ⟩, -⟩ := polynomial_differential_condition_15.ContinuousMatrix_1.valuation_criterion_of_auxiliary_hypotheses lie_norm_bound lie_matrix_norm_bound matrix_reduction_of_auxiliary_bounds D
  have al : ∀ x, D.complex_matrix_function_condition x → ∃ i, C.θ M x i ≠ 0 ∧ ∀ j, is_dependent_over_set (exists_intermediate_field_with_indep_generators (C.θ M) i x j) := fun x h => (Function.ne_iff.1 (bs.model.ne x h.1)).imp
    fun i n => ⟨n, weight_submonoid.P.dependent_frame_coordinate a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria pc hk p d h ((canonical_heights D 1).2 1 (admissible_of_mem_level (D.norm_kronecker_eq_mul 1).one_mem)) i⟩
  have exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition M (k + 1) fun y => C.θ M y i := fun i =>
    mul_one (k + 1) ▸ (wt.2 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  refine ⟨wei_121, fun f => span_maximal_ideal_iff sp, w * (1 + k * (c.N + 1)), coordinate_set_estimate pairing_eq_zero_of_weight_sum_ne_zero_1 c b E (fun y hy n => ?_) matrix_transform_bound_mono_1 hA wt al
    (G := fun (J : Fin (c.N + 1) → _) y => fib_100.exists_auxiliary_polynomial_degree_bound c (fun i x => C.θ M x (J i)) y ^ (k * w))
    (fun J => orthogonal_decomposition_pow (wo D c M _ (fun i x => C.θ M x (J i)) fun i => exists_valuation_comparison_family _) _) (fun y hy => ?_) (fun x h I J => ?_) (by ring)⟩
  · obtain ⟨J, blo_104⟩ := E.scalar_eq_zero_of_tangent_relation β hβ y hy
    exact blo_104 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  · have : ∃ J : Fin (c.N + 1) → _, fib_100.exists_auxiliary_polynomial_degree_bound c (fun i x => C.θ M x (J i)) y ≠ 0 := by
      first | exact (wz D M _ _ _ p d bs c y hy).2 | exact (wz D M _ _ _ bs c y hy).2 | exact (wz D M _ _ _ p bs c y hy).2
    exact this.imp fun J n => pow_ne_zero _ n
  obtain ⟨i, n, t⟩ := al x h
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := ha I
  obtain ⟨Q', r1, r2, add_le_mul_add_div⟩ := ha J
  have ev : ∀ Q : MvPolynomial _ ℂ, (∀ ν, is_dependent_over_set (Q.coeff ν)) → eval (exists_intermediate_field_with_indep_generators (C.θ M) i x) Q ∈ Alg_100 := fun Q h => by
    rw [eval_eq]
    exact sum_mem fun ν _ => mul_mem (mem_algebraic_numbers_iff_1.2 (h ν)) (prod_mem fun j _ => pow_mem (mem_algebraic_numbers_iff_1.2 (t j)) _)
  rw [← div_pow]
  refine (IsAlgebraic.of_pow wt.1 ?_).pow _
  rw [div_pow, eva_104 x h.1, add_le_mul_add_div x h.1, mul_div_mul_left _ _ a0, power_series_lift_of_generators n bracket_quadratic_form_le, power_series_lift_of_generators n r1, mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact mem_algebraic_numbers_iff_1.1 (div_mem (ev Q definable_formula_exists_arrays) (ev Q' r2))

end finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
