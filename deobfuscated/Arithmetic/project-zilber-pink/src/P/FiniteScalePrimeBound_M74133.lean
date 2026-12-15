import P.RationalBoxApproximation_M21107
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Ab
open Matrix
open L (SurjectiveParabolicLieEndomorphism exists_congruent_lift_of_small_coordinates canonical_heights)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le)
open W (aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation valuative_differential_condition)
open indexed_polynomial_row (Sig_100 coordinate_set_bound IntegralMatrixWitness BoundedTranscendenceData ideal_tuple_condition exists_local_analytic_test fixes_complex_span log_height_le_finrank_mul scaling_hypothesis polynomial_differentiation_condition differential_polynomial_condition_5)
open analytic_on_complex_ball (smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {M N d d' : ℕ} {x y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {a g : growth_subalgebra D.n} {γ : matrix_transformation_group D.n}
  {Ξ h_arg_3910 : Set (complex_coordinate_condition D.n ℝ)} {δ : growth_subalgebra D.n × growth_subalgebra D.n}
variable (cn : smooth_continuity_condition_2)
include cn
variable (up : polynomial_differentiation_condition) (exists_valuation_comparison_family : differential_polynomial_condition_5) {w r Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (E : TaggedMatrixPreservation D 3 w z Δ) (lv : Sig_100 D Γ M)
include up exists_valuation_comparison_family E lv
section
variable (n : D.lie_subspace_compatible U x) (pr : D.dyadic_quadratic_valuation_bound U x < mollify_support_and_fderiv D.L D.y₀) (dg : BoundedTranscendenceData D (D.norm_kronecker_eq_mul 3) U x d)
include n pr dg
end
omit E lv
theorem finite_scale_prime_bound [PolynomialMethods.T.Sc] (fx : finite_scale_index.indexed_polynomial_row.T.scaling_hypothesis) : finite_scale_index.finitary_prime_condition.T.polynomial_field_descent_condition := by
  intro n
  obtain ⟨c, hc⟩ := fx n 2
  refine ⟨4 * c + (4 * (n * n) + 4 * (n * n) + (4 * (n * n) + 4 * (n * n) + ((1 + n) * (2 * n) + 4 * c))),
    fun D k r z Δ N M I Γ 𝒢 nn E lv h => ?_⟩
  classical
  choose h s s1 s2 using h
  have h1 := fun δ g m => (h δ g m).2.2.1 δ.1 (by simp)
  have h2 := fun δ g m => (h δ g m).2.2.1 δ.2 (by simp)
  rcases N.eq_zero_or_pos with rfl | is_compatible_lie_extension
  · exact coordinate_set_bound_mono coordinate_bound_empty (fun y ⟨δ, g, m, _⟩ => (h1 δ g m).2.1.false) (Nat.zero_le _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + N + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : Δ + 3 * N ^ 2 + 2 ≤ Y ^ 4 := by
    have : 2 ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have := Nat.pow_le_pow_left (show N ≤ Y by omega) 2
    have := Nat.le_self_pow two_ne_zero Y
    rw [show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]; omega
  have projection_eq_of_bracket_eq_zero : Δ + D.n ≤ Y ^ (1 + n) := by
    have := Nat.mul_le_mul_left Y (Nat.lt_pow_self (n := n) (show 1 < Y by omega))
    have := Nat.le_mul_of_pos_left n (show 0 < Y by omega)
    rw [pow_add, pow_one, Nat.mul_succ] at *; omega
  have fd : ∀ m (x : Fin m → _) (δ : Fin m → _), (∀ i, x i ∈ D.X ∧ ThetaLevelHypotheses (δ i) (x i) ∧ (𝒢 (δ i)).Nonempty) →
      (Function.Injective fun i => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (3 * N ^ 2)) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det (δ i))) (x i))) → ∃ d : Fin m → ℕ, ∑ i, d i ≤ Y ^ (4 * c) ∧
        ∀ i, D.SmallRangeSequence (fixes_complex_span (det_linear_evaluations_eq_det_mul_det (δ i))) (x i) ∧ BoundedTranscendenceData D (D.norm_kronecker_eq_mul 3) (fixes_complex_span (det_linear_evaluations_eq_det_mul_det (δ i))) (x i) (d i) := fun m x δ a b =>
    (hc D k r z Δ N _ m x (fun i => det_linear_evaluations_eq_det_mul_det (δ i)) nn E (by positivity) dvd_rfl (fun i => let ⟨u, v, g, t⟩ := a i; ⟨u, Fin.forall_fin_two.2
      ⟨⟨conjugate_diagonal_quadratic_le (h1 _ g t).1, (h1 _ g t).2, v.1⟩, conjugate_diagonal_quadratic_le (h2 _ g t).1, (h2 _ g t).2, v.2⟩⟩) b).imp fun d e =>
      ⟨e.1.trans (p1 _ _ _ _ p2 le_rfl), fun i => ⟨(e.2 i).1, fun k f u => (e.2 i).2 k f fun j =>
        ⟨(u j).1, fun γ v => (u j).2 γ (generated_le_of_subset (dvd_mul_right _ _) v)⟩⟩⟩
  have pt : ∀ x ∈ D.X, coordinate_set_bound D Γ {y | ∃ δ, ThetaLevelHypotheses δ x ∧ ∃ g ∈ 𝒢 δ, y ∈ aeval_eq_zero_iff_of_prime_relation g⁻¹.1 '' D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) x}
      (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * (Y ^ (4 * (n * n)) * Y ^ (4 * (n * n)) * I * (Y ^ ((1 + n) * (2 * n)) * Y ^ (4 * c)))) := by
    intro x m
    obtain ⟨t, t1, t2⟩ := integral_coordinate_specialization cn m is_compatible_lie_extension
    replace t1 := t1.trans (p1 _ 4 _ _ (by omega) (Nat.mul_le_mul nn nn))
    replace t1 := (Finset.card_product t t).trans_le (Nat.mul_le_mul t1 t1)
    replace t2 : ∀ δ, ThetaLevelHypotheses δ x → ∀ g ∈ 𝒢 δ, δ ∈ t ×ˢ t := fun δ f g u => Finset.mem_product.2
      ⟨t2 _ (conjugate_diagonal_quadratic_le (h1 _ g u).1) (h1 _ g u).2 f.1, t2 _ (conjugate_diagonal_quadratic_le (h2 _ g u).1) (h2 _ g u).2 f.2⟩
    refine coordinate_set_bound_mono (coordinate_bound_finset_union ((t ×ˢ t).filter fun δ => ThetaLevelHypotheses δ x ∧ (𝒢 δ).Nonempty)
      (F := fun δ => {y | ∃ g ∈ 𝒢 δ, y ∈ aeval_eq_zero_iff_of_prime_relation g⁻¹.1 '' D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) x}) fun δ u => ?_)
      (fun y ⟨δ, f, g, u, v⟩ => ⟨δ, Finset.mem_filter.2 ⟨t2 δ f g u, f, g, u⟩, g, u, v⟩)
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans t1))
    obtain ⟨f, g₀, u₀⟩ := (Finset.mem_filter.1 u).2
    obtain ⟨d, d1, d2⟩ := fd 1 (fun _ => x) (fun _ => δ) (fun _ => ⟨m, f, g₀, u₀⟩) (Function.injective_of_subsingleton _)
    have galois_valuation_estimate := L.lie_compatible_of_small_range (d2 0).1
    refine coordinate_set_bound_mono (complex_matrix_reduction_consequences cn up exists_valuation_comparison_family E lv galois_valuation_estimate (exists_domain_pair E.pos.1 (conjugate_diagonal_quadratic_le (h1 _ _ u₀).1) (h _ _ u₀).2.1 galois_valuation_estimate fun _ a => mem_stabilizer_of_le.1 a 0) (d2 0).2
      ((t ×ˢ t).biUnion fun δ => (s δ).image (↑)) _ fun g u => ⟨conjugate_diagonal_quadratic_le (h δ g u).1, fun γ v => ?_⟩) subset_rfl
      (Nat.mul_le_mul ((Finset.card_biUnion_le_card_mul _ _ I fun δ _ => Finset.card_image_le.trans (s1 δ)).trans
        (Nat.mul_le_mul_right _ t1)) (Nat.mul_le_mul (p1 _ _ _ _ projection_eq_of_bracket_eq_zero (by omega)) (by simpa using d1)))
    have u' := (h δ g u).2.2.2 _ ⟨γ, v.1, rfl⟩
    obtain ⟨a, a1, a2⟩ := s2 _ _ u'
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := v.2.ge ((mem_fixed_locus_iff f).2 ⟨m, f⟩)
    have := ((mem_fixed_locus_iff f).1 mixed_anticommutator_eq_scaled_delta).2.exists_alg_equiv_of_fixed_values (exists_factorial_unit_threshold_of_std γ)
    rw [lift_action_eq_arithmetic_action, y2] at this
    exact Finset.mem_biUnion.2 ⟨_, t2 _ this _ u', Finset.mem_image.2 ⟨a, a1, QuotientGroup.eq.2 a2⟩⟩
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Set (Set (complex_coordinate_condition D.n ℝ)), ∀ S, S ∈ 𝒮 ↔ ∃ x δ, (x ∈ D.X ∧ ThetaLevelHypotheses δ x ∧ (𝒢 δ).Nonempty) ∧
      mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (3 * N ^ 2)) (D.analytic_sequence_of_auxiliary_hypotheses (fixes_complex_span (det_linear_evaluations_eq_det_mul_det δ)) x) = S := ⟨_, fun _ => Iff.rfl⟩
  choose! ξ η x1 deformed_anticommutator using fun S => (hS S).1
  have cd : ∀ T : Finset (Set (complex_coordinate_condition D.n ℝ)), ↑T ⊆ 𝒮 → T.card ≤ Y ^ (4 * c) := fun T u => by
    have v := fun i => u (T.equivFin.symm i).2
    obtain ⟨d, d1, d2⟩ := fd _ _ _ (fun i => x1 _ (v i)) fun i j e =>
      T.equivFin.symm.injective (Subtype.ext ((deformed_anticommutator _ (v i)).symm.trans (e.trans (deformed_anticommutator _ (v j)))))
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum _ d 1 fun i _ => Nat.pos_of_ne_zero fun z => ?_).trans d1)
    have := (d2 i).2 0
    rw [z, zero_mul] at this
    obtain ⟨a, a0, e⟩ := this (fun _ _ => 1) fun _ => ((exists_valuation_comparison_family D).1 _).algebraic_relation_of_cofinite_specializations 1
    exact a0 (funext (Fin.forall_fin_one.2 (by simpa using e _ ((mem_fixed_locus_iff (x1 _ (v i)).2.1).2 ⟨(x1 _ (v i)).1, (x1 _ (v i)).2.1⟩))))
  have fin : 𝒮.Finite := by_contra fun i => let ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq i (Y ^ (4 * c) + 1)
    (cd T a).not_gt (b ▸ Nat.lt_succ_self _)
  refine coordinate_set_bound_mono (coordinate_bound_finset_union fin.toFinset fun S u => pt _ (x1 S (fin.mem_toFinset.1 u)).1) ?_
    ((Nat.mul_le_mul_right _ (cd _ fin.coe_toFinset.le)).trans_eq (by rw [← hY]; simp only [pow_add]; ac_rfl))
  rintro _ ⟨δ, g, u, x, m, f1, f2, rfl⟩
  have f : ThetaLevelHypotheses δ x := ⟨f1, f2⟩
  have v := (hS _).2 ⟨x, δ, ⟨m, f, g, u⟩, rfl⟩
  obtain ⟨γ, a, y, b, e⟩ := (deformed_anticommutator _ v).le ⟨1, one_mem _, _, (mem_fixed_locus_iff (x1 _ v).2.1).2 ⟨(x1 _ v).1, (x1 _ v).2.1⟩, (analytic_on_complex_ball.P.one_matrix_action _).symm⟩
  have := ((mem_fixed_locus_iff f).1 b).2.exists_alg_equiv_of_fixed_values (exists_factorial_unit_threshold_of_std γ)
  rw [lift_action_eq_arithmetic_action, ← e] at this
  exact ⟨_, fin.mem_toFinset.2 v, _, this, _, (h δ g u).2.2.2 _ ⟨γ, generated_le_of_subset (dvd_mul_right _ _) a, rfl⟩, _,
    (mem_fixed_locus_iff this).2 ⟨lift_action_eq_arithmetic_action γ x ▸ matrix_action_mem_of_maps_le a m, f.exists_alg_equiv_of_fixed_values _⟩, by rw [_root_.mul_inv_rev, rational_action_mul, coordinate_transform_inverse]⟩
end finite_scale_index.finitary_prime_condition.Ab
