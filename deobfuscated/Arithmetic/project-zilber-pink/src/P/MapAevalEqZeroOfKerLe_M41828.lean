import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ComplexFamilyCondition_M01950
import P.TendstoOfFlatValuationTransfer_M60517

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition PadicComplexValuation admissible_real_coordinates ScaledLaurentMonomialData)
variable {Fs : ℕ → ℕ} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance} {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {j l : ℕ} {f f' : T.R}

section
open MvPolynomial (aeval monomial)
def FiniteEvaluationScheme (m : T.PadicComplexRealization) (j : ℕ) (f : T.R) : Prop := ∃ μ : m.κ →₀ ℕ, (μ.sum fun _ e => e) ≤ j ∧ f = aeval m.z (monomial μ (1 : Alg_100))
theorem coordinate_evaluation_degree_one (i : m.κ) : FiniteEvaluationScheme m 1 (m.z i) := ⟨.single i 1, by simp, (MvPolynomial.aeval_X _ _).symm⟩
theorem eval_single_add_sum_single : FiniteEvaluationScheme m 0 1 := ⟨0, by simp, by simp⟩
theorem FiniteEvaluationScheme.mul : FiniteEvaluationScheme m j f → FiniteEvaluationScheme m l f' → FiniteEvaluationScheme m (j + l) (f * f') := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ =>
  ⟨μ + ν, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).trans_le (add_le_add a c), by
    rw [b, d, ← map_mul, MvPolynomial.monomial_mul, one_mul]⟩
theorem FiniteEvaluationScheme.pow (h : FiniteEvaluationScheme m j f) (n : ℕ) : FiniteEvaluationScheme m (j * n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact eval_single_add_sum_single
  | succ n i => rw [pow_succ]; exact i.mul h
theorem finite_evaluation_conjugate {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r)) (A : Finset (Fin r)) (i : Fin r) : FiniteEvaluationScheme m r (exists_bounded_conjugate_cocharacter e A i) := by
  have : FiniteEvaluationScheme m A.card (∏ l ∈ A, m.z (tendsto_of_flat_valuation_transfer e l i)) := by
    induction A using Finset.cons_induction with
    | empty => exact eval_single_add_sum_single
    | cons a A h u => rw [Finset.prod_cons, Finset.card_cons, mul_comm]; exact u.mul (coordinate_evaluation_degree_one _)
  have := this.mul ((coordinate_evaluation_degree_one (tendsto_of_flat_valuation_transfer e i i)).pow (r - A.card))
  rwa [one_mul, Nat.add_sub_cancel' ((Finset.card_le_univ A).trans_eq (Fintype.card_fin r))] at this
theorem zero_free_polydisc_monomial_1 {σ K : Type} [Field K] {R : ℕ} (b : 65536 ≤ R) {c : ℤ} (u : |c| ≤ 1) {μ : σ →₀ ℕ} (l : (μ.sum fun _ e => e) ≤ R) :
    PolynomialMethods.ZeroFreePolydisc R (monomial μ (c : K)) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans l, fun ν => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [PolynomialMethods.M.dependent_of_int_abs_le_one b u, PolynomialMethods.AckermannBounds_1.zero_is_dependent (PolynomialMethods.K.P.exists_rescaled_parameter_bounds b)]
theorem FiniteEvaluationScheme.map_aeval_eq_zero_of_ker_le (h : FiniteEvaluationScheme m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) (c : ℤ) (u : |c| ≤ 1) (e : f' = c * f) : PolynomialMethods.M.GermExpressionBound m R f' := by
  obtain ⟨μ, v, w⟩ := h
  refine ⟨_, zero_free_polydisc_monomial_1 b u (v.trans l), ?_⟩
  rw [e, w, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, map_intCast]
theorem FiniteEvaluationScheme.sf (h : FiniteEvaluationScheme m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) : PolynomialMethods.M.lowering_eq_inv_smul_raising m R f := by
  refine ⟨_, Polynomial.monic_X_sub_C f, (Polynomial.natDegree_X_sub_C_le f).trans (by omega), fun i => ?_, by simp⟩
  rcases i with _ | _ | i
  · exact h.map_aeval_eq_zero_of_ker_le l b (-1) (by simp) (by simp)
  · exact eval_single_add_sum_single.map_aeval_eq_zero_of_ker_le R.zero_le b 1 (by simp) (by simp)
  · exact h.map_aeval_eq_zero_of_ker_le l b 0 (by simp) (by simp [Polynomial.coeff_X])
end

theorem differential_integrality_transfer (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators Fs) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) (exists_integral_commutator_expansion : polynomial_valuation_principle_2) (differential_system_pairing : PolynomialMethods.M.analytic_integrality_condition Fs OrthogonalMatrixSplitting) (dep : PolynomialMethods.multivariate_polynomial_condition_29.polynomial_condition_over_number_field Fs OrthogonalMatrixSplitting) (fin : PolynomialMethods.Z.complex_family_condition Fs)
    (galois_compatibility_of_surjective_hom : PolynomialMethods.M.differential_integrality_condition_3 Fs OrthogonalMatrixSplitting) (eventually_mem_span_over_subring : PolynomialMethods.M.local_coordinate_bound_of_large_subset Fs) (recursive_bound_iff_norm_le : PolynomialMethods.M.theta_stabilizer_action_norm_bound Fs) : PolynomialMethods.M.multivariate_valuation_condition_1 (PolynomialMethods.mem_succ_of_bounded_iteration Fs) OrthogonalMatrixSplitting := by
  intro D C valuation_filtration_piece assemble_modular_levels s0
  have ch := transfer_invariant_valuation_predicate.exi_103 s0.1
  obtain ⟨T, o, m, z⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images assemble_modular_levels s0 PolynomialMethods.M.arithmetic_family_of_base
  have is := z.is
  have m0 := z.lie_comparison_of_root_relations.1
  obtain ⟨evr_100, blm_100, def_100, par_102, -⟩ := exists_integral_commutator_expansion T D D o 1 C m (val_151 D) is
  obtain ⟨a, e, v, -⟩ := is.exists_veronese_factorization
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (field_range_le_of_ratios_generate o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, ql, q0, hd⟩ : PolynomialMethods.multivariate_polynomial_condition_29.valuation_witness_power_comparison valuation_filtration_piece (Fs valuation_filtration_piece) C := by rw [assemble_modular_levels]; exact dep D valuation_filtration_piece _ s0 le_rfl
  obtain ⟨c, c0, hd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D.X, ∃ α, H.BoundedPolynomialData D q α ∧
      c * H.theta_family_height D (C.θ 3) (C.𝒯 3) y ≤ H.theta_family_height D (C.θ 3) (C.𝒯 3) (H.aeval_preserves_congruence D α y) ^ 2 := by
    have p : (0 : ℝ) < Fs valuation_filtration_piece := Nat.cast_pos.2 (by omega)
    exact ⟨_, inv_pos.2 p, fun y h => (hd 2 (by omega) y h).imp fun _ k => ⟨k.1, (inv_mul_le_iff₀ p).2 k.2⟩⟩
  obtain ⟨M, n, 𝒜, padic_value_prime_zpow, -, f1, sq, f2⟩ := fin D (Fs valuation_filtration_piece) _ z.sd le_rfl q ql q0
  choose d hk using fun i => exists_weighted_pullback_of_ordered_iso (f1.2.1.choose_spec.2 i).1.1
  choose g hg using fun i => def_100 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => norm_eval_le_max_coordinate m (ideal_tuple_condition_action (g := g t.1) (m.map_zeta_ratio_inv_action t.2))
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ frame_residual)
  obtain ⟨A₀, a0, -⟩ := B.model.exists_bounded_eliminant_of_invariant_family _ frame_residual
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => exists_uniform_lattice_bound_1 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (exists_bounded_conjugate_cocharacter e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using total_degree_mul_le_of_add_le (cocharacter_ideal_tuple_condition e t.1 t.2) (total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action (tendsto_of_flat_valuation_transfer e t.2 t.2)) (C.r 3)))
    (fun i => total_degree_pow_le_of_mul_le (ideal_tuple_condition_action (cocharacter_ideal_tuple_condition _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (blm_100 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := exists_nonzero_maximal_coordinate nnnormHom (B.model.ne _ (blm_100 x).1)
      obtain ⟨j', n', u'⟩ := exists_nonzero_maximal_coordinate nnnormHom (B.model.ne _ (blm_100 (g i • x)).1)
      obtain ⟨A, k', homogeneous_relation_matrix⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) l / C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [theta_height_of_normalized_coordinates _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (theta_height_of_normalized_coordinates _ ((B.sep _ (blm_100 (g i • x)).1 _ (k.1.2.2.2 _ (blm_100 x).1)).2
        ⟨δ, dl, (action_iff_mul_action _ _ _).trans (by rw [par_102 _ _ x (hg i)]; exact matrix_action_eq_arithmetic_action _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ homogeneous_relation_matrix) 2))
      have exists_square_decomposition_of_quartic := (c2 (i, tendsto_of_flat_valuation_transfer e j j) (g i • x) _ (valuation_bound_of_transcendental_ratio (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have exi_119 : ‖T.ev x (exists_bounded_conjugate_cocharacter e t.1 t.2)‖ ≤ ‖T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (field_range_le_of_ratios_generate o 1 x) k / C.θ 3 (field_range_le_of_ratios_generate o 1 x) j‖ := by
        exact_mod_cast (valuation_bound_of_transcendental_ratio (v x) n nnnormHom u).2 t.1 t.2
      have exists_affine_fourth_power_repr : ‖_‖ ≤ ‖T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j))‖ := (valuation_bound_of_transcendental_ratio (v x) n nnnormHom u).1 (tendsto_of_flat_valuation_transfer e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.eval_smul_transform] at exists_square_decomposition_of_quartic
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, eval_action, inv_inv, theta_ratio_product_eq (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (exi_119.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) exists_square_decomposition_of_quartic _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (exists_affine_fourth_power_repr.trans exists_square_decomposition_of_quartic) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have integral_and_residue_independent := fun i => (eventually_mem_span_over_subring T m (Fs (Fs (Fs valuation_filtration_piece))) m0.up).1 m (g i) m0.up
    ((galois_compatibility_of_surjective_hom (Fs (Fs valuation_filtration_piece)) T D D o 1 3 m z.split_frame_polynomial_bound.up).1 D 1 3 m (g i) _ z.split_frame_polynomial_bound.up (sq i) (hg i).symm)
  have tendsto_inv_pow_at_top_zero := f1.1
  have r1 : C.r 3 ≤ Fs valuation_filtration_piece := le_trans (by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_self_pow a.succ_ne_zero _) m0.2.1
  have r2 := ((Finset.card_le_univ (C.𝒯 3)).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (transfer_invariant_valuation_predicate.pow (Fs valuation_filtration_piece) (a := 2) (c := C.r 3))
  have add_le_mul_add_div := transfer_invariant_valuation_predicate.mul (Fs valuation_filtration_piece) (a := C.r 3) (c := 2)
  have mul_pow_add_sq_le := transfer_invariant_valuation_predicate.mul (Fs (Fs (Fs valuation_filtration_piece))) (a := n + 1) (by omega) (transfer_invariant_valuation_predicate.mul (Fs (Fs valuation_filtration_piece)) r2 (c := C.r 3))
  have polynomial_comparison := transfer_invariant_valuation_predicate.factorial_mem_prime_of_log_norm_bound (Fs (Fs (Fs valuation_filtration_piece))) (a := (Fs (Fs (Fs valuation_filtration_piece))))
  replace key := fun t : C.𝒯 3 × Fin (C.r 3) => recursive_bound_iff_norm_le T m (Fs (Fs (Fs (Fs valuation_filtration_piece)))) m0.up (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _
    (fun i => T.ρ (g i.1)⁻¹ (exists_bounded_conjugate_cocharacter e i.2.1 i.2.2) ^ 2) (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using mul_pow_add_sq_le)
    (((finite_evaluation_conjugate e t.1 t.2).mul ((coordinate_evaluation_degree_one (tendsto_of_flat_valuation_transfer e t.2 t.2)).pow (C.r 3))).sf (by omega) (by omega))
    (fun i => by rw [← map_pow]; exact (integral_and_residue_independent i.1).2.1 _ (((finite_evaluation_conjugate e _ _).pow 2).sf (by omega) (by omega))) _ rfl (key t)
  refine ⟨(Fs (Fs (Fs valuation_filtration_piece))).factorial, by omega, Nat.factorial_pos _, PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (PolynomialMethods.M.eventual_valuation_forall_1 key) (PolynomialMethods.M.eventual_valuation_forall_1 fun i => (integral_and_residue_independent i).2.2.2)) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, map_zeta_ratio_inv_action⟩ : ∃ x, field_range_le_of_ratios_generate o 1 x = y ∧ T.ev x (m.z (tendsto_of_flat_valuation_transfer e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := evr_100 y hy
    exact ⟨(Units.mk0 _ (evaluation_ne_zero (v x) n))⁻¹ • x, exists_smul_projective_repr _ _, by simp [eval_chart_coordinate, evaluation_ne_zero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := exists_nonzero_maximal_coordinate V.valuation.toMonoidWithZeroHom (B.model.ne _ (blm_100 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) l / C.θ 3 (field_range_le_of_ratios_generate o 1 (g i • x)) j', PolynomialMethods.M.entry_bound_and_exists_pullback transfer_invariant_valuation_predicate (PolynomialMethods.M.height_growth_bounds_mono_1 s0) (sq i) (hk i), ?_⟩
  rw [← par_102 _ _ x (hg i), ← (blm_100 _).2.2.2, ← (blm_100 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.adjoint_commutator_estimate _ _ _ ▸ t)⟩⟩
  have mixed_monomial_coordinate := (V.valuation_le_one_iff _).2 (eval_mem_of_generators_mem (fun i => by rw [eval_eq_theta_product_ratio (v x) n, map_zeta_ratio_inv_action, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (tendsto_of_flat_valuation_transfer e j' j')))).1 (by rw [action_inv_apply]; exact m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart V _))))
  rw [eval_action, inv_inv] at mixed_monomial_coordinate
  rw [map_mul, map_pow, theta_ratio_product_eq (v x) n, map_zeta_ratio_inv_action, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, eval_action, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((valuation_bound_of_transcendental_ratio (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' mixed_monomial_coordinate _))) 2)
end finite_scale_index.admissible_weight
