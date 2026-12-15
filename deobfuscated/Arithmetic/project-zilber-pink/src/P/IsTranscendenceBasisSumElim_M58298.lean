import P.TrdegOfIndependentCoordinatePolynomial_M11720
import P.ContDiffAtSmulFderivApply_M33808
import P.MatrixActionComp_M70550
import P.Count_M00233

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G.I
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U Filter Topology
open W (BoundedCentralizerWitness isi_100 valuative_differential_condition)
open NormedSpace (exp)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift)
open scoped N.monodromy_comparison_condition
open H (common_zero_iff_of_span_eq inner_product_bound_pos_2 admissible_of_mem_level)
open P (valuation_subring_coordinate_criterion matrix_action_mem_of_maps_le exists_bounded_polynomial_coefficients)
open polynomial_differential_condition_15.K (tripotent_decomposition_mul orthogonal_decomposition_pow tripotent_decomposition_const_mul_1 tripotent_decomposition_sum orthogonal_decomposition_mul orthogonal_decomposition_of_dvd)
variable {D : IsHypersurfacePresentation} {M k : ℕ}
theorem is_transcendence_basis_sum_elim (bounded_aeval_int : absolute_value_hypothesis) (ir : D.root_algebra_compatibility D.X) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (k : ℕ) : ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ),
    LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.OrthogonalTripotentDecomposition M k) z := by
  obtain ⟨μ, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun (f : {f // D.OrthogonalTripotentDecomposition M k f}) (y : D.X) => f.1 y
  obtain ⟨r, θ, _, B⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨_ | j, eventually_eq_of_equal_invariants, hj⟩ := B.full
  · cases eventually_eq_of_equal_invariants
  have : Finite μ := (isEmpty_or_nonempty μ).elim (fun _ => inferInstance) fun ⟨i₀⟩ => by
    choose Q has_maximal_galois_displacement weighted_value_condition using fun i => (hj k _).1 (add_one_mul j k ▸ tripotent_decomposition_mul (orthogonal_decomposition_pow (a i₀).2 j) (a i).2)
    refine LinearIndependent.finite (R := ℂ) (f := fun i => (⟨Q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (has_maximal_galois_displacement i).totalDegree_le⟩ :
      MvPolynomial.restrictTotalDegree (Fin r) ℂ k)) (linearIndependent_iff'.2 fun s g e => linearIndependent_iff'.1 hi s g ?_)
    refine (ir _ _ (a i₀).2.1.1 (tripotent_decomposition_sum s fun i _ => tripotent_decomposition_const_mul_1 (g i) (a i).2).1.1 fun y m => ?_).elim (fun z => absurd
      (funext fun y : D.X => z y.1 y.2) (hi.ne_zero i₀)) fun z => funext fun y => (Finset.sum_apply _ _ _).trans (z y.1 y.2)
    have := congrArg (fun P => MvPolynomial.eval (θ y) P.1) e
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eval, ← weighted_value_condition _ y m, mul_left_comm (g _),
      ← Finset.mul_sum, ZeroMemClass.coe_zero, map_zero] at this
    exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left eq_zero_of_pow_eq_zero)
  let e := (Finite.equivFin μ).symm
  refine ⟨_, fun y i => (a (e i)).1 y, hi.comp e e.injective, fun i => (a _).2, fun f m => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.surjective.range_comp _ ▸ hs.ge (Submodule.subset_span ⟨⟨f, m⟩, rfl⟩))
  exact ⟨b, fun y q => (congrFun hb ⟨y, q⟩).symm.trans (Finset.sum_apply _ _ _)⟩

theorem polynomial_differentiation_bound (bounded_aeval_int : absolute_value_hypothesis) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) (nu : finite_fiber_closure) (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (valuation_ideal_data_of_condition : analytic_derivative_condition_22) (prime_condition_of_exponent_one : analytic_differential_hypothesis_5) (up : graded_vanishing_filtration_bound_2) (polynomial_family_relation_of_det_bound : norm_power_le_sum_of_linear_products) :
    polynomial_differentiation_condition_1.linear_relations_analytic_matrix_condition := fun n => by
  obtain ⟨c₂, k, com_109, embed_doubled_index⟩ := exists_adjoint_orbit_approximation_1 split_frame_polynomial_bound nu mem_span_bounded_kernel_vectors prime_condition_of_exponent_one (P.analytic_matrix_of_continuity common_zero_iff_of_span_eq matrix_reduction_of_auxiliary_bounds) n
  obtain ⟨c₁, valuation_ideal_data_of_condition⟩ := (valuation_ideal_data_of_condition n).choose_spec 1 n
  refine ⟨(1 + c₁ * c₂) * n ^ 2 + k, fun D X l sp dX M M0 lie_word_functional_list => ?_⟩
  obtain ⟨𝒯, -, valuation_ideal_data_of_condition⟩ := valuation_ideal_data_of_condition D X l sp dX l
  obtain ⟨Φ, embed_doubled_index⟩ := embed_doubled_index D l sp
  obtain ⟨M', hM⟩ : ∃ M', M' = M * ((X + 2) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have FreeGradedGenerators : 0 < M' := hM ▸ by positivity
  have M2 : M ∣ M' := ⟨_, hM⟩
  obtain ⟨r, z, sum_imaginary_smul_eq, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := is_transcendence_basis_sum_elim (D := D) bounded_aeval_int ((Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_derivation_residue_set_top : D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X) ▸
    (count_le_succ_height_mul_pi D ⊤ _ ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩).2.2.2.2.2.2.2.1) FreeGradedGenerators (lie_word_functional_list.trans M2) k
  choose A hA using fun (γ : D.norm_kronecker_eq_mul 3) i => determinant_product_equations_of_fintype _ (((P.analytic_matrix_of_canonical_heights common_zero_iff_of_span_eq matrix_reduction_of_auxiliary_bounds canonical_heights D).2.2 γ k _ (admissible_of_mem_level γ.2)).2.1 _ (map_zeta_ratio_inv_action i))
  have eventually_eq_of_equal_invariants := fun (γ : D.norm_kronecker_eq_mul 3) y (m : y ∈ D.X) => pow_ne_zero k (valuation_subring_coordinate_criterion common_zero_iff_of_span_eq (admissible_of_mem_level γ.2) m).1
  replace hA : ∀ γ : D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, z (arithmeticAction_1 γ.1 y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k • of (A γ) *ᵥ z y := fun γ y m => funext fun i =>
    ((div_eq_iff (eventually_eq_of_equal_invariants γ y m)).1 (hA γ i y m)).trans (mul_comm _ _)
  have un : ∀ (γ : D.norm_kronecker_eq_mul 3) (B : transform_compatible r ℂ), (∀ y ∈ D.X, z (arithmeticAction_1 γ.1 y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k • B *ᵥ z y) → of (A γ) = B :=
    fun γ B h => Matrix.ext fun i => Fintype.linearIndependent_iffₛ.1 sum_imaginary_smul_eq _ _ (funext fun y => by
      rw [Finset.sum_apply, Finset.sum_apply]
      exact congrFun (smul_right_injective _ (eventually_eq_of_equal_invariants γ y.1 y.2) ((hA γ y.1 y.2).symm.trans (h y.1 y.2))) i)
  have u1 : ∀ γ : D.norm_kronecker_eq_mul 3, γ.1 ∈ D.norm_kronecker_eq_mul M' → of (A γ) = 1 := fun γ a => un γ 1 fun y m => by
    rw [one_mulVec]
    exact funext fun i => (map_zeta_ratio_inv_action i).2 γ a y m
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.norm_kronecker_eq_mul 3 →* (transform_compatible r ℂ)ˣ, ∀ γ, (ψ γ).1 = of (A γ) := ⟨MonoidHom.toHomUnits ⟨⟨fun γ => of (A γ), u1 1 (one_mem _)⟩,
    fun γ δ => un _ _ fun y m => by
      rw [Subgroup.coe_mul, ← Y.matrix_action_comp_1, hA γ _ (matrix_action_mem_of_maps_le (admissible_of_mem_level δ.2) m), hA δ y m, B.int_cast_matrix_mul, (valuation_subring_coordinate_criterion common_zero_iff_of_span_eq (admissible_of_mem_level δ.2) m).2.1, mul_pow,
        mulVec_smul, smul_smul, mulVec_mulVec]⟩, fun _ => rfl⟩
  have : NeZero M' := ⟨FreeGradedGenerators.ne'⟩
  have v2 := Subgroup.index_dvd_of_le (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M'))).comp (D.norm_kronecker_eq_mul 3).subtype).ker)
    (K := ψ.ker) fun γ a => Units.ext ((hψ γ).trans (u1 γ (Subgroup.subset_closure ⟨admissible_of_mem_level γ.2, fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((Matrix.map_one _ Int.cast_zero Int.cast_one).trans
        (congrArg Units.val a).symm) i) j)⟩)))
  rw [Subgroup.index_ker, Subgroup.index_ker] at v2
  have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' v2)
  have := Fintype.ofFinite ψ.range
  replace v2 := Nat.card_eq_fintype_card.ge.trans ((Nat.le_of_dvd Nat.card_pos v2).trans ((Nat.card_le_card_of_injective
    (β := Fin D.n → Fin D.n → ZMod M') (fun g => g.1.1) fun _ _ h => Subtype.ext (Units.ext h)).trans_eq
      (show _ = M' ^ D.n ^ 2 by simp [← pow_mul, sq])))
  obtain ⟨s, C₃, polynomial_family_relation_of_det_bound⟩ := polynomial_family_relation_of_det_bound r ψ.range (fun g => g.1.1) fun g => ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero
  refine ⟨Fintype.card ψ.range * k, _, by positivity, ?_, fun y i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y,
    fun i => orthogonal_decomposition_of_dvd ⟨?_, fun δ a y m => ?_⟩ lie_word_functional_list, fun j f hf => ?_⟩
  · rw [pow_add, pow_mul, pow_add, pow_one, pow_mul]
    refine Nat.mul_le_mul (v2.trans ((Nat.pow_le_pow_right FreeGradedGenerators (Nat.pow_le_pow_left l 2)).trans (Nat.pow_le_pow_left ?_ _)))
      (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))
    rw [hM]
    gcongr <;> omega
  · simp only [dotProduct_mulVec]
    exact (orthogonal_decomposition_mul _ fun g _ => tripotent_decomposition_sum _ fun i _ => tripotent_decomposition_const_mul_1 _ (map_zeta_ratio_inv_action i)).1
  · simp only [hA ⟨δ, a⟩ y m, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, mulVec_mulVec, ← hψ]
    rw [← pow_mul, mul_comm k]
    exact congrArg _ (Equiv.prod_comp (.mulRight ⟨_, ⟨δ, a⟩, rfl⟩) fun g : ψ.range => (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y)
  have valuation_det_le_of_span : ∀ v : complex_coordinate_condition r ℂ, ∃ C : ℝ, ∀ b : complex_coordinate_condition r ℂ, (∀ u ∈ D.X, ‖b ⬝ᵥ z u‖ ≤ ∑ T ∈ 𝒯, |Φ T u|) → ‖b ⬝ᵥ v‖ ≤ C := fun v => by
    induction (span_flip_eq_top_iff_linearIndependent.2 sum_imaginary_smul_eq).ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem _ a => exact a.elim fun u e => e ▸ ⟨_, fun b h => h u.1 u.2⟩
    | zero => exact ⟨0, fun b _ => by simp⟩
    | add _ _ _ _ a a' => exact a.elim fun _ a => a'.elim fun _ a' => ⟨_, fun b h =>
        dotProduct_add b _ _ ▸ norm_add_le_of_le (a b h) (a' b h)⟩
    | smul c _ _ a => exact a.elim fun C a => ⟨‖c‖ * C, fun b h => by
        rw [dotProduct_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (a b h) (norm_nonneg _)⟩
  choose C₁ valuation_det_le_of_span using valuation_det_le_of_span
  choose C₂ up using fun T => up D T M _ f M0 hf
  refine ⟨(∑ T ∈ 𝒯, |C₂ T|) * ((2 * ∑ i, |C₁ (Pi.single i 1)|) ^ Fintype.card ψ.range * (|C₃| * s.card)) ^ j, fun y m => ?_⟩
  obtain ⟨T, tm, -, t1, x, h, S⟩ := valuation_ideal_data_of_condition y m
  obtain ⟨E, decode_assignment, E2, indexed_polynomial_row⟩ := embed_doubled_index T M' y x h S (lie_word_functional_list.trans M2) (hM ▸ (Nat.pow_le_pow_left t1 _).trans (Nat.le_mul_of_pos_left _ M0))
  obtain ⟨b, hb⟩ := determinant_product_equations_of_fintype E decode_assignment
  have tendsto_inv_pow_at_top_zero : 0 ≤ polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D y x := div_nonneg (mul_pos (inner_product_bound_pos_2 m) (inner_product_bound_pos_2 S.pt.2.1.1)).le (sq_nonneg _)
  have galois_valuation_estimate : ∀ k f, isi_100 D k f y * √(polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D y x ^ k) = ‖f y‖ * √(sum_100 D y * polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D y x) ^ k := fun k f => by
    have := (inner_product_bound_pos_2 m).le
    rw [isi_100, mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
  have shifted_commutator_sandwich_eq_zero := (up T y x h S).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun T => |C₂ T|) (fun _ _ => abs_nonneg _) tm))
  have mul_106 : ‖E y‖ ≤ (∑ i, |C₁ (Pi.single i 1)|) * ‖z y‖ := by
    rw [hb y m, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_trans ?_ (le_abs_self _)) (norm_le_pi_norm _ i)
    exact dotProduct_single_one b i ▸ valuation_det_le_of_span _ b fun u a => hb u a ▸ (indexed_polynomial_row u a).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun T => |Φ T u|) (fun _ _ => abs_nonneg _) tm))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (polynomial_family_relation_of_det_bound (z y)).trans (mul_le_mul (le_abs_self _) (s.sum_le_card_nsmul _
    ‖fun i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y‖ fun b a => (norm_le_pi_norm _ (s.equivFin ⟨b, a⟩)).trans_eq' (by
      simp only [Equiv.symm_apply_apply])) (by positivity) (abs_nonneg _))
  rw [galois_valuation_estimate] at shifted_commutator_sandwich_eq_zero E2
  replace E2 := one_le_pow₀ (n := Fintype.card ψ.range * j) (E2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right mul_106 (by positivity)) zero_le_two))
  rw [mul_assoc, ← mul_pow, mul_assoc, mul_assoc, ← nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul shifted_commutator_sandwich_eq_zero (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by positivity)) j) (by positivity)
    (by positivity))
  exact (le_mul_of_one_le_right (norm_nonneg _) E2).trans_eq (by ring)

end finite_scale_index.analytic_on_complex_ball.G.I
