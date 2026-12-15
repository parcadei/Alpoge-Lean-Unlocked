import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.WedgeDerivativePullbackSmul_M58688
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.ExistsGeometricBoundOfGenerators_M57893
import P.ExistsMatrixEntryBoundOfTraceLe_M22545

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixPolynomialMethods
open finite_scale_index finite_scale_index.L finite_scale_index.IsHypersurfacePresentation Matrix Complex Finset
open SiegelGeometry (real_matrix_of_int)

theorem real_bound_of_theta_relations : trace_ratio_polynomial_relation_condition := fun n R Q U χ χ' g l d b w w' i j => by
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) g)
  obtain ⟨C, c, H⟩ := SiegelGeometry.finite_place_chordal_distance_properties.T.exists_matrix_entry_bound_of_trace_le (κ := Fin n) SiegelGeometry.type_a_root_relations_1 (c := 1 / R) (by positivity) (PolynomialMatrix_4.ContainsSpecialLinear_1.E g 1)
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact PolynomialMatrix_4.valuation_comparison_of_relations g ((PolynomialMatrix_4.Le.add (.measure_singleton_eq_zero l) (.measure_singleton_eq_zero l) : PolynomialMatrix_4.Le 1 R _).mono))
    (by rw [one_div, inv_inv]; exact PolynomialMatrix_4.le_iterated_bound 1 le_rfl)
  have m : ∀ A : transform_compatible n ℤ, real_matrix_of_int (U.det • A) = (U.det : ℝ) • real_matrix_of_int A := fun A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have o : real_matrix_of_int (1 : transform_compatible n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have t : ∀ A B : transform_compatible n ℤ, real_matrix_of_int A * real_matrix_of_int B = real_matrix_of_int (A * B) := fun A B => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have b' : |(U.det : ℝ)| ≤ R := by exact_mod_cast b
  have := H _ Q χ' χ (U.det • U) U.adjugate (2 * (R * R * R)) w' w (by positivity)
    (by rw [mul_assoc, t, mul_adjugate, m, m, o, transpose_mul, w.1.eq, transpose_smul, mul_smul_comm, smul_mul_assoc, mul_one]) (by
      rw [m, mul_smul_comm, t, adjugate_mul, m, o, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (n : ℝ), ← abs_mul_abs_self (U.det : ℝ)]
      gcongr) i j
  rw [PolynomialMatrix_4.exp_iterate_add] at c
  have a := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.le_expansion 6 R)
  have y : PolynomialMatrix_4.E 6 R * (2 * (R * R * R)) ≤ A 1 R := (PolynomialMatrix_4.con_101 g ((PolynomialMatrix_4.Le.measure_singleton_eq_zero le_rfl).mul (PolynomialMatrix_4.Le.mul .exists_exponential_counting_parameters
    (((a 0).mul (a _)).mul (a _)))).mono).trans (lie_preservation_equations g (by unfold ContainsSpecialLinear_1 at g; nlinarith))
  have z : |(U.det • U) i j| ≤ (PolynomialMatrix_4.E 6 R * (2 * (R * R * R)) : ℕ) := by
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (z.trans (Int.ofNat_le.2 y))

variable {D : IsHypersurfacePresentation} {x x' y h f : complex_coordinate_condition D.n ℝ}
theorem evaluation_eq_quadratic_form (y w : complex_coordinate_condition D.n ℝ) : exi_107 D y (block_mem_lie_algebra_iff w) = w ⬝ᵥ D.exists_exponential_summability y *ᵥ w := by
  rw [exi_107, ← complexify_mul_vec_1]; simp [block_mem_lie_algebra_iff, dotProduct]
theorem projection_app_unit (x : complex_coordinate_condition D.n ℝ) : ∃ C : ℝ, ∀ v, exi_107 D x v ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖(D.exists_exponential_summability x).map ofReal i j‖, fun v => (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, sq, mul_comm, ← mul_assoc, sum_mul]
  exact mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
theorem exi_114 (m : y ∈ homogeneous_system_of_integral_extension D.L) (u w : complex_coordinate_condition D.n ℝ) : 2 * (w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ u) ≤ u ⬝ᵥ D.exists_exponential_summability y *ᵥ u + w ⬝ᵥ D.exists_exponential_summability y *ᵥ w := by
  have p : 0 ≤ (u + affine_map_intertwines D.L y *ᵥ w) ⬝ᵥ D.exists_exponential_summability y *ᵥ (u + affine_map_intertwines D.L y *ᵥ w) := m.2.posSemidef.dotProduct_mulVec_nonneg _
  have s : ∀ a b, a ⬝ᵥ D.exists_exponential_summability y *ᵥ b = b ⬝ᵥ D.exists_exponential_summability y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.exists_exponential_summability y)ᵀ = D.exists_exponential_summability y from m.2.1, dotProduct_comm]
  have e : ∀ v, D.exists_exponential_summability y *ᵥ v = -(scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L y *ᵥ v) := fun v => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, s (_ *ᵥ w) u, e (_ *ᵥ w), mulVec_mulVec w, intertwiner_mul_self m.1, one_mulVec,
    dotProduct_neg, dotProduct_neg, scaled_pairing_comm u, scaled_pairing_comm (_ *ᵥ w)] at p
  rw [e w, dotProduct_neg]
  linarith
section
variable {ι : Type} {r : ι → complex_coordinate_condition D.n ℝ} {s t u : ι} (e : r u = r s + r t)
  (hr : ∀ s t u, ad D.L ℝ (r s) *ᵥ r t = 0 ∧ ad D.L ℝ (r s) * ad D.L ℝ (r t) * ad D.L ℝ (r u) = 0)
include hr e
theorem period_uniformization_trans {w : ℂ} (hx : x ∈ D.X) (p : D.PeriodUniformization (w • block_mem_lie_algebra_iff (r t)) x x') (q : D.PeriodUniformization (w • block_mem_lie_algebra_iff (r s)) x' y) : D.PeriodUniformization (w • block_mem_lie_algebra_iff (r u)) x y := by
  obtain ⟨A1, -, root_pairing_trichotomy_2⟩ := zilber_pink_height_bound_holds_2 D
  have m : ∀ a, ad D.L ℂ (w • block_mem_lie_algebra_iff a) = w • ofRealHom.mapMatrix (ad D.L ℝ a) := fun a => by rw [ad_smul_of_comm_ring, ad_complexification]; rfl
  have z : ∀ s t u, ad D.L ℂ (w • block_mem_lie_algebra_iff (r s)) * ad D.L ℂ (w • block_mem_lie_algebra_iff (r t)) * ad D.L ℂ (w • block_mem_lie_algebra_iff (r u)) = 0 := fun s t u => by
    simp only [m, smul_mul_assoc, mul_smul_comm, ← map_mul, (hr _ _ _).2, map_zero, smul_zero]
  have k : Commute (ad D.L ℂ (w • block_mem_lie_algebra_iff (r s))) (ad D.L ℂ (w • block_mem_lie_algebra_iff (r t))) := by
    rw [m, m]
    exact ((Commute.map (sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, (hr s t s).1, ad_zero_2])) _).smul_left _).smul_right _
  have := (((root_pairing_trichotomy_2 x hx).2.2.2 _ x' (A1 _ ((pow_three' _).trans (z t t t))) p).2.1 _ y (A1 _ ((pow_three' _).trans (z s s s)))).1 q
  rwa [show D.e2 (w • block_mem_lie_algebra_iff (r s)) * D.e2 (w • block_mem_lie_algebra_iff (r t)) = D.e2 (w • block_mem_lie_algebra_iff (r u)) from (scaled_intertwining_add k (z _ _ _) (z _ _ _)).symm.trans
    (congrArg scaled_matrix_intertwining (by rw [e, m, m, m, ad_add_3, map_add, smul_add]))] at this
theorem zero_free_polydisc_add (p : AlgebraicCoordinateData (r s)) (q : AlgebraicCoordinateData (r t)) : AlgebraicCoordinateData (r u) := fun w a x b =>
  let ⟨_, c⟩ := q w a x b; (p w a _ c.1).imp fun _ => period_uniformization_trans e hr b c
theorem addition_formula_derivatives (symmetric_shear_conjugation : global_valuation_condition_6) (shifted_commutator_sandwich_eq_zero : coordinate_field) (s1 : coordinate_degree_condition) (p : AlgebraicCoordinateData (r s)) (q : AlgebraicCoordinateData (r t)) (T : IndicatorDecomposition (r u) h f) : ad D.L ℝ h *ᵥ r s = (2 : ℝ) • r s := by
  refine differential_height_of_unit_implication T fun l hl w o => ?_
  by_contra z
  obtain ⟨_, G⟩ := symmetric_shear_conjugation D
  obtain ⟨b, G, -⟩ := G.exists
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, c⟩ := projection_app_unit D.y₀
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (b : ℝ) (b * C)) (max ‖r u‖ (max ‖h‖ ‖f‖)))
  simp only [max_le_iff, Nat.cast_le] at hR
  obtain ⟨B, constantZero_1, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ exists_ring_maps_with_nilpotent_images 4 R * ‖w‖ ^ 2 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ r s) = B + 1 := ⟨_, div_mul_cancel₀ _ z⟩
  obtain ⟨τ, h_lt_532, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ μ ^ 2 * A 1 b + B + 1 = τ := ⟨_, by positivity, rfl⟩
  have im : 0 ≤ (I * τ).im := by simpa using h_lt_532.le
  obtain ⟨x', a1⟩ := q _ im _ x0
  obtain ⟨y, a2⟩ := p _ im _ a1.1
  have my := connectedComponentIn_subset _ _ a2.1
  have evr_100 := (shifted_commutator_sandwich_eq_zero D b _ G ((pow_three' _).trans (hr s s s).2) p τ h_lt_532.le _ a1.1 y a2).2
  have blm_100 := s1 D R _ h f y τ (le_trans G.cont_diff_at_smul_fderiv_apply.1 hR.1.1) ⟨G.cont_diff_at_smul_fderiv_apply.2.1.trans hR.1.1, fun i j k => (G.cont_diff_at_smul_fderiv_apply.2.2 i j k).trans (Int.ofNat_le.2 hR.1.1)⟩
    my T hR.2.1 hR.2.2.1 hR.2.2.2 h_lt_532.le (fun v => ((shifted_commutator_sandwich_eq_zero D b _ G T.1 (zero_free_polydisc_add e hr p q) τ h_lt_532.le _ x0 y (period_uniformization_trans e hr x0 a1 a2)).1 v).trans
      ((mul_le_mul_of_nonneg_left (c v) b.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right hR.1.2 (sq_nonneg _))))) l w o
  have def_100 := exi_114 my ((τ * μ) • r s) w
  rw [evaluation_eq_quadratic_form] at evr_100 blm_100
  have par_102 := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (show 1 ≤ 1 + τ by linarith) hl)
    (my.2.posSemidef.dotProduct_mulVec_nonneg w)).trans blm_100
  rw [_root_.zpow_neg_one, mul_inv_le_iff₀ (by positivity), hB] at par_102
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at def_100
  rw [mul_assoc τ, hμ] at def_100
  have auxiliary_height_bound : w ⬝ᵥ D.exists_exponential_summability y *ᵥ w ≤ B * (1 + τ) := par_102
  nlinarith [mul_le_mul_of_nonneg_left evr_100 (sq_nonneg μ), mul_nonneg constantZero_1 h_lt_532.le]
end

theorem max_le_norm_shift_add {h w : complex_coordinate_condition D.n ℚ} {l : ℤ} : analytic_shift_condition (cartier_operator_of_perfect_field h) l (cartier_operator_of_perfect_field w) ↔ ad D.L ℚ h *ᵥ w = (l : ℚ) • w := by
  rw [analytic_shift_condition, real_ad_rat, funext_iff, funext_iff]
  simp only [cartier_operator_of_perfect_field, Pi.smul_apply, smul_eq_mul]
  norm_cast
theorem low_weight_matrix_action (symmetric_shear_conjugation : global_valuation_condition_6) (shifted_commutator_sandwich_eq_zero : coordinate_field) (s1 : coordinate_degree_condition) : joint_eigenvalue_integrality_and_bound := fun D R a N g s padic_value_prime_zpow p => by
  have q0 : exists_positive_trace_ratio (0 : transform_compatible D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have c0 : cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have exists_uniform_fixed_space_bounds : ∀ s t u : Finset (Fin a), ad D.L ℚ (∑ j ∈ s, N j) * ad D.L ℚ (∑ j ∈ t, N j) * ad D.L ℚ (∑ j ∈ u, N j) = 0 :=
    fun s t u => by simp only [ad_sum_1, sum_mul, mul_sum, (padic_value_prime_zpow.2.2 _ _ _).2, sum_const_zero]
  have hr : ∀ s t u : Finset (Fin a), ad D.L ℝ (cartier_operator_of_perfect_field (∑ j ∈ s, N j)) *ᵥ cartier_operator_of_perfect_field (∑ j ∈ t, N j) = 0 ∧
      ad D.L ℝ (cartier_operator_of_perfect_field (∑ j ∈ s, N j)) * ad D.L ℝ (cartier_operator_of_perfect_field (∑ j ∈ t, N j)) * ad D.L ℝ (cartier_operator_of_perfect_field (∑ j ∈ u, N j)) = 0 := fun s t u =>
    ⟨by simp only [real_ad_rat, ad_sum_1, sum_mulVec, mulVec_sum, fun i j => (padic_value_prime_zpow.2.2 i j i).1, sum_const_zero, c0],
      by simp only [ad_rat_cast_2, ← matrix_transform_mul_1, exists_uniform_fixed_space_bounds, q0]⟩
  have zero_free_polydisc_iff_ring_bifiltration : ∀ t : Finset (Fin a), AlgebraicCoordinateData (cartier_operator_of_perfect_field (∑ j ∈ t, N j)) := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      refine fun w _ x m => ⟨x, m, ?_⟩
      rw [sum_empty, c0, show block_mem_lie_algebra_iff (0 : complex_coordinate_condition D.n ℝ) = 0 from rfl, smul_zero, e2, ad_zero_2]
      simp
    | cons k t m ih =>
      have := zero_free_polydisc_add (s := {k}) (t := t) (u := cons k t m) (by rw [sum_cons, sum_singleton, perfect_field_map_add]) hr (by rw [sum_singleton]; exact p k) ih
      exact this
  have eventually_residue_span_bound : ∀ (u : Finset (Fin a)) h f, AdjointGeneratingTriple (∑ j ∈ u, N j) h f → ∀ t ⊆ u, analytic_shift_condition (cartier_operator_of_perfect_field h) 2 (cartier_operator_of_perfect_field (∑ j ∈ t, N j)) := fun u h f T t m => by
    have := addition_formula_derivatives (u := u) (s := t) (t := u \ t) (h := cartier_operator_of_perfect_field h) (f := cartier_operator_of_perfect_field f) (by rw [← perfect_field_map_add, add_comm, sum_sdiff m]) hr symmetric_shear_conjugation shifted_commutator_sandwich_eq_zero s1 (zero_free_polydisc_iff_ring_bifiltration _) (zero_free_polydisc_iff_ring_bifiltration _)
      ⟨(pow_three' _).trans (hr u u u).2, by rw [real_ad_rat, T.2.1], by simpa only [analytic_shift_condition, Int.cast_ofNat] using (max_le_norm_shift_add (l := 2)).2 T.2.2.1,
        by simpa only [analytic_shift_condition, Int.cast_neg, Int.cast_ofNat, neg_smul] using (max_le_norm_shift_add (l := -2)).2 (T.2.2.2.trans (neg_smul _ _).symm)⟩
    simpa only [analytic_shift_condition, Int.cast_ofNat] using this
  obtain ⟨h, f, P, l, h1, h2, h3, h4, H⟩ := hypersurface_bound_of_jacobian g s padic_value_prime_zpow.1 (e := fun k => ∑ j ∈ Iic k, N j) (fun k i => by
    rw [Finset.sum_apply]
    exact B.residue_subgroup.con_101 (k := 0) g ⟨_, B.height_sum_elim _ fun j => height_axioms_of_dependence_1 (padic_value_prime_zpow.2.1 j i), ((PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := 0) le_rfl).add (.measure_singleton_eq_zero le_rfl)).pow
      (.measure_singleton_eq_zero ((card_le_univ _).trans ((Fintype.card_fin a).trans_le padic_value_prime_zpow.1)))⟩) (fun k => (pow_three' _).trans (exists_uniform_fixed_space_bounds _ _ _))
    fun k h f T j m => max_le_norm_shift_add.1 (eventually_residue_span_bound _ h f T _ (Iic_subset_Iic.2 m))
  exact ⟨h, f, P, l, h1, h2, h3, h4, fun k => ⟨(H k).1, fun j m => by
    simpa only [sum_singleton] using eventually_residue_span_bound _ _ _ (H k).1 {j} (by simpa using m),
    fun j => max_le_norm_shift_add.2 (((H k).2.1 j).trans (zero_smul ℚ _).symm), fun i => ⟨max_le_norm_shift_add.2 ((H k).2.2 i).1, ((H k).2.2 i).2⟩⟩⟩

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixPolynomialMethods
