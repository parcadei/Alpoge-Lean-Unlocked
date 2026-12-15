import P.MatrixMeasureMulLe_M94434
import P.IsDependentOverSetMono_M79974
import P.PolynomialExpressionBoundMapOfMonomial_M36573
import P.EventuallyAndOfFieldExtensions_M17692

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AbsoluteValueDerivatives
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.IsHypersurfacePresentation Filter
open AnalyticCoordinates (differential_height_antitone compatible_valuation_antitone coordinate_complexity_mono auxiliary_degree_mono exists_bounded_orbit_finset)
open SiegelGeometry (exists_uniform_residue_bound real_matrix_of_int)
open AckermannBounds_1 renaming exists_uniform_valuation_bound_of_is_algebraic → q

section
variable {n x : ℕ} {M N Y : transform_compatible n ℤ} (l : n ≤ x)
include l
theorem det_eq_vandermonde_sum (h : ∀ i j, |M i j| ≤ x) : |M.det| ≤ (q (q x) : ℕ) := by
  refine (det_le (abv := AbsoluteValue.abs) h).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast AckermannBounds_1.mat_101 ((Nat.factorial_le l).trans (AckermannBounds_1.is_unit_factorial_of_le_1 x)) (AckermannBounds_1.pow_le_span_bounded_monomials (by omega) (by omega))
theorem scaled_det_eq_of_mem_span (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |(M * N) i j| ≤ (q (q x) : ℕ) :=
  (AnalyticCoordinates.mat_101 u v i j).trans (Nat.cast_le.2 (AckermannBounds_1.mat_101 (l.trans (AckermannBounds_1.translated_subobject_le x)) (AckermannBounds_1.mat_101 le_rfl le_rfl)))
theorem matrix_reduction_of_auxiliary_bounds : (2 * x + 1) ^ (n * n) ≤ q (q x) := AckermannBounds_1.pow_le_span_bounded_monomials (by nlinarith [AckermannBounds_1.reduced_gram_coordinate_bound x]) ((AckermannBounds_1.mat_101 l l).trans (by omega))
theorem on (i j) : |(1 : transform_compatible n ℤ) i j| ≤ x := by
  have := i.pos
  rw [one_apply]
  split_ifs <;> simp <;> omega
theorem exists_local_modular_solution (e : Y * N = M) (d : N.det ≠ 0) (u : ∀ i j, |M i j| ≤ x) (v : ∀ i j, |N i j| ≤ x) (i j) : |Y i j| ≤ (q^[4] x : ℕ) := by
  have a : ∀ i j, |N.adjugate i j| ≤ (q (q x) : ℕ) := fun i j => by
    rw [adjugate_apply]
    refine det_eq_vandermonde_sum l fun r s => ?_
    rw [updateRow_apply]
    split_ifs
    · simpa only [one_apply, Pi.single_apply] using on l s i
    · exact v r s
  have := scaled_det_eq_of_mem_span (l.trans (AckermannBounds_1.le_iterate_bounded_step 2 x)) (fun i j => (u i j).trans (Nat.cast_le.2 (AckermannBounds_1.le_iterate_bounded_step 2 x))) a i j
  rw [← e, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans this
end

variable {D : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n}
theorem bilinear_operation_bound (γ : matrix_transformation_group D.n) (y) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]
theorem inj (γ : matrix_transformation_group D.n) : Function.Injective (arithmeticAction_1 γ) := Function.LeftInverse.injective (bilinear_operation_bound γ)
theorem small (sg : trace_ratio_polynomial_relation_condition) {R : ℕ} {P y} (b : ContainsSpecialLinear_1 R) (n : D.n ≤ R) (p : Adj_101 R P) (a : real_matrix_condition D.L D.y₀ γ) (h : D.CompatibleValuationFamily P (1 / R) y)
    (k : derivation_order_submodule R (arithmeticAction_1 γ y)) : Adj_101 (q^[10] (A 2 R)) γ := by
  obtain ⟨-, P₀, d, s, χ', w'⟩ := k
  obtain ⟨-, χ, w⟩ := PolynomialMethods.F.PolynomialDifferentiation_1.compatible_valuation_smul a h
  have un : ∀ g : matrix_transformation_group D.n, |g.1.det| = 1 := fun g => Int.isUnit_iff_abs_eq.1 (isUnits_det_units g)
  obtain ⟨U, hU⟩ : ∃ U, U = (γ * P)⁻¹.1 * P₀ := ⟨_, rfl⟩
  have e : (γ * P).1 * U = P₀ := by rw [hU, ← mul_assoc, Units.mul_inv, one_mul]
  have matrix_relation_complexity_bound : |U.det| = |P₀.det| := by rw [hU, det_mul, abs_mul, un, one_mul]
  have r : R ≤ A 1 R := NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl
  have r2 : R ≤ A 2 R := NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl
  have c : 1 / (A 1 R : ℝ) ≤ 1 / R := one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) b)) (Nat.cast_le.2 r)
  have u := sg _ (A 1 R) _ U χ χ' (b.trans r) (n.trans r) (abs_ne_zero.1 (matrix_relation_complexity_bound ▸ abs_ne_zero.2 d))
    (matrix_relation_complexity_bound ▸ (det_eq_vandermonde_sum n s).trans (Nat.cast_le.2 (AckermannBounds_1.special_linear_small_rank (k := 2) b))) (differential_height_antitone w c) (by
      have : real_matrix_of_int P₀ = exists_congruent_lift_of_small_coordinates ℝ (γ * P) * real_matrix_of_int U := e ▸ Matrix.map_mul (f := Int.castRingHom ℝ)
      rw [this, transpose_mul] at w'
      simpa only [mul_assoc] using differential_height_antitone w' c)
  rw [NumberFieldPolynomials_5.iterate_bound_add] at u
  have power_growth_estimate_of_le_pow := n.trans r2
  have i := exists_local_modular_solution (Y := γ⁻¹.1) (power_growth_estimate_of_le_pow.trans (AckermannBounds_1.le_iterate_bounded_step 2 _)) (by rw [← e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]) d
    (scaled_det_eq_of_mem_span power_growth_estimate_of_le_pow (fun i j => (p i j).1.trans (Nat.cast_le.2 r2)) u) fun i j => (s i j).trans (Nat.cast_le.2 (r2.trans (AckermannBounds_1.le_iterate_bounded_step 2 _)))
  have polynomial_bound_by_sixth_power := power_growth_estimate_of_le_pow.trans (AckermannBounds_1.le_iterate_bounded_step 6 _)
  exact fun r s => ⟨exists_local_modular_solution polynomial_bound_by_sixth_power γ.mul_inv (abs_ne_zero.1 (un _ ▸ one_ne_zero)) (on polynomial_bound_by_sixth_power) i r s, (i r s).trans (Nat.cast_le.2 (AckermannBounds_1.le_iterate_bounded_step 4 _))⟩

theorem the_104 (a : real_matrix_condition D.L D.y₀ γ) {v y} (h : D.weighted_witt_matrix_condition v y) : D.weighted_witt_matrix_condition (exists_congruent_lift_of_small_coordinates ℂ γ * v * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹) (arithmeticAction_1 γ y) := by
  have e : D.complex_structure_intertwine (arithmeticAction_1 γ y) = exists_congruent_lift_of_small_coordinates ℂ γ * D.complex_structure_intertwine y * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ :=
    (congrArg (ad D.L ℂ) (funext fun i => by simp [block_mem_lie_algebra_iff, arithmeticAction_1, mulVec, dotProduct])).trans (congruent_lift_transformation a (block_mem_lie_algebra_iff y))
  have m : ∀ x y, exists_congruent_lift_of_small_coordinates ℂ γ * x * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ * (exists_congruent_lift_of_small_coordinates ℂ γ * y * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹) = exists_congruent_lift_of_small_coordinates ℂ γ * (x * y) * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ := fun x y => by
    simp only [mul_assoc]
    rw [← mul_assoc (exists_congruent_lift_of_small_coordinates ℂ γ⁻¹), (lift_mul_inv_and_inv_mul γ).2, one_mul]
  have o : ∀ x, 1 - exists_congruent_lift_of_small_coordinates ℂ γ * x * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ = exists_congruent_lift_of_small_coordinates ℂ γ * (1 - x) * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ := fun x => by rw [mul_sub, sub_mul, mul_one, (lift_mul_inv_and_inv_mul γ).1]
  have p : D.pm (arithmeticAction_1 γ y) = exists_congruent_lift_of_small_coordinates ℂ γ * D.pm y * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ := by
    rw [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.pm, e, sq, sq, m]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  have l : D.exi_101 (arithmeticAction_1 γ y) = exists_congruent_lift_of_small_coordinates ℂ γ * D.exi_101 y * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ := by
    rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.exi_101, e, sq, sq, m]
    simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  exact ⟨by rw [p, o, m, m, h.1, mul_zero, zero_mul], by rw [l, o, m, m, h.2, mul_zero, zero_mul]⟩
theorem analytic_at_orbit_coordinates (ho : RationalBoxApproximation.analytic_differential_condition_7) (a : real_matrix_condition D.L D.y₀ γ) {y} (h : D.PowerSeriesIntegralModel y) : D.PowerSeriesIntegralModel fun t => arithmeticAction_1 γ (y t) := by
  refine ⟨fun i => ?_, fun t m => a.2.le ⟨_, h.2.1 t m, rfl⟩, h.2.2.imp fun t m => ⟨m.1, (inj γ).ne m.2⟩⟩
  obtain ⟨φ, d, e⟩ := ((ho D).2.1 (fun y => D.co D.y₀ y i) ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 γ a
  exact (d.comp (differentiableOn_pi.2 h.1) fun t m => ⟨_, h.2.1 t m, rfl⟩).congr fun t m => e _ (h.2.1 t m)
theorem exi_111 (tb : SiegelGeometry.extension_elimination_condition) {n r : ℕ} (g g' : transform_compatible n ℂ) {w : ℂ → transform_compatible n ℂ} (h : SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w)) (k : SiegelGeometry.complex_family_growth r (exists_uniform_residue_bound w)) :
    SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound fun t => g * w t * g') ∧ SiegelGeometry.complex_family_growth r (exists_uniform_residue_bound fun t => g * w t * g') := by
  have h' : ∀ i j, DifferentiableOn ℂ (fun t => w t i j) (Metric.ball 0 1) := fun i j => h (i, j)
  have e : ∀ t p, exists_uniform_residue_bound (fun t => g * w t * g') t p = ∑ j, (∑ i, g p.1 i * w t i j) * g' j p.2 := fun _ _ => rfl
  have u : SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound fun t => g * w t * g') := fun p => by
    simp only [e]
    exact .fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ => (h' i j).const_mul (g p.1 i)).mul_const (g' j p.2)
  refine ⟨u, (tb _ _ r _ _ h u k).2 fun p => ?_⟩
  obtain ⟨Q, a⟩ : ∃ Q, ∀ t, exists_uniform_residue_bound (fun t => g * w t * g') t p = MvPolynomial.eval (exists_uniform_residue_bound w t) Q :=
    ⟨∑ j, (∑ i, MvPolynomial.C (g p.1 i) * MvPolynomial.X (i, j)) * MvPolynomial.C (g' j p.2), fun t => by
      simp only [e, map_sum, _root_.map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rfl⟩
  exact ⟨Polynomial.X - Polynomial.C Q, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C Q).map _).ne_zero⟩,
    fun t _ => by rw [a]; simp⟩
theorem chain_of_injective_reindexing {N K Z c : ℕ} {T ε : ℝ} (u : N * K ≤ Z) (k : (1 : ℝ) ≤ K) (t : 0 ≤ T) (e : ε ≤ 1) :
    N • (c * (K * T) ^ ε) ≤ (Z * c : ℕ) * T ^ ε := by
  have w := (Real.rpow_le_rpow_of_exponent_le k e).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (zero_le_one.trans k) t, nsmul_eq_mul, Nat.cast_mul, mul_left_comm (c : ℝ), ← mul_assoc, mul_assoc (Z : ℝ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w N.cast_nonneg).trans (by exact_mod_cast u)) (by positivity)

theorem analytic_continuity_of_elimination (lv : finite_scale_index.F.CanonicalHeights_1) (ho : RationalBoxApproximation.analytic_differential_condition_7) (tb : SiegelGeometry.extension_elimination_condition) (sg : trace_ratio_polynomial_relation_condition) : analytic_continuation_hypothesis_3 := by
  intro D M κ _ θ 𝒯 _ _ B R 𝔉 c P b n p h cn δ e W e0 bounded_projection_weight T S v T1 hS hc
  classical
  have weighted_projectors_mul_inverse : ∀ {γ}, γ ∈ D.norm_kronecker_eq_mul M → real_matrix_condition D.L D.y₀ γ := fun m => (((lv D M).1 _).1 m).1
  have coefficient_hom : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ W, arithmeticAction_1 γ y ∈ W := by
    obtain ⟨𝒢, f, rfl⟩ := bounded_projection_weight
    intro γ m y u
    have x : arithmeticAction_1 γ y ∈ D.X := (weighted_projectors_mul_inverse m).2.le ⟨_, u.1, rfl⟩
    obtain ⟨s, -, z⟩ := (B.sep y u.1 _ x).2 ⟨γ, m, rfl⟩
    exact ⟨x, fun Q k => let ⟨⟨_, _, j⟩, _⟩ := f Q k; by rw [z, PolynomialMethods.B.bounded_lattice_pairs_of_mem.eval_eq_sum_of_degree_cover j, u.2 Q k, mul_zero]⟩
  obtain ⟨a, nonarchimedean_sum_le_one_mul, a3, k⟩ : ∃ a, D.n ≤ a ∧ q^[3] a ≤ A 3 R ∧ ∀ y, D.CompatibleValuationFamily P (1 / R) y → ∃ γ ∈ D.norm_kronecker_eq_mul M, 𝔉 (arithmeticAction_1 γ y) ∧ Adj_101 a γ :=
    ⟨_, (NumberFieldPolynomials_5.polynomial_sum_range_bound n).trans (AckermannBounds_1.le_iterate_bounded_step 10 _), (Function.iterate_add_apply q 3 10 _).ge.trans
      ((AckermannBounds_1.special_linear_small_rank (b.trans (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (by decide)).trans_eq NumberFieldPolynomials_5.iterate_bound_add),
      fun y r => (h y r.1).imp fun γ u => ⟨u.1, u.2.1, small sg b n p (weighted_projectors_mul_inverse u.1) r u.2.2⟩⟩
  choose! γ g1 g2 lift_compatibility_of_intertwining using k
  obtain ⟨G, extend_with_witnesses, G2⟩ := exists_bounded_orbit_finset D.n a
  have K1 : (1 : ℝ) ≤ (q (q a) : ℕ) := Nat.one_le_cast.2 (AckermannBounds_1.pow_le_span_bounded_monomials (a := 1) (b := 0) (Nat.le_add_left 1 _) (Nat.zero_le _))
  have adjoint_relation_of_local_coordinates := zero_le_one.trans T1
  obtain ⟨g, scaled_observable_preserves_invariant_tensors, hg⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := G.filter (· ∈ D.norm_kronecker_eq_mul M)) (f := γ)
    (b := c δ e * ((q (q a) : ℕ) * T) ^ (1 / (e : ℝ)))
    (fun p m => Finset.mem_filter.2 ⟨(G2 _).2 (lift_compatibility_of_intertwining p (hS p m).2.1), g1 p (hS p m).2.1⟩) ((chain_of_injective_reindexing ((AckermannBounds_1.mat_101 ((G.card_filter_le _).trans (extend_with_witnesses.trans (matrix_reduction_of_auxiliary_bounds nonarchimedean_sum_le_one_mul))) le_rfl).trans a3) K1 adjoint_relation_of_local_coordinates
      ((div_le_one (Nat.cast_pos.2 e0)).2 (Nat.one_le_cast.2 e0))).trans_lt hc)
  obtain ⟨s, m⟩ := Finset.mem_filter.1 scaled_observable_preserves_invariant_tensors
  rw [G2] at s
  have mp : ∀ u : transform_compatible D.n ℤ, (g.1 * u * g⁻¹.1).map (Int.cast : ℤ → ℂ) = exists_congruent_lift_of_small_coordinates ℂ g * u.map Int.cast * exists_congruent_lift_of_small_coordinates ℂ g⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℂ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℂ)))
  obtain ⟨_, m1, _, dot_product_singleton_words, y, w, ar, hw, frame_residual, wei_121, r1, valuation_specialization_of_integral_generator⟩ := cn δ e W e0 bounded_projection_weight _ ((S.filter (γ · = g)).image (arithmeticAction_1 g))
    (fun z => g.1 * v (arithmeticAction_1 g⁻¹ z) * g⁻¹.1) (one_le_mul_of_one_le_of_one_le K1 T1) (fun z u => by
      obtain ⟨z, u', rfl⟩ := Finset.mem_image.1 u
      obtain ⟨o, o'⟩ := Finset.mem_filter.1 u'
      obtain ⟨h1, h2, h3, h4⟩ := hS z o
      rw [bilinear_operation_bound, mp]
      refine ⟨coefficient_hom _ m z h1, o' ▸ g2 z h2, the_104 (weighted_projectors_mul_inverse m) h3, fun i j => ?_⟩
      have := AnalyticCoordinates.mat_101 (AnalyticCoordinates.mat_101 (fun i j => (s i j).1) (N := v z) (b := ⌊T⌋₊) fun i j => by
        rw [Int.natCast_floor_eq_floor adjoint_relation_of_local_coordinates, Int.le_floor]
        exact_mod_cast h4 i j) (fun i j => (s i j).2) i j
      have x : D.n * (D.n * (a * ⌊T⌋₊) * a) ≤ q (q a) * ⌊T⌋₊ :=
        le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (AckermannBounds_1.mat_101 (AckermannBounds_1.mat_101 nonarchimedean_sum_le_one_mul le_rfl) (AckermannBounds_1.mat_101 nonarchimedean_sum_le_one_mul le_rfl)))
      exact le_trans (by exact_mod_cast this.trans (Nat.cast_le.2 x)) (mul_le_mul_of_nonneg_left (Nat.floor_le adjoint_relation_of_local_coordinates) (Nat.cast_nonneg _)))
    (by rwa [Finset.card_image_of_injective _ (inj g)])
  obtain ⟨z, u, rfl⟩ := Finset.mem_image.1 m1
  obtain ⟨z', u', rfl⟩ := Finset.mem_image.1 dot_product_singleton_words
  have r := exi_111 tb (exists_congruent_lift_of_small_coordinates ℂ g⁻¹) (exists_congruent_lift_of_small_coordinates ℂ g⁻¹⁻¹) hw r1
  refine ⟨z, (Finset.mem_filter.1 u).1, z', (Finset.mem_filter.1 u').1, _, _, analytic_at_orbit_coordinates ho (weighted_projectors_mul_inverse (inv_mem m)) ar, r.1, by rw [frame_residual, bilinear_operation_bound], ?_, r.2,
    fun t o => ⟨coefficient_hom _ (inv_mem m) _ (valuation_specialization_of_integral_generator t o).1, the_104 (weighted_projectors_mul_inverse (inv_mem m)) (valuation_specialization_of_integral_generator t o).2⟩⟩
  rw [wei_121, bilinear_operation_bound, mp, ← mul_assoc, ← mul_assoc, (lift_mul_inv_and_inv_mul g).2, one_mul, mul_assoc, (lift_mul_inv_and_inv_mul g⁻¹).1, mul_one]

theorem analytic_continuation_of_modular_index (lv : finite_scale_index.F.CanonicalHeights_1) (idx : RationalBoxApproximation.paired_indices_of_signed_level_realization) : intermediate_field_matrix_condition_of_bounds := fun sum_vanishes_iff_on_uniqueness_sets li ge a0 re separating_coordinates_smul D C M M0 lie_word_functional_list => by
  obtain ⟨s, ζ, i⟩ := a0 D M _ _ _ M0 lie_word_functional_list (C.base M M0 lie_word_functional_list).1
  obtain ⟨c, PP, c0, r⟩ := PolynomialMethods.F.PolynomialDifferentiation_1.modular_matrix_intermediate_field_condition lv re idx D M M0
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨_, g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨evr_100, -⟩, blm_100, def_100, par_102⟩ := (g.and (i.and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, Adj_101 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le def_100
  choose E e using fun P => separating_coordinates_smul D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (derivation_finset_prod (mem_succ_of_bounded_iteration F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, le_one_sub_inv_mul⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun _ k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (le_one_sub_inv_mul P m) (sq_nonneg _)), k.2⟩,
      coordinate_complexity_mono (sum_vanishes_iff_on_uniqueness_sets D M _ _ _ M0 lie_word_functional_list (C.base M M0 lie_word_functional_list).1 s ζ F b f evr_100 blm_100 P (par_102 P m)) (auxiliary_degree_mono a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, compatible_valuation_antitone w ((one_div_le p c0).2 def_100)⟩

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AbsoluteValueDerivatives
