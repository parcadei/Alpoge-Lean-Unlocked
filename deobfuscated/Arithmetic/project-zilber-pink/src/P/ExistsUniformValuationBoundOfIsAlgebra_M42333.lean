import P.ExistsRatioGenerators_M80360
import P.GaloisRigidEquationsOfEmbeddingParamet_M48400
import P.ExistsRightInverseMinorBound_M53158
import P.ExistsAdjoinCoeffsOfValuationCover_M40905
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.LevelEliminationConditions
open MvPolynomial Matrix W W.IntegralPolynomials_2 polynomial_differential_condition_15.A polynomial_differentiation_condition_1.field_predicate
open finite_scale_index.analytic_on_complex_ball.P finite_scale_index.L SiegelGeometry.scalar_extension_condition_1 Filter Topology
open analytic_on_complex_ball (local_parameter sum_100 smooth_continuity_condition_2 height_estimate_of_quartic_duplication analytic_matrix_hypothesis)
variable {D : IsHypersurfacePresentation} {Γ Γ' : Subgroup (matrix_transformation_group D.n)} {γ : matrix_transformation_group D.n} {y : complex_coordinate_condition D.n ℝ} {k p n : ℕ} {f 𝒥 : complex_coordinate_condition D.n ℝ → ℂ} {κ : Type}
  {z : complex_coordinate_condition D.n ℝ → κ → ℂ}
theorem filtered_section_one_iff : FilteredRationalSection D Γ 1 k f ↔ f ∈ D.affine_pullback_mem ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y := by
  exact J.filtered_section_one_iff
theorem algebraic_adjoin_of_dimension_gap (h : γ ∈ D.norm_kronecker_eq_mul 3) : real_matrix_condition D.L D.y₀ γ := by
  exact (((canonical_heights D 3).1 γ).1 h).1
theorem germ_bound_arithmetic_action (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : GermExpressionBound D k y) : GermExpressionBound D k (arithmeticAction_1 γ y) := by
  have e : aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le γ) y = arithmeticAction_1 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have i : pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 := (lift_mul_inv_and_inv_mul γ).1
  simpa only [one_pow, mul_one, e] using is_adjoint_weight_basis.Int_101.germ_expression_bound_transform (α := pairing_condition_of_abs_det_le γ) ((canonical_heights D 3).2 γ (algebraic_adjoin_of_dimension_gap h)) (is_adjoint_weight_basis.Int_101.aeval_mul_pow_mem_int_range _)
    ((congrArg (rational_matrix_bound_2 1) (inv_eq_right_inv i)).mpr (is_adjoint_weight_basis.Int_101.aeval_mul_pow_mem_int_range γ⁻¹.1)) m

theorem valuation_eval_degree_bound {ι : Type} {g h : ι → complex_coordinate_condition D.n ℝ → ℂ} (hg : ∀ j, D.DifferentiablePointGerm (g j)) (hh : ∀ j, D.DifferentiablePointGerm (h j)) (n0 : ∀ y ∈ D.X, ∃ j, g j y ≠ 0)
    (e : ∀ i j, ∀ y ∈ D.X, h i y * g j y = h j y * g i y) : ∃ φ, D.DifferentiablePointGerm φ ∧ ∀ j, ∀ y ∈ D.X, h j y = φ y * g j y := by
  choose G g1 g2 using hg
  choose H h1 h2 using hh
  have : Nonempty ι := (n0 _ exists_bounded_polynomial_coefficients).nonempty
  choose! j hj using show ∀ v ∈ D.co D.y₀ '' D.X, ∃ j, G j v ≠ 0 by
    rintro _ ⟨y, m, rfl⟩
    exact (n0 y m).imp fun j a => g2 j y m ▸ a
  have e2 : ∀ i, ∀ v ∈ D.co D.y₀ '' D.X, H i v = H (j v) v * (G (j v) v)⁻¹ * G i v := by
    rintro i _ ⟨y, m, rfl⟩
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ (hj _ ⟨y, m, rfl⟩), ← g2 _ y m, ← g2 _ y m, ← h2 _ y m, ← h2 _ y m, e _ _ y m]
  refine ⟨_, ⟨fun v => H (j v) v * (G (j v) v)⁻¹, fun v m => ?_, fun _ _ => rfl⟩, fun i y m => by
    rw [h2 i y m, g2 i y m]; exact e2 i _ ⟨y, m, rfl⟩⟩
  refine ((h1 (j v) v m).mul ((g1 (j v) v m).inv (hj v m))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [(g1 (j v) v m).continuousWithinAt.tendsto.eventually_ne (hj v m), self_mem_nhdsWithin] with w a b
  exact (eq_mul_inv_iff_mul_eq₀ a).2 (e2 _ w b).symm

variable (D Γ p n 𝒥 z) in
structure OrthogonalMatrixSplitting : Prop where
  n0 : 0 < n
  eventually_eq_of_equal_invariants : ∀ y ∈ D.X, 𝒥 y ≠ 0
  z0 : ∀ y ∈ D.X, z y ≠ 0
  ir : D.root_algebra_compatibility D.X
  dyadic_quadratic_valuation_bound : ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous n → (fun y => 𝒥 y * eval (z y) P) ∈ D.affine_pullback_mem
  law : ∀ γ ∈ Γ, ∀ y ∈ D.X, ∃ σ : ℂ, z (arithmeticAction_1 γ y) = σ • z y ∧ 𝒥 (arithmeticAction_1 γ y) * σ ^ n = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p * 𝒥 y
section
variable (h : OrthogonalMatrixSplitting D Γ p n 𝒥 z) {j : ℕ} {P : MvPolynomial κ ℂ}
include h
theorem OrthogonalMatrixSplitting.valuation_bound_of_derivation_stability (hP : P.IsHomogeneous (n * j)) : FilteredRationalSection D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P := by
  refine filtered_section_one_iff.2 ⟨?_, fun γ a y m => ?_⟩
  · replace hP : P ∈ homogeneousSubmodule κ ℂ n ^ j := by
      rwa [← homogeneousSubmodule_one_pow, ← pow_mul, homogeneousSubmodule_one_pow]
    induction j generalizing P with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (pow_zero (homogeneousSubmodule κ ℂ n) ▸ hP)
      exact mem_of_eq_on_domain ((intertwining_condition D).algebraMap_mem c) fun y _ => by simp
    | succ j ih =>
      refine Submodule.mul_induction_on (C := fun P => (fun y => 𝒥 y ^ (j + 1) * eval (z y) P) ∈ D.affine_pullback_mem)
        (pow_succ (homogeneousSubmodule κ ℂ n) j ▸ hP) (fun a ha b hb => ?_) fun a b ha hb => ?_
      · exact mem_of_eq_on_domain ((intertwining_condition D).mul_mem (ih ha) (h.dyadic_quadratic_valuation_bound b hb)) fun y _ => by simp only [map_mul, Pi.mul_apply]; ring
      · exact mem_of_eq_on_domain ((intertwining_condition D).add_mem ha hb) fun y _ => by simp only [map_add, Pi.add_apply]; ring
  · obtain ⟨σ, e1, e2⟩ := h.law γ a y m
    rw [e1, ev_algebra_map_mul hP, pow_mul, pow_mul, ← mul_assoc, ← mul_pow, e2, mul_pow, mul_assoc]
theorem OrthogonalMatrixSplitting.exists_uniform_valuation_bound_of_is_algebraic (hP : P.IsHomogeneous j) : FilteredRationalSection D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P ^ n := by
  have := h.valuation_bound_of_derivation_stability (P := P ^ n) (mul_comm j n ▸ hP.pow n)
  simpa only [_root_.map_pow] using this
theorem OrthogonalMatrixSplitting.nz (m : y ∈ D.X) {c : ℂ} (e : 𝒥 y ^ j * c ^ n = 0) : c = 0 := by
  exact pow_eq_zero_iff h.n0.ne' |>.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (h.eventually_eq_of_equal_invariants y m)))
theorem OrthogonalMatrixSplitting.presentation_support_restriction (hf : D.DifferentiablePointGerm f) (hP : P.IsHomogeneous j) (e : ∀ y ∈ D.X, eval (z y) P ≠ 0 → f y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, eval (z y) P = 0 := by
  refine (h.ir _ _ hf (filtered_section_one_iff.1 (h.exists_uniform_valuation_bound_of_is_algebraic hP)).1.1 fun y m => ?_).imp_right fun a y m => h.nz m (a y m)
  by_cases c : eval (z y) P = 0
  · rw [c, zero_pow h.n0.ne', mul_zero, mul_zero]
  · rw [e y m c, zero_mul]
theorem OrthogonalMatrixSplitting.minimal_relation_of_independent_eval : root_algebra_compatibility D.X 1 z := by
  intro j j' P P' a b e
  refine (h.presentation_support_restriction (filtered_section_one_iff.1 (h.exists_uniform_valuation_bound_of_is_algebraic a)).1.1 b fun y m c => ?_).imp_left fun a y m => h.nz m (a y m)
  rw [(mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e y m))).resolve_right c, zero_pow h.n0.ne', mul_zero]
theorem OrthogonalMatrixSplitting.cont_diff_at_smul_fderiv_apply {e Δ Q : ℕ} {B : ℝ} (differential_system_pairing : ∀ j N (f : Fin N → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, FilteredRationalSection D Γ 1 (p * j) (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → N ≤ Δ * (j + 1) ^ e) {S : Set _} (s1 : ∀ y ∈ S, y ∈ D.X ∧ bounded_complex_family B (z y))
    (s2 : ∀ j ≤ Q, ∀ f, FilteredRationalSection D Γ 1 (p * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) : WeightedIrreducibilityBounds D.X 1 z e Δ Q B := by
  refine ⟨h.minimal_relation_of_independent_eval, fun j N P a b => ?_, S, fun y m => (s1 y m).1, fun y m => by simpa using (s1 y m).2.2, fun j l P a b y m =>
    h.nz m (s2 j l _ (h.exists_uniform_valuation_bound_of_is_algebraic a) (fun y m => by rw [b y m, zero_pow h.n0.ne', mul_zero]) y m)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.z0 _ exists_bounded_polynomial_coefficients)
  have x := isHomogeneous_X_pow (R := ℂ) i (n * j - j)
  refine differential_system_pairing j N _ (fun t => h.valuation_bound_of_derivation_stability (P := P t * X i ^ (n * j - j)) ?_) (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa only [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j h.n0)] using IsHomogeneous.mul (a t) x
  refine Fintype.linearIndependent_iff.1 b c (funext fun y => ?_)
  rcases h.minimal_relation_of_independent_eval _ _ (∑ t, c t • P t) _ ((homogeneousSubmodule κ ℂ j).sum_mem fun t _ => Submodule.smul_mem _ _ (a t)) x
    fun y m => mul_left_cancel₀ (pow_ne_zero j (h.eventually_eq_of_equal_invariants y m)) (by
      simpa [Finset.sum_mul, Finset.mul_sum, smul_eval, mul_assoc, mul_left_comm] using congrFun hc ⟨y, m⟩) with q | q
  · simpa [smul_eval] using q y y.2
  · exact absurd (by simpa using q _ exists_bounded_polynomial_coefficients) (not_and_of_not_left _ hi)

theorem OrthogonalMatrixSplitting.gen [Fintype κ] {e Δ Q m ρ δ : ℕ} {B β β' : ℝ} (cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds D.X 1 z e Δ Q B) (constantZero_1 : 0 ≤ B) (exi_122 : 0 ≤ β)
    (hQ : n * (k + δ) + n * δ ≤ Q) {𝒟 : Fin m → MvPolynomial κ ℂ} (d1 : ∀ j, valuation_tuple_equivalent β δ (𝒟 j)) (d0 : ∀ y ∈ D.X, ∃ j, eval (z y) (𝒟 j) ≠ 0)
    (hρ : (m + 1) * (Δ * (n * (k + δ) + 1) ^ e) ≤ ρ) (evr_100 : n * β ≤ β') (blm_100 : ρ + ρ * (2 + (n * β + Q * B) + ρ) ≤ β')
    (pairing_eq_zero_of_weight_sum_ne_zero_1 : ∀ f g φ, FilteredRationalSection D Γ 1 (p * k + p * δ) f → FilteredRationalSection D Γ 1 (p * δ) g → (∃ y ∈ D.X, g y ≠ 0) → D.DifferentiablePointGerm φ →
      (∀ y ∈ D.X, f y = φ y * g y) → FilteredRationalSection D Γ 1 (p * k) φ) :
    ∃ N ≤ ρ, ∃ ψ : complex_coordinate_condition D.n ℝ → Fin N → ℂ, (∀ t, FilteredRationalSection D Γ 1 (p * k) (ψ · t)) ∧ (∀ f ∈ D.affine_pullback_mem, ∀ i (Q : MvPolynomial κ ℂ),
      Q.IsHomogeneous i → (∃ y ∈ D.X, eval (z y) Q ≠ 0) → (∀ j, ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + n * k) ∧ ∀ y ∈ D.X,
        eval (z y) Q ≠ 0 → f y / 𝒥 y ^ k * eval (z y) (𝒟 j) = eval (z y) R) → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) ∧
      ∀ y ∈ D.X, ∀ b, bounded_complex_family b (z y) → bounded_complex_family (β' + n * (k + δ) * b) (Sum.elim (fun i => (𝒥 y * z y i ^ n) ^ k) (ψ y)) := by
  have e1 := fun j => (d1 j).pow n
  obtain ⟨N, n1, R, r1, r2, add_le_mul_add_div⟩ := exists_ratio_generators cont_diff_at_smul_fderiv_apply constantZero_1 (by positivity) hQ e1 hρ
  have symmetric_shear_conjugation : ∀ y ∈ D.X, ∃ j, 𝒥 y ^ δ * eval (z y) (𝒟 j ^ n) ≠ 0 := fun y m => (d0 y m).imp fun j a c =>
    a (h.nz m (by rwa [_root_.map_pow] at c))
  choose ψ p1 p2 using fun t => valuation_eval_degree_bound (fun j => (filtered_section_one_iff.1 (h.valuation_bound_of_derivation_stability (e1 j).1)).1.1) (fun j => (filtered_section_one_iff.1 (h.valuation_bound_of_derivation_stability (r1 t j).1)).1.1) symmetric_shear_conjugation
    fun i j y m => by
      have := r2 t i j y m
      rw [map_sub, map_mul, map_mul] at this
      linear_combination 𝒥 y ^ (k + δ) * 𝒥 y ^ δ * this
  refine ⟨N, n1, fun y t => ψ t y, fun t => (symmetric_shear_conjugation _ exists_bounded_polynomial_coefficients).elim fun j a => pairing_eq_zero_of_weight_sum_ne_zero_1 _ _ _ (mul_add p k δ ▸ h.valuation_bound_of_derivation_stability (r1 t j).1) (h.valuation_bound_of_derivation_stability (e1 j).1)
    ⟨_, exists_bounded_polynomial_coefficients, a⟩ (p1 t) (p2 t j), fun f exists_valuation_comparison_family i Q bracket_quadratic_form_le ⟨y₀, definable_formula_exists_arrays, eva_104⟩ definable_exists_finite_coefficient_data => ?_, fun y m b ⟨z0, l, analytic_at_of_local_condition, l1⟩ => ?_⟩
  · choose R' t1 t2 using definable_exists_finite_coefficient_data
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.n0.ne'
    have matrix_submodule_bound_combined : ∀ j, (R' j * 𝒟 j ^ n).IsHomogeneous ((n + 1) * (k + δ)) := fun j => by
      convert (t1 j).mul ((d1 j).1.pow n) using 1
      rw [Nat.succ_eq_add_one]; ring
    have integral_base_of_positive_level : ∀ j, ∀ y ∈ D.X, f y * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ (n + 1))) - 𝒥 y ^ (k + δ) * eval (z y) (R' j * 𝒟 j ^ n) = 0 := fun j =>
      (h.presentation_support_restriction ((intertwining_condition D).sub_mem ((intertwining_condition D).mul_mem exists_valuation_comparison_family (filtered_section_one_iff.1 (h.valuation_bound_of_derivation_stability (e1 j).1)).1) (filtered_section_one_iff.1 (h.valuation_bound_of_derivation_stability (matrix_submodule_bound_combined j))).1).1 bracket_quadratic_form_le fun y m c => by
        have := pow_ne_zero k (h.eventually_eq_of_equal_invariants y m)
        simp only [Pi.sub_apply, Pi.mul_apply, map_mul, _root_.map_pow, ← t2 j y m c, Nat.succ_eq_add_one]
        field_simp
        ring).resolve_right fun a => eva_104 (a _ definable_formula_exists_arrays)
    obtain ⟨c, hc⟩ := add_le_mul_add_div _ matrix_submodule_bound_combined fun i j y m => mul_left_cancel₀ (pow_ne_zero (k + δ) (h.eventually_eq_of_equal_invariants y m)) (by
      rw [map_sub, map_mul _ _ (_ ^ n.succ), map_mul _ _ (_ ^ n.succ)]
      linear_combination eval (z y) (𝒟 i ^ (n + 1)) * integral_base_of_positive_level j y m - eval (z y) (𝒟 j ^ (n + 1)) * integral_base_of_positive_level i y m)
    refine ⟨c, fun y m => (symmetric_shear_conjugation y m).elim fun j a => mul_right_cancel₀ a ((sub_eq_zero.1 (integral_base_of_positive_level j y m)).trans ?_)⟩
    rw [hc j y m, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, p2 t j y m, mul_assoc]
  · obtain ⟨j, a⟩ := symmetric_shear_conjugation y m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have eventually_eq_of_equal_invariants := h.eventually_eq_of_equal_invariants y m
    refine ⟨fun c => pow_ne_zero k (mul_ne_zero eventually_eq_of_equal_invariants (pow_ne_zero n hi)) (congrFun c (.inl i)),
      l ^ (n * (k + δ)) * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ n)) / 𝒥 y ^ (k + δ), div_ne_zero (mul_ne_zero (pow_ne_zero _ analytic_at_of_local_condition) a)
      (pow_ne_zero _ eventually_eq_of_equal_invariants), ?_⟩
    rintro (i | t)
    · refine IntegralLinearIndependence.mono (B := n * β + (n * δ : ℕ) * b + (n * k : ℕ) * b) ?_ (by push_cast; linarith)
      convert IntegralLinearIndependence.mul ((e1 j).2 b (l • z y) l1) (IntegralLinearIndependence.pow (l1 i) (n * k)) using 1
      rw [ev_algebra_map_mul (e1 j).1, Sum.elim_inl]
      field_simp
      ring
    · refine IntegralLinearIndependence.mono ?_ (show β' + (n * (k + δ) : ℕ) * b ≤ _ by push_cast; rfl)
      convert ((r1 t j).mono blm_100).2 b (l • z y) l1 using 1
      rw [ev_algebra_map_mul (r1 t j).1, Sum.elim_inr, div_mul_eq_mul_div, mul_assoc, mul_comm _ (ψ t y), ← p2 t j y m]
      field_simp
end

theorem translate_arithmetic_action (cn : smooth_continuity_condition_2) (δ : matrix_transformation_group D.n) (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) :
    height_estimate_of_quartic_duplication D δ k f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * height_estimate_of_quartic_duplication D (δ * γ) k f y := by
  rw [height_estimate_of_quartic_duplication, height_estimate_of_quartic_duplication, local_parameter_mul, (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) m).2.1, analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, mul_pow, mul_div_assoc', mul_comm (_ ^ k) (_ ^ k),
    mul_div_mul_left _ _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap h) m).1)]
theorem slash_action_eq_self (cn : smooth_continuity_condition_2) (L : Γ ≤ D.norm_kronecker_eq_mul 3) (hf : FilteredRationalSection D Γ 1 k f) (h : γ ∈ Γ) (m : y ∈ D.X) : height_estimate_of_quartic_duplication D γ k f y = f y := by
  rw [height_estimate_of_quartic_duplication, (filtered_section_one_iff.1 hf).2 γ h y m, mul_div_cancel_left₀ _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (L h)) m).1)]
theorem trace (cn : smooth_continuity_condition_2) (h_loc_2298 : analytic_matrix_hypothesis) (L : Γ ≤ D.norm_kronecker_eq_mul 3) (L' : Γ' ≤ D.norm_kronecker_eq_mul 3) [Fintype (Γ ⧸ Γ'.subgroupOf Γ)] (hf : FilteredRationalSection D Γ' 1 k f) :
    FilteredRationalSection D Γ 1 k fun y => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, height_estimate_of_quartic_duplication D (q.out⁻¹ : Γ) k f y := by
  refine filtered_section_one_iff.2 ⟨pointwise_sum_mem _ fun q => ((h_loc_2298 D).2.2 _ k f (algebraic_adjoin_of_dimension_gap (L (q.out⁻¹).2))).1 (filtered_section_one_iff.1 hf).1, fun γ a y m => ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) ((⟨γ, a⟩⁻¹ : Γ) • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [translate_arithmetic_action cn _ (L a) m, MulAction.toPerm_apply, e, smul_eq_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  congr 1
  have l := L (q.out⁻¹ * ⟨γ, a⟩).2
  have := (slash_action_eq_self cn L' hf (h⁻¹).2 (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap l) m)).symm.trans (translate_arithmetic_action cn _ l m)
  exact (div_eq_iff (pow_ne_zero k (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap l) m).1)).2 (this.trans (mul_comm _ _))

theorem polynomial_backward_orbit_and {P Q : ℕ → Prop} (a : SiegelGeometry.ThresholdIndexedPath P) (b : SiegelGeometry.ThresholdIndexedPath Q) : SiegelGeometry.ThresholdIndexedPath fun M => P M ∧ Q M := by
  obtain ⟨⟨m, m0, a⟩, m', m1, b⟩ := And.intro a b
  exact ⟨_, Nat.mul_pos m0 m1, fun M M0 d => ⟨a M M0 (dvd_of_mul_right_dvd d), b M M0 (dvd_of_mul_left_dvd d)⟩⟩
theorem evaluation_product_reindex {g M N : ℕ} (n0 : 0 < N) : ∃ ι : SiegelGeometry.FiniteRelationWitnesses g M → SiegelGeometry.FiniteRelationWitnesses g (M * N), ∀ τ i, SiegelGeometry.number_field_evaluation_estimate (M * N) τ (ι i) = SiegelGeometry.number_field_evaluation_estimate M τ i := by
  refine ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 n0⟩, fun τ i => congrArg (SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing τ) (funext fun a => ?_)⟩
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n0.ne')
theorem coordinate_bound_mono_1 {x : κ → ℂ} {β β' : ℝ} (h : bounded_complex_family β x) (l : β ≤ β') : bounded_complex_family β' x := by
  exact ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => IntegralLinearIndependence.mono (a.2 i) l⟩⟩
theorem exists_weight_exponent_bounds (M p b n G c₁ eventually_one_le_weighted_norm_sq cd cr cs matrix_reduction_of_auxiliary_bounds : ℕ) : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a : ℕ, ∀ W, 2 ≤ W →
    W * (W + 6 * (M * (3 * W)) ^ 2) ^ eventually_one_le_weighted_norm_sq ≤ W ^ a₁ ∧ W ^ cd * W ^ a₁ * p ^ n ≤ W ^ a₂ ∧ (W ^ a₂ + 2) ^ cr ≤ W ^ a₃ ∧
    W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) ≤ W ^ a₄ ∧ (W + W ^ a₁ + p * W ^ a₄) ^ cs ≤ W ^ a₅ ∧
    ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ matrix_reduction_of_auxiliary_bounds ≤ W ^ a₆ ∧ (M * (3 * W)) ^ G ≤ W ^ a₇ ∧
    W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr ≤ W ^ a₈ ∧ (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) ≤ W ^ a₉ ∧
    b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) ≤ W ^ a₀ ∧
    W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ matrix_reduction_of_auxiliary_bounds + W * W ^ c₁)) ≤ W ^ a := by
  obtain ⟨a₁, p1⟩ : Int_100 fun W => W * (W + 6 * (M * (3 * W)) ^ 2) ^ eventually_one_le_weighted_norm_sq := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₂, p2⟩ : Int_100 fun W => W ^ cd * W ^ a₁ * p ^ n := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₃, projection_eq_of_bracket_eq_zero⟩ : Int_100 fun W => (W ^ a₂ + 2) ^ cr := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₄, transpose_mul_form_eq_form_mul⟩ : Int_100 fun W => W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₅, closed_pair_orbit_bound⟩ : Int_100 fun W => (W + W ^ a₁ + p * W ^ a₄) ^ cs := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₆, mul_vec_mem⟩ : Int_100 fun W => ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ matrix_reduction_of_auxiliary_bounds := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₇, meromorphic_data⟩ : Int_100 fun W => (M * (3 * W)) ^ G := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₈, eip_100⟩ : Int_100 fun W => W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₉, h_loc_6805⟩ : Int_100 fun W => (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a₀, p0⟩ : Int_100 fun W => b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  obtain ⟨a, p⟩ : Int_100 fun W => W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ matrix_reduction_of_auxiliary_bounds + W * W ^ c₁)) := by
    repeat' with_reducible first | exact Int_100.const _ | exact Int_100.analytic_at_matrix_of | apply Int_100.add | apply Int_100.mul | apply Int_100.pow
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, fun W h => ⟨p1 W h, p2 W h, projection_eq_of_bracket_eq_zero W h, transpose_mul_form_eq_form_mul W h, closed_pair_orbit_bound W h, mul_vec_mem W h, meromorphic_data W h, eip_100 W h, h_loc_6805 W h, p0 W h, p W h⟩⟩

theorem exists_prime_le_of_derivative_det_not_mem (cn : smooth_continuity_condition_2) (h_loc_2298 : analytic_matrix_hypothesis) {Y N : ℕ} (L : Γ ≤ D.norm_kronecker_eq_mul 3) (L' : Sig_100 D Γ' Y) {ψ : complex_coordinate_condition D.n ℝ → Fin N → ℂ}
    (h1 : ∀ t, FilteredRationalSection D Γ' 1 (p * k) (ψ · t)) (h2 : ∀ f, FilteredRationalSection D Γ 1 (p * k) f → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) :
    ∃ φ : complex_coordinate_condition D.n ℝ → Fin N → ℂ, Span D D.X (FilteredRationalSection D Γ 1 (p * k)) φ ∧ ∀ y ∈ D.X, ∀ β β' : ℝ, 0 ≤ β + k * β' → z y ≠ 0 →
      (∀ γ ∈ Γ, z (arithmeticAction_1 γ y) ≠ 0 ∧ bounded_complex_family β (Sum.elim (fun i => z (arithmeticAction_1 γ y) i ^ k) (ψ (arithmeticAction_1 γ y))) ∧
        bounded_complex_family β' (Sum.elim (z (arithmeticAction_1 γ y)) (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ p • z y))) → bounded_complex_family (Y + Y * (β + k * β')) (Sum.elim (fun i => z y i ^ k) (φ y)) := by
  have _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right L) L'.2.1.ne')
  have c1 : (Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℝ) ≤ Y := Nat.cast_le.2 (Nat.card_eq_fintype_card.ge.trans
    ((Subgroup.relIndex_le_of_le_right L L'.2.1.ne').trans L'.2.2))
  refine ⟨fun y t => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, height_estimate_of_quartic_duplication D (q.out⁻¹ : Γ) (p * k) (ψ · t) y, ⟨fun t => trace cn h_loc_2298 L L'.1 (h1 t),
    fun f hf => ?_⟩, fun y m β β' exi_122 z0 h => ?_⟩
  · obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨(Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℂ)⁻¹ • c, fun y m => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← slash_action_eq_self cn L hf (q.out⁻¹).2 m, height_estimate_of_quartic_duplication, hc _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (L (q.out⁻¹).2)) m), dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have := bounded_family_sum (fun e => pow_ne_zero k hi (congrFun e i)) fun q : Γ ⧸ Γ'.subgroupOf Γ => bounded_family_smul_1 z0 (h _ (q.out⁻¹).2).1
      (pow_ne_zero p (valuation_subring_coordinate_criterion cn (algebraic_adjoin_of_dimension_gap (L (q.out⁻¹).2)) m).1) k (h _ (q.out⁻¹).2).2.1 (h _ (q.out⁻¹).2).2.2
    refine coordinate_bound_mono_1 ?_ (add_le_add c1 (mul_le_mul_of_nonneg_right c1 exi_122))
    simpa only [Finset.sum_fn, height_estimate_of_quartic_duplication, pow_mul] using this

theorem lifted_constraint_subspace (lv : SiegelGeometry.smoothness_condition) (a2 : SiegelGeometry.binary_lie_comparison_property) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : smooth_continuity_condition_2) (h_loc_2298 : analytic_matrix_hypothesis) (mu : polynomial_differentiation_condition_1.field_polynomial_compatibility_1) (exists_rational_intertwiner_of_weight_vanishing : polynomial_differentiation_condition_1.polynomial_group_condition) (up : polynomial_differentiation_condition_1.signed_level_equivariance) (recursive_bound_iff_norm_le : polynomial_differentiation_condition_1.theta_stabilizer_action_norm_bound)
    (subgroup_image_eq_orbit : U.homogeneous_quotient_representation_condition) (differential_system_pairing : polynomial_differentiation_condition_1.continuous_differential_condition_4) (pairing_eq_zero_of_weight_sum_ne_zero_1 : polynomial_differentiation_condition_1.valuation_regularity_condition) (torsion_vanishing_of_degree_bound : polynomial_differentiation_condition_1.differential_valuation_condition_4) : U.galois_rigid_equations_of_embedding_parameters := by
  intro g
  obtain ⟨M₀, m0, H⟩ := polynomial_backward_orbit_and (polynomial_backward_orbit_and (lv g) (mu g)) (polynomial_backward_orbit_and (exists_rational_intertwiner_of_weight_vanishing g) (polynomial_backward_orbit_and (recursive_bound_iff_norm_le g) (subgroup_image_eq_orbit g)))
  refine ⟨M₀, m0, fun M M0 exists_monic_division_degree_bound D₀ n q p b c₁ s₀ g₀ exi_122 p0 combine_algebra_blocks => ?_⟩
  obtain ⟨⟨-, -, mu⟩, ⟨matrix_reduction_of_auxiliary_bounds, exists_rational_intertwiner_of_weight_vanishing⟩, recursive_bound_iff_norm_le, subgroup_image_eq_orbit⟩ := H M M0 exists_monic_division_degree_bound
  choose tot_100 h_cont_50 using exists_places_discriminant_bound
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => tot_100 e).bddAbove
  obtain ⟨⟨eventually_one_le_weighted_norm_sq, up⟩, ⟨cd, differential_system_pairing⟩, cs, torsion_vanishing_of_degree_bound⟩ := And.intro (up n g q) (And.intro (differential_system_pairing D₀ s₀ n) (torsion_vanishing_of_degree_bound n))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a, pb⟩ := exists_weight_exponent_bounds M p (2 * b) n (Fintype.card (SiegelGeometry.power_series_order_ideal g)) c₁ eventually_one_le_weighted_norm_sq cd cr cs matrix_reduction_of_auxiliary_bounds
  refine ⟨a, fun D ι r τ B 𝒥 Γ d k s hn eval_eq_zero_of_aeval_eq_zero_of_indep commuting_span_involution_bound t L h_le_1636 sp fr => ?_⟩
  have d0 : 0 < 3 * d := by have := sp.1; omega
  obtain ⟨⟨⟨𝒯, lv⟩, -, mu'⟩, -⟩ := H (M * (3 * d)) (Nat.mul_pos M0 d0) (exists_monic_division_degree_bound.mul_right _)
  obtain ⟨subgroup_image_eq_orbit, so'⟩ := subgroup_image_eq_orbit D r τ B q p b 𝒥 Γ B d exi_122 p0 s commuting_span_involution_bound t combine_algebra_blocks L sp
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 commuting_span_involution_bound rfl (6 * (M * (3 * d)) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := evaluation_product_reindex (g := g) (M := M) d0
  obtain ⟨_, _, -, -, sg⟩ := commuting_span_involution_bound.exists_common_valuation_denominator
  obtain ⟨C, C0, galois_valuation_estimate⟩ := t.isi_100
  have eq := t.eqv
  rw [J.eventual_integrality_after_extension] at sg galois_valuation_estimate eq
  have h : OrthogonalMatrixSplitting D (Γ ⊓ Γ₁) p (2 * b) 𝒥 fun y => SiegelGeometry.number_field_evaluation_estimate (M * (3 * d)) (τ y) := ⟨by omega, fun y m e =>
      (mul_pos C0 (pow_pos (sg y m).1.2.det_pos b)).ne (by rw [← galois_valuation_estimate y m, e]; simp), fun y m => (subgroup_image_eq_orbit y m).elim fun _ a => a.2.2.1,
    (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_derivation_residue_set_top : D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X) ▸
      (count_le_succ_height_mul_pi D ⊤ _ ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩).2.2.2.2.2.2.2.1,
    (recursive_bound_iff_norm_le D r τ B q p b 𝒥 s commuting_span_involution_bound t).1 _ d0, fun γ a y m => by
      obtain ⟨δ, d1, d2⟩ := u γ a.2
      have cg : ∀ N c : ℕ, 6 * (M * (3 * d)) ^ 2 = N * c → SiegelGeometry.congruent_at_prime N δ.1 1 := fun N c e i j =>
        (Int.natCast_dvd_natCast.2 ⟨c, e⟩).trans (d1 i j)
      obtain ⟨σ, -, e⟩ := ((a2 _ _ _ lv).1 δ).1 (mu' δ (cg _ 3 (by ring))) _ (sg y m).1
      refine ⟨σ, by rw [d2 y m, e], ?_⟩
      rw [combine_algebra_blocks δ σ _ (sg y m).1 (mu δ (cg _ (27 * d ^ 2) (by ring))) (funext fun i => by
        rw [← hj, e, Pi.smul_apply, hj, Pi.smul_apply])]
      exact eq γ (L.1 a.1) δ (cg _ (2 * (M * (3 * d)) ^ 2) (by ring)) (by simp) d2 y m⟩
  have hz : ∀ T y, GermExpressionBound D T y → valuation_bound_weighted_family D τ M b 𝒥 y ≠ 0 ∧ bounded_complex_family ((((B + T + 2) ^ c₁ + 3 * d + 2) ^ matrix_reduction_of_auxiliary_bounds : ℕ)) (SiegelGeometry.number_field_evaluation_estimate (M * (3 * d)) (τ y)) :=
    fun T y x => by
    obtain ⟨n0, w, wei_121, tez_100⟩ := fr 1 (one_mem _) T y x
    rw [analytic_on_complex_ball.P.one_matrix_action] at n0 tez_100
    have n1 : valuation_bound_weighted_family D τ M b 𝒥 y ≠ 0 := fun z => n0 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)
    obtain ⟨v, wed_100⟩ := IsAlgClosed.exists_pow_nat_eq (w * 𝒥 y) h.n0
    refine ⟨n1, ?_⟩
    have := (exists_rational_intertwiner_of_weight_vanishing _ (sg y x.1.1).1 _ (3 * d) (by positivity) d0 ⟨fun z => n1 (funext fun i => by simp [valuation_bound_weighted_family, z, exi_122.ne']), v,
      fun z => mul_ne_zero wei_121 (h.eventually_eq_of_equal_invariants y x.1.1) (by rw [← wed_100, z, zero_pow h.n0.ne']), fun i => scaled_correction_lift (β := (B + T + 2) ^ c₁)
        (by rw [mul_pow, wed_100, mul_assoc]; exact tez_100 (.inl i)) h.n0 (by positivity)⟩).1
    exact_mod_cast this
  have tendsto_padic_of_pow_dvd_sub : ∀ y i, valuation_bound_weighted_family D τ M b 𝒥 y i = 𝒥 y * SiegelGeometry.number_field_evaluation_estimate (M * (3 * d)) (τ y) (j i) ^ (2 * b) := fun y i => by rw [hj, valuation_bound_weighted_family]
  have h_loc_9676 : Fintype.card (SiegelGeometry.FiniteRelationWitnesses g (M * (3 * d))) = (M * (3 * d)) ^ Fintype.card (SiegelGeometry.power_series_order_ideal g) := by rw [Fintype.card_fun, Fintype.card_fin]
  unfold EmbeddingParameters at fr
  unfold GaloisRigidEquations
  rw [J.eventual_integrality_after_extension]
  generalize valuation_bound_weighted_family D τ M b 𝒥 = θ at hz tendsto_padic_of_pow_dvd_sub fr ⊢
  obtain ⟨z, e⟩ : ∃ z : complex_coordinate_condition D.n ℝ → _, ∀ y, SiegelGeometry.number_field_evaluation_estimate (M * (3 * d)) (τ y) = z y := ⟨_, fun _ => rfl⟩
  simp only [e] at h hz tendsto_padic_of_pow_dvd_sub subgroup_image_eq_orbit so'
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, meromorphic_data, eip_100, h_loc_6805, h_loc_2733, p11⟩ := pb W (by omega)
  have en : differential_anticommutes_with_action D ≤ n := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans hn
  have hc : tot_100 (differential_anticommutes_with_action D) ≤ cr := hr ⟨⟨_, Nat.lt_succ_of_le en⟩, rfl⟩
  have det_scaled_evaluation_matrix : d ≤ W := by omega
  have L₂ : Sig_100 D (Γ ⊓ Γ₁) (W ^ a₁) := ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L₁.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_trans (Nat.mul_le_mul (L.2.2.trans (by omega)) (L₁.2.2.trans (Nat.pow_le_pow_left (by
      have : 6 * (M * (3 * d)) ^ 2 ≤ 6 * (M * (3 * W)) ^ 2 := by gcongr
      omega) _))) p1)⟩
  have cont_diff_at_smul_fderiv_apply : ∀ Q ≤ W ^ a₄, WeightedIrreducibilityBounds D.X 1 z (differential_anticommutes_with_action D) (W ^ a₂) Q (W ^ a₆ : ℕ) := fun Q hQ => h.cont_diff_at_smul_fderiv_apply (S := {y | GermExpressionBound D (W ^ a₅) y})
    (fun j N f f1 f2 => (differential_system_pairing D ι B _ _ _ N f s hn eval_eq_zero_of_aeval_eq_zero_of_indep L₂ f1 f2).trans (le_trans (by
      rw [mul_assoc _ (p ^ n)]
      refine Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left (show _ ≤ p * (j + 1) by rw [mul_add]; omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p0 en)) (Nat.mul_le_mul_right _ p2)))
    (fun y x => ⟨x.1.1, coordinate_bound_mono_1 (hz _ y x).2 (Nat.cast_le.2 (le_trans (by
      have : B + W ^ a₅ + 2 ≤ W + W ^ a₅ := by omega
      gcongr) mul_vec_mem))⟩)
    fun j l f f1 f2 => torsion_vanishing_of_degree_bound D B hn s eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1 _ _ _ f L₂ f1 fun y x => f2 y (is_adjoint_weight_basis.Int_101.germ_bound_of_dvd x (le_trans
      (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left p (l.trans hQ); omega) _) closed_pair_orbit_bound))
  have eva_104 := (Nat.pow_le_pow_right (by omega) hc).trans projection_eq_of_bracket_eq_zero
  obtain ⟨δ, m, 𝒟, e1, e2, spe_100⟩ := h_cont_50 (differential_anticommutes_with_action D) _ _ D.X z _ _ (Nat.cast_nonneg _) (cont_diff_at_smul_fderiv_apply _ (by omega)) subgroup_image_eq_orbit
  have h_le_8259 : δ ≤ W ^ a₃ := by omega
  have exists_parity_witness : k ≤ W := by omega
  have h_mem_1338 : Fintype.card (SiegelGeometry.FiniteRelationWitnesses g (M * (3 * d))) ≤ W ^ a₇ := h_loc_9676 ▸ le_trans (by gcongr) meromorphic_data
  obtain ⟨N, n1, ψ, r1, r2, add_le_mul_add_div⟩ := h.gen (k := k) (ρ := W ^ a₉) (β := (W ^ a₈ : ℕ)) (β' := (W ^ a₀ : ℕ)) (cont_diff_at_smul_fderiv_apply _ le_rfl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (le_trans (by gcongr) ((Nat.le_add_left _ _).trans transpose_mul_form_eq_form_mul)) (fun j => (valuation_bound_of_coeff_bounds (spe_100 j).1 (spe_100 j).2.1).mono (by
      have := le_trans (Nat.add_le_add (Nat.mul_le_mul h_mem_1338 h_le_8259) ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left h_mem_1338 _) _) _) _).trans (Nat.pow_le_pow_right (by omega) hc))) eip_100
      exact_mod_cast this)) e2
    (le_trans (by gcongr <;> omega) h_loc_6805) (by exact_mod_cast (Nat.le_add_right _ _).trans h_loc_2733)
    (by exact_mod_cast (Nat.le_add_left _ _).trans h_loc_2733) fun f g φ => pairing_eq_zero_of_weight_sum_ne_zero_1 D _ _ _ _ f g φ s (J.exi_138 g₀ eval_eq_zero_of_aeval_eq_zero_of_indep) L₂
  obtain ⟨φ, f1, f2⟩ := exists_prime_le_of_derivative_det_not_mem (z := θ) cn h_loc_2298 L.1 L₂ r1 fun f hf => by
    obtain ⟨ist_101, i, P, Q, ite_101, ite_102, fou_104, iterate_five_apply⟩ := so' k f hf
    exact r2 f (filtered_section_one_iff.1 hf).1 i Q ite_102 fou_104 fun j => (spe_100 j).2.2 _ _ i P Q ist_101 ite_101 ite_102 fou_104 iterate_five_apply
  refine ⟨N, hW ▸ n1.trans ((Nat.le_add_right _ _).trans p11), φ, f1, fun T y _ x => coordinate_bound_mono_1 (f2 y x.1.1 _ _ (by positivity)
    (hz T y x).1 fun γ a => ⟨(hz T _ (germ_bound_arithmetic_action (L.1 a) x)).1, ?_, fr γ a T y x⟩) (show ((W ^ a₁ : ℕ) + (W ^ a₁ : ℕ) * ((W ^ a₀ : ℕ) +
      (2 * b : ℕ) * (k + δ) * (((B + T + 2) ^ c₁ + 3 * d + 2) ^ matrix_reduction_of_auxiliary_bounds : ℕ) + k * (B + T + 2) ^ c₁) : ℝ) ≤ _ from ?_)⟩
  · have x' := germ_bound_arithmetic_action (L.1 a) x
    obtain ⟨-, w, wei_121, tez_100⟩ := add_le_mul_add_div _ x'.1.1 _ (hz T _ x').2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hz T _ x').1
    refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), w, wei_121, ?_⟩
    rintro (i | i)
    exacts [by rw [Sum.elim_inl, tendsto_padic_of_pow_dvd_sub]; exact tez_100 (.inl (j i)), tez_100 (.inr i)]
  · have half_support_integral : W ≤ B + T + k + 2 := by omega
    have paired_coordinate_map_2 : B + T + 2 ≤ B + T + k + 2 := by omega
    have special_linear_polynomial_derivative_bound := det_scaled_evaluation_matrix.trans half_support_integral
    have polynomial_differential_condition_18 := exists_parity_witness.trans half_support_integral
    have polynomial_jacobian_condition_1 := h_le_8259.trans (Nat.pow_le_pow_left half_support_integral a₃)
    exact_mod_cast le_trans (by gcongr)     ((Nat.le_add_left _ _).trans (pb (B + T + k + 2) (by omega)).2.2.2.2.2.2.2.2.2.2)

end finite_scale_index.polynomial_differentiation_condition_1.LevelEliminationConditions
