import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ContDiffAtSmulFderivApply_M80529
import P.PolynomialDescentOfValuation_M23118
import P.ValuationComparisonOfConjugation_M40914

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.ValuedPolynomial_2
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.ValuationLinearAlgebra finite_scale_index.analytic_index_list_1.PeriodGrowthBounds MvPolynomial AckermannBounds_1 Pointwise
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
variable {D : IsHypersurfacePresentation} {F : ℕ → ℕ} {b d : ℕ} {g a : transform_compatible D.n ℚ} {x : complex_coordinate_condition D.n ℝ}

open finite_scale_index.holds_after_finite_extension finite_scale_index.H finite_scale_index.H.SiegelPolynomialCharts in
theorem exists_analytic_local_sections (bs : absolute_value_hypothesis) (polynomial_continuity_2 : finite_scale_index.F.polynomial_continuity_condition_17) (al : alg_of_size_of_invariant_siegel_quot) (coordinate_bound_of_growth : finite_scale_index.F.mv_polynomial_elimination_property) (sum_range_mul_projector : descent_polynomial_specialization_condition) (hx : x ∈ D.X) (f : complex_coordinate_condition D.n ℝ → ℂ)
    (hF : ∀ 𝓡 : Subalgebra ℂ (complex_coordinate_condition D.n ℝ → ℂ), N.AnalyticDerivatives.local_section_family_1 𝓡 block_mem_lie_algebra_iff → f ∈ 𝓡) (z : ∀ γ ∈ D.norm_kronecker_eq_mul 3, f (arithmeticAction_1 γ x) = 0) : ∀ y' ∈ D.X, f y' = 0 := by
  intro y' hy'
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D 3 three_pos dvd_rfl
  have a1 : ∀ x : complex_coordinate_condition D.n ℝ, arithmeticAction_1 1 x = x := fun x => (congrArg (· *ᵥ x) matrix_lift_one).trans (one_mulVec x)
  have n0 : D.lie_subspace_compatible ⊤ D.y₀ := ⟨NaturalScalarFamilyCondition.base_point_mem_1, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
  have hW := (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, complex_coordinate_components, k⟩ := sum_range_mul_projector D 3 _ θ 𝒯 three_pos dvd_rfl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub, -⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, abv_100⟩ := (coordinate_bound_of_growth D U y t.1).2 3 _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
  have h7 : D.X ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y := by
    have := Set.image_mono (f := arithmeticAction_1 γ⁻¹) (show D.X ⊆ _ from fun x m => abv_100 ⟨m, mem_derivation_residue_set_top⟩)
    rwa [(NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem hγ)).2, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action] at this
  obtain ⟨z₁, ist_101, e1⟩ := exists_adjoint_exp_parameter polynomial_continuity_2 t.1 (h7 hx)
  obtain ⟨z₂, ite_101, e2⟩ := exists_adjoint_exp_parameter polynomial_continuity_2 t.1 (h7 hy')
  have := k f (hF 𝓡 complex_coordinate_components) _ (k f (hF 𝓡 complex_coordinate_components) x (fun γ m => z γ (le m)) y hy _ (neg_mem ist_101)) y hy _ ite_101 1 (one_mem _)
  rwa [a1, e1, mulVec_neg, ad_neg_2, mulVec_mulVec y, mul_eq_one_comm.1 (exp_neg_mul_exp _), one_mulVec, ← e2] at this
theorem adjoint_orbit_approximation_one {n : ℕ} (h : 1 ≤ b) : Adj_101 b (1 : matrix_transformation_group n) := fun i j => by
  simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp [h]
theorem abs_matrix_mul_entry_le {n : ℕ} {A B : transform_compatible n ℤ} (h : ∀ i j, |A i j| ≤ b) (k : ∀ i j, |B i j| ≤ d) (i j) : |(A * B) i j| ≤ (n * (b * d) : ℕ) := by
  rw [mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ ((b : ℤ) * d) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (k l j) (abs_nonneg _) (Nat.cast_nonneg b))).trans_eq (by simp))
theorem adjoint_approximation_pow (j : ℕ) : ∀ γ ∈ {γ ∈ D.norm_kronecker_eq_mul 3 | Adj_101 b γ} ^ j, γ ∈ D.norm_kronecker_eq_mul 3 ∧ Adj_101 ((D.n * b + 1) ^ j) γ := by
  induction j with
  | zero => rintro _ rfl; exact ⟨one_mem _, adjoint_orbit_approximation_one le_rfl⟩
  | succ j ih =>
    rw [pow_succ']
    rintro _ ⟨γ, u, β, v, rfl⟩
    have e : D.n * (b * (D.n * b + 1) ^ j) ≤ (D.n * b + 1) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨mul_mem u.1 (ih β v).1, fun i l => ⟨(abs_matrix_mul_entry_le (fun i l => (u.2 i l).1) (fun i l => ((ih β v).2 i l).1) i l).trans (Nat.cast_le.2 e), ?_⟩⟩
    exact (abs_matrix_mul_entry_le (fun i l => ((ih β v).2 i l).2) (fun i l => (u.2 i l).2) i l).trans (Nat.cast_le.2 (mul_comm b _ ▸ e))
theorem complexify_matrix_action (γ : matrix_transformation_group D.n) (y) : block_mem_lie_algebra_iff (arithmeticAction_1 γ y) = intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1) *ᵥ block_mem_lie_algebra_iff y := by rw [← matrix_action_eq_arithmetic_action_2, coordinates_action]
theorem exists_bounded_orbit_family (pd : ∀ f : complex_coordinate_condition D.n ℝ → ℂ, (∀ 𝓡 : Subalgebra ℂ (complex_coordinate_condition D.n ℝ → ℂ), N.AnalyticDerivatives.local_section_family_1 𝓡 block_mem_lie_algebra_iff → f ∈ 𝓡) → (∀ γ ∈ D.norm_kronecker_eq_mul 3, f (arithmeticAction_1 γ x) = 0) →
    ∀ y' ∈ D.X, f y' = 0) (h : uniform_size_condition D 3 b) (o : 1 ≤ b) (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (γ : J → matrix_transformation_group D.n),
    Fintype.card J ≤ (D.n + 1) ^ k ∧ (∀ j, γ j ∈ D.norm_kronecker_eq_mul 3 ∧ Adj_101 ((D.n * b + 1) ^ ((D.n + 1) ^ k + 1)) (γ j)) ∧
      ∀ y ∈ D.X, ∃ t : J → ℂ, ∑ j, t j • ν k (block_mem_lie_algebra_iff (arithmeticAction_1 (γ j) x)) = ν k (block_mem_lie_algebra_iff y) := by
  classical
  have ch := value_direct_sum_ge_log_card (fun γ : matrix_transformation_group D.n => ν k (block_mem_lie_algebra_iff (arithmeticAction_1 γ x))) (fun γ => (exists_linear_veronese_action (intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1))).imp fun ρ e β => by
    rw [← e, ← complexify_matrix_action, Q.matrix_mul_action_eq_comp_apply]) (S := {γ ∈ D.norm_kronecker_eq_mul 3 | Adj_101 b γ}) ⟨one_mem _, adjoint_orbit_approximation_one o⟩ fun γ u => ⟨inv_mem u.1, fun i j => (u.2 i j).symm⟩
  have fr : Module.finrank ℂ ((Fin k → Option (Fin D.n)) → ℂ) = (D.n + 1) ^ k := by simp
  rw [fr] at ch
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_linearIndependent ℂ ((fun γ : matrix_transformation_group D.n => ν k (block_mem_lie_algebra_iff (arithmeticAction_1 γ x))) '' ({γ ∈ D.norm_kronecker_eq_mul 3 | Adj_101 b γ} ^ ((D.n + 1) ^ k + 1)))
  have := mul_vec_eq_zero_of_det_ne_zero.finite
  have := Fintype.ofFinite s
  choose γ g1 g2 using fun j : s => s1 j.2
  refine ⟨s, this, γ, mul_vec_eq_zero_of_det_ne_zero.fintype_card_le_finrank.trans_eq fr, fun j => adjoint_approximation_pow _ _ (g1 j), fun y m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by_contra fun n => ?_)⟩
  rw [funext g2, Subtype.range_coe, s2] at n
  obtain ⟨φ, u, v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine u (pd (fun y => φ (ν k (block_mem_lie_algebra_iff y))) (fun 𝓡 r => ?_) (fun β t => v.le ⟨_, ch β (h.1 t), rfl⟩) y m)
  convert sum_mem (t := Finset.univ) fun (f : Fin k → Option (Fin D.n)) _ => 𝓡.smul_mem (prod_mem (t := Finset.univ) fun i _ =>
    show (fun y => (f i).elim 1 (block_mem_lie_algebra_iff y)) ∈ 𝓡 by cases f i; exacts [one_mem _, r _]) (φ (Pi.single f 1)) using 1
  funext y
  rw [pi_eq_sum_univ' (ν k (block_mem_lie_algebra_iff y))]
  simp [ν, mul_comm]
def lie_coordinate_transform {n : ℕ} (L : IntegralLieBracket n) {A : Type} [CommRing A] (t i : A) (ξ : complex_coordinate_condition n A) : transform_compatible n A := t • (i • ad L A ξ - ad L A ξ ^ 2)
def BoundedTranscendenceData {n : ℕ} {A : Type} [CommRing A] (P P' : transform_compatible n A) : A := (P * P' + (1 - P) * (1 - P')).det
theorem theta_separation_of_linear_coefficients {ι : Type} {ξ : complex_coordinate_condition D.n (MvPolynomial ι ℂ)} (h : ∀ i, ξ i ∈ coefficientNorm_1 ι ^ 1) : ThetaOrbitSeparation 1 (ad D.L _ ξ) := fun i j => by
  rw [finite_scale_index.ad, Matrix.sum_apply]
  exact sum_mem fun k _ => show ξ k * ((D.L.c k i j : ℤ) : MvPolynomial ι ℂ) ∈ _ by
    rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem (h k) _
theorem exists_polynomial_pullback (P : transform_compatible D.n ℂ) : ∃ Q ∈ coefficientNorm_1 (Fin D.n) ^ (2 * D.n), ∀ y, eval (block_mem_lie_algebra_iff y) Q = BoundedTranscendenceData P (D.pm y) := by
  have u : ThetaOrbitSeparation 1 (ad D.L (MvPolynomial (Fin D.n) ℂ) X) := theta_separation_of_linear_coefficients variable_mem_neg_weight
  have v : ThetaOrbitSeparation 2 (lie_coordinate_transform D.L (C 2⁻¹) (C Complex.I) X) := (((u.cont_diff_at_smul_fderiv_apply _).up (by decide)).fg_adjoin_and_is_transcendence_basis (by rw [pow_two]; exact u.mul u)).cont_diff_at_smul_fderiv_apply _
  refine ⟨BoundedTranscendenceData (P.map C) (lie_coordinate_transform D.L (C 2⁻¹) (C Complex.I) X), by
    simpa only [zero_add, Fintype.card_fin, BoundedTranscendenceData] using (((ThetaOrbitSeparation.c (k := 0) P).mul v).add ((ThetaOrbitSeparation.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (ThetaOrbitSeparation.c (k := 0) P)).mul (ThetaOrbitSeparation.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis v))).det,
    fun y => ?_⟩
  have e : ∀ (t : MvPolynomial (Fin D.n) ℂ) (Y : transform_compatible D.n (MvPolynomial (Fin D.n) ℂ)), (eval (block_mem_lie_algebra_iff y)).mapMatrix (t • Y) = eval (block_mem_lie_algebra_iff y) t • (eval (block_mem_lie_algebra_iff y)).mapMatrix Y :=
    fun t Y => Matrix.ext fun i j => map_mul (eval (block_mem_lie_algebra_iff y)) t (Y i j)
  simp only [BoundedTranscendenceData, lie_coordinate_transform, (eval (block_mem_lie_algebra_iff y)).map_det, map_add, map_mul, map_sub, map_one, e, map_pow, eval_C]
  simp only [RingHom.mapMatrix_apply, analytic_index_list_1.PeriodGrowthBounds.map_matrix_ad, show (P.map C).map (eval (block_mem_lie_algebra_iff y)) = P from Matrix.ext fun _ _ => eval_C _,
    show eval (block_mem_lie_algebra_iff y) ∘ X = block_mem_lie_algebra_iff y from funext eval_X]
  rfl
theorem period_matrix_intertwining_of_weighted_pullback (h : WeightedPullbackData D D d g) (y) : intermediate_field_of_polynomial_hypotheses g * D.pm y = D.pm (trdeg_of_independent_coordinate_polynomials g y) * intermediate_field_of_polynomial_hypotheses g := by
  have := height_coordinates_eq_mul_vec h (block_mem_lie_algebra_iff y)
  rw [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, coordinates_action, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two,
    ← mul_assoc, this, mul_assoc, this, mul_assoc]
theorem det_transform_identity (h : WeightedPullbackData D D d g) (k : WeightedPullbackData D D b a) (y) : (intermediate_field_of_polynomial_hypotheses g).det * (D.pm y * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses a * D.pm y +
    (1 - D.pm y) * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses a * (1 - D.pm y)).det = BoundedTranscendenceData (D.pm (trdeg_of_independent_coordinate_polynomials g y)) (D.pm (trdeg_of_independent_coordinate_polynomials a y)) * (intermediate_field_of_polynomial_hypotheses a).det := by
  rw [BoundedTranscendenceData, ← det_mul, ← det_mul]
  congr 1
  have u : intermediate_field_of_polynomial_hypotheses g * D.pm y * intermediate_field_of_polynomial_hypotheses g⁻¹ = D.pm (trdeg_of_independent_coordinate_polynomials g y) := by rw [period_matrix_intertwining_of_weighted_pullback h, mul_assoc, pullback_factor_mul_inv h, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, u, pullback_factor_mul_inv h, period_matrix_intertwining_of_weighted_pullback k]
  simp only [mul_assoc, period_matrix_intertwining_of_weighted_pullback k]
theorem labelled_rows_of_integral_family {S : Subring ℂ} (t : 2⁻¹ ∈ S) (i : Complex.I ∈ S) (h : integral_family_condition_2 S (block_mem_lie_algebra_iff x)) : LabelledRowArray S (D.pm x) :=
  (((LabelledRowArray.ad h).smul i).fg_adjoin_and_is_transcendence_basis (pow_two (D.complex_structure_intertwine x) ▸ (LabelledRowArray.ad h).mul (LabelledRowArray.ad h))).smul t
theorem dependent_block_coordinate {R : ℕ} (h : dependent_automorphy_entries ℝ R x) (i) : is_dependent_over_set R (block_mem_lie_algebra_iff x i) := K.P.dependent_map Complex.ofRealHom (h (i, ()))
theorem one_le_valuation_of_integral_ratios (bs : absolute_value_hypothesis) (polynomial_continuity_2 : finite_scale_index.F.polynomial_continuity_condition_17) (al : alg_of_size_of_invariant_siegel_quot) (coordinate_bound_of_growth : finite_scale_index.F.mv_polynomial_elimination_property) (sum_range_mul_projector : H.SiegelPolynomialCharts.descent_polynomial_specialization_condition) (fl : K.mul_vec_preimage_with_coefficients_in_set) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (pow_100 : valuation_reduction_principle F) : analytic_polynomial_system_condition (mem_succ_of_bounded_iteration F) := by
  classical
  intro D c 𝔱 R h
  have m : c ∈ D.X := h.2.1.1.1
  have B : ContainsSpecialLinear_1 (F R) := h.1.1.trans (transfer_invariant_valuation_predicate.m768693 R)
  have n : D.n ≤ F R := h.1.2.1.1.trans (transfer_invariant_valuation_predicate.m768693 R)
  obtain ⟨J, _, γ, cd, s, sp⟩ := exists_bounded_orbit_family (exists_analytic_local_sections bs polynomial_continuity_2 al coordinate_bound_of_growth sum_range_mul_projector m) ((pow_100 D R h.1).2.2 3 three_pos (K.P.exists_rescaled_parameter_bounds h.1.1)) (K.P.exists_rescaled_parameter_bounds B) (2 * D.n)
  have power_growth_estimate_of_le_pow : 2 * D.n ≤ A 1 (F R) := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) B (K.P.exists_rescaled_parameter_bounds B) n
  have polynomial_bound_by_sixth_power : (D.n + 1) ^ (2 * D.n) ≤ A 2 (F R) := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.ad (j := 0) B n (K.P.exists_rescaled_parameter_bounds B)) power_growth_estimate_of_le_pow
  have eight_mul_sq_le_add_three_cube : (D.n * F R + 1) ^ ((D.n + 1) ^ (2 * D.n) + 1) ≤ A 4 (F R) :=
    NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) B n le_rfl) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))) (NumberFieldPolynomials_5.ad B polynomial_bound_by_sixth_power (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
  have q : ∀ j, IteratedIdealBounds (A 4 (F R)) (pairing_condition_of_abs_det_le (γ j).1) := fun j i l => exists_int_eq_coordinate (((s j).2 i l).1.trans (Nat.cast_le.2 eight_mul_sq_le_add_three_cube)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
  have st : ∀ j {z : ℂ}, is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[4] (A j (F R))) z → is_dependent_over_set (A (1 + j) (F R)) z := fun j z t => is_dependent_over_set_mono_1 t ((special_linear_small_rank (NumberFieldPolynomials_5.exi_138 B)).trans NumberFieldPolynomials_5.iterate_bound_add.le)
  have h_loc_14151 : ∀ j i, is_dependent_over_set (A 6 (F R)) (block_mem_lie_algebra_iff (arithmeticAction_1 (γ j) c) i) := fun j i => by
    rw [complexify_matrix_action]
    exact st 5 (dependent_sum_of_card_le_1 (s := Finset.univ) (f := fun l => intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (γ j).1) i l * block_mem_lie_algebra_iff c l) (by simpa using NumberFieldPolynomials_5.polynomial_sum_range_bound n) fun l _ =>
    st 4 (dependent_mul (exists_bounded_annihilator_rat (q j i l)) (is_dependent_over_set_mono_1 (dependent_block_coordinate h.2.2.1 l) (NumberFieldPolynomials_5.polynomial_sum_range_bound (transfer_invariant_valuation_predicate.m768693 R))) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))))
  have := fl Empty _ J (A 7 (F R)) (of fun f j => C (ν (2 * D.n) (block_mem_lie_algebra_iff (arithmeticAction_1 (γ j) c)) f)) (NumberFieldPolynomials_5.exi_138 B) (by simp) (NumberFieldPolynomials_5.up (cd.trans polynomial_bound_by_sixth_power))
    fun f j => zero_free_polydisc_const (st 6 (dependent_finset_prod_1 (by simpa using NumberFieldPolynomials_5.up power_growth_estimate_of_le_pow) fun i _ => by
      cases f i; exacts [by simpa using M.dependent_of_int_abs_le_one (K := ℂ) (NumberFieldPolynomials_5.exi_138 B) (c := 1) le_rfl, h_loc_14151 j _]))
  rw [NumberFieldPolynomials_5.iterate_bound_add] at this
  have le := (transfer_invariant_valuation_predicate.m768693 R).trans (NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound (j := 0) transfer_invariant_valuation_predicate (by decide))
  refine ⟨Finset.univ.image fun j => pairing_condition_of_abs_det_le (γ j).1, Finset.card_image_le.trans ((cd.trans polynomial_bound_by_sixth_power).trans (NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound transfer_invariant_valuation_predicate (by decide))), fun a u => ?_,
    fun p hp l V w w' d g o k => by_contra fun z => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 u
    exact ⟨sq_le_sq_add_error (q j) (NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound transfer_invariant_valuation_predicate (by decide)), 1, analytic_index_list_1.val_151 (s j).1⟩
  have tuple_closure_hom := fun {z : ℂ} (t : is_dependent_over_set R z) => algebraic_eventually_mem_valuation_ring t p hp (le.trans_lt l) V w
  have ist_101 := fun {d g} (o : Nat.Coprime d p) (k : WeightedPullbackData D D d g) => (labelled_rows_of_weighted_pullback (v := ⟨V, w⟩) hp o k).le hermitian_subring_le
  have ite_101 : ∀ {d g}, Nat.Coprime d p → WeightedPullbackData D D d g → integral_family_condition_2 V.toSubring (block_mem_lie_algebra_iff (trdeg_of_independent_coordinate_polynomials g c)) := fun o k =>
    (coordinates_action _ c).symm ▸ (ist_101 o k).exi_110 fun i => tuple_closure_hom (dependent_block_coordinate h.2.2.1 i)
  have ite_102 := fun {x : complex_coordinate_condition D.n ℝ} => labelled_rows_of_integral_family (x := x) (S := V.toSubring) (tuple_closure_hom (K.P.dependent_of_quartic_eq_one h.1.1 16 le_rfl (by norm_num)))
    (tuple_closure_hom (K.P.dependent_of_quartic_eq_one h.1.1 1 (by decide) (by simp)))
  have fou_104 := ite_102 fun i => tuple_closure_hom (dependent_block_coordinate h.2.2.1 i)
  have y : trdeg_of_independent_coordinate_polynomials g c ∈ D.X := k.2.1.2 c m
  obtain ⟨t, e⟩ := sp _ y
  have commuting_span_involution_bound : ∀ (t : J → MvPolynomial Empty ℂ) f, constantCoeff ((of (fun f j => C (ν (2 * D.n) (block_mem_lie_algebra_iff (arithmeticAction_1 (γ j) c)) f)) *ᵥ t) f) =
      ∑ j, ν (2 * D.n) (block_mem_lie_algebra_iff (arithmeticAction_1 (γ j) c)) f * constantCoeff (t j) := fun t f => by simp [mulVec, dotProduct]
  have e' : ∀ f, ∑ j, ν (2 * D.n) (block_mem_lie_algebra_iff (arithmeticAction_1 (γ j) c)) f * constantCoeff (C (t j) : MvPolynomial Empty ℂ) = ν (2 * D.n) (block_mem_lie_algebra_iff (trdeg_of_independent_coordinate_polynomials g c)) f :=
    fun f => by simpa [mul_comm] using congrFun e f
  obtain ⟨t', e1, e2⟩ := this p hp ((NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound transfer_invariant_valuation_predicate (by decide)).trans_lt l) V w (fun j => C (t j)) fun f μ => by
    rw [Subsingleton.elim μ 0]
    exact ((commuting_span_involution_bound _ f).trans (e' f)).symm.subst (motive := (· ∈ V)) (prod_mem fun i _ => by cases f i; exacts [one_mem _, ite_101 o k _])
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_polynomial_pullback (D.pm (trdeg_of_independent_coordinate_polynomials g c))
  have u := eval_eq_sum_of_veronese bracket_quadratic_form_le fun f => (e' f).symm.trans ((commuting_span_involution_bound _ f).symm.trans ((congrArg (fun x => constantCoeff (x f)) e1.symm).trans (commuting_span_involution_bound t' f)))
  simp only [definable_formula_exists_arrays] at u
  rw [BoundedTranscendenceData, show D.pm (trdeg_of_independent_coordinate_polynomials g c) * D.pm (trdeg_of_independent_coordinate_polynomials g c) + (1 - D.pm (trdeg_of_independent_coordinate_polynomials g c)) * (1 - D.pm (trdeg_of_independent_coordinate_polynomials g c)) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (bounded_annihilator_idempotent y).1, det_one] at u
  refine (V.valuation.map_sum_lt one_ne_zero fun j _ => IntegralValuations.P.small ?_ (e2 j 0)).ne ((congrArg _ u.symm).trans (map_one _))
  have r : WeightedPullbackData D D 1 (pairing_condition_of_abs_det_le (γ j).1) := analytic_index_list_1.val_151 (s j).1
  have r1 := ist_101 p.coprime_one_left r
  have r2 := (analytic_index_list_1.valuation_eq_one_of_mul_eq_one r1.det (ist_101 p.coprime_one_left (exists_left_inverse_pullback r)).det (by rw [← det_mul, pullback_factor_mul_inv r, det_one, map_one])).1
  rw [← analytic_index_list_1.valuation_mul_of_left_eq_one r2, mul_comm, ← matrix_action_eq_arithmetic_action_2, ← det_transform_identity k r]
  exact analytic_index_list_1.homogeneous_system_change_of_basis (ist_101 o k).det (IntegralValuations.P.valuation_eval_var_lt_one ((((fou_104.mul (ist_101 o (exists_left_inverse_pullback k))).mul r1).mul fou_104).add ((((LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis fou_104).mul (ist_101 o (exists_left_inverse_pullback k))).mul r1).mul
    (LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis fou_104))).det fun t => z ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), t⟩)

end PolynomialMethods.M.ValuedPolynomial_2
