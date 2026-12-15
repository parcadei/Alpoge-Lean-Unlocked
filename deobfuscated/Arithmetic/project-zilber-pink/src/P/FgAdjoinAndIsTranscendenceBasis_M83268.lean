import P.OneLeValuationOfIntegralRatios_M37841
import P.MemOfCoordinateExtension_M54671

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.ValuationLinearAlgebra finite_scale_index.L PolynomialMethods.M.ValuedPolynomial_2
open PolynomialMethods (is_dependent_over_set GradedFractionGenerators mem_succ_of_bounded_iteration)
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials Gal_100)
variable {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {p d d' R j : ℕ} {v : PadicComplexValuation p} {g a : transform_compatible D.n ℚ} {F : ℕ → ℕ}

theorem theta_integrality_of_polynomial_bounds (partial_derivative_relations : PolynomialMethods.M.repeated_block_matrix F) (h : PolynomialMethods.M.TorsionUniformization_1 D c 𝔱 R) : ∃ (E E' : transform_compatible D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ (∀ i j, is_dependent_over_set (F R) (E i j)) ∧
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ corrected_block_apply D.L (block_mem_lie_algebra_iff c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : PadicComplexValuation p) δ, SelfAdjointLieProjection v c 𝔱 δ → ∃ l : _ → ℂ, intermediate_field_of_polynomial_hypotheses δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨e, al, k⟩ := partial_derivative_relations D c 𝔱 R h
  have b := h.2.1
  clear h
  let E : transform_compatible D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : transform_compatible D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ corrected_block_apply D.L (block_mem_lie_algebra_iff c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • block_mem_lie_algebra_iff c) (Submodule.smul_mem _ _ (mem_cell_iff_scaled_bounds.2 fun φ =>
      mem_real_span_of_rational_duals.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [ad_smul_of_comm_ring, ← corrected_block_apply] at h
    have u := congrArg (· *ᵥ e i) (valuation_det_le_of_span b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w tez_100 twm_100 using wt
  refine ⟨E, _, w, i, fun i j => al j i, tez_100, dg _ _ twm_100, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  choose l h' using fun i => (k i).2 _ (height_coordinates_eq_mul_vec h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (coordinates_action δ _).symm.trans (congrArg block_mem_lie_algebra_iff ((lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [ad_smul_of_comm_ring]; exact twm_100 i) (h' i)⟩
theorem lie_representation_field_compatibility (ch : N.analytic_matrix_condition_17) (m : c ∈ D.X) (hp : p.Prime) (hj : WeightedPullbackData D D d' a) (h : WeightedPullbackData D D d g) (r : LabelledRowArray (HermitianLieRepresentation v) (D.pm c))
    (i : integral_family_condition_2 (HermitianLieRepresentation v) (Complex.I • block_mem_lie_algebra_iff c)) (bounded_relation_complexity_of_section_coordinate : LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses a)) (weierstrass_invariants_and_torsion_mem : LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses g⁻¹))
    (o : v.V.valuation (D.pm c * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses a * D.pm c + (1 - D.pm c) * intermediate_field_of_polynomial_hypotheses g⁻¹ * intermediate_field_of_polynomial_hypotheses a * (1 - D.pm c)).det = 1) :
    integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c (a⁻¹ * g)) := by
  obtain ⟨b, -, e, -⟩ := exists_iterate_stable_prime_subset ch m (weighted_pullback_comp (exists_left_inverse_pullback hj) h)
  rw [Matrix.mul_inv_rev, pullback_inv_inv hj, matrix_lift_mul_2, ← mul_assoc] at e
  exact solve hp ((r.mul weierstrass_invariants_and_torsion_mem).mul bounded_relation_complexity_of_section_coordinate) (((LabelledRowArray.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis r).mul weierstrass_invariants_and_torsion_mem).mul bounded_relation_complexity_of_section_coordinate) r i b e o.not_lt
open MvPolynomial in
theorem linear_substitution_total_degree_bound {k : ℕ} (t : ℂ) (q a : transform_compatible D.n ℂ) (Ξ : Matrix (Fin D.n) (Fin k) ℂ) :
    (BoundedLatticePairs D.L (C t) (q.map C) (a.map C) (Ξ.map C *ᵥ X) : MvPolynomial (Fin k) ℂ).totalDegree ≤ 2 * D.n := by
  have u : ThetaOrbitSeparation 1 (ad D.L _ (-(Ξ.map C *ᵥ X : _ → MvPolynomial (Fin k) ℂ))) := theta_separation_of_linear_coefficients fun i => neg_mem
    (show ∑ l, C (Ξ i l) * X l ∈ _ from sum_mem fun l _ => by rw [C_mul']; exact Submodule.smul_mem _ _ (variable_mem_neg_weight l))
  have z := fun q : transform_compatible D.n ℂ => ThetaOrbitSeparation.c (ι := Fin k) (k := 0) q
  have := ((((z q).mul ((ThetaOrbitSeparation.tendsto_of_flat_valuation_transfer.add u.up).add ((u.mul u).cont_diff_at_smul_fderiv_apply t))).mul (z a)).mul (z q)).add
    (((ThetaOrbitSeparation.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (z q)).mul (z a)).mul (ThetaOrbitSeparation.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (z q))).up
  rw [← pow_two] at this
  simpa only [BoundedLatticePairs, zero_add, add_zero, Fintype.card_fin] using finite_conjugates_of_integral_tuple this.det
def PolynomialExpressionBound (F : ℕ → ℕ) (R j : ℕ) {l m : Type} (M : Matrix l m ℂ) : Prop := ∀ a b, is_dependent_over_set (F^[j] R) (M a b)
section
variable (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (B : PolynomialMethods.ContainsSpecialLinear_1 R) {l m n : Type} {M M' : Matrix l m ℂ}
include transfer_invariant_valuation_predicate
theorem iterate_le_succ_level {j' : ℕ} (h : j ≤ j' := by omega) : F^[j] R ≤ F^[j'] R := Function.monotone_iterate_of_id_le transfer_invariant_valuation_predicate.m768693 h R
theorem PolynomialExpressionBound.up (h : PolynomialExpressionBound F R j M) {j' : ℕ} (e : j ≤ j' := by omega) : PolynomialExpressionBound F R j' M := fun a b => (h a b).up (iterate_le_succ_level transfer_invariant_valuation_predicate e)
include B
theorem definable_vector_combination (j : ℕ) : 65536 ≤ F^[j] R := le_trans B (iterate_le_succ_level (j := 0) transfer_invariant_valuation_predicate)
theorem PolynomialExpressionBound.add (h : PolynomialExpressionBound F R j M) (k : PolynomialExpressionBound F R j M') : PolynomialExpressionBound F R (j + 1) (M + M') := fun a b =>
  (PolynomialMethods.M.exists_quartic_theta_relation (definable_vector_combination transfer_invariant_valuation_predicate B j) (h a b) (k a b)).up (transfer_invariant_valuation_predicate.image_mem_of_dual_frames.trans_eq (Function.iterate_succ_apply' F j R).symm)
theorem PolynomialExpressionBound.fg_adjoin_and_is_transcendence_basis (h : PolynomialExpressionBound F R j M) (k : PolynomialExpressionBound F R j M') : PolynomialExpressionBound F R (j + 1) (M - M') := fun a b =>
  (transfer_invariant_valuation_predicate.dependent_sub (h a b) (k a b) (definable_vector_combination transfer_invariant_valuation_predicate B j)).up (Function.iterate_succ_apply' F j R).ge
variable [Fintype m] [DecidableEq m] (cd : Fintype.card m ≤ R)
omit [Fintype m] in
theorem PolynomialExpressionBound.tendsto_of_flat_valuation_transfer : PolynomialExpressionBound F R j (1 : Matrix m m ℂ) := fun a b => by
  rw [one_apply]; split_ifs
  exacts [by simpa using PolynomialMethods.M.dependent_of_int_abs_le_one (K := ℂ) (definable_vector_combination transfer_invariant_valuation_predicate B j) (c := 1) le_rfl, by simpa using PolynomialMethods.M.dependent_of_int_abs_le_one (K := ℂ) (definable_vector_combination transfer_invariant_valuation_predicate B j) (c := 0) zero_le_one]
include cd
theorem PolynomialExpressionBound.mul {N : Matrix m n ℂ} (h : PolynomialExpressionBound F R j M) (k : PolynomialExpressionBound F R j N) : PolynomialExpressionBound F R (j + 1) (M * N) := fun a b =>
  (transfer_invariant_valuation_predicate.valuation_matrix_mul h k (cd.trans (iterate_le_succ_level (j := 0) transfer_invariant_valuation_predicate)) (definable_vector_combination transfer_invariant_valuation_predicate B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem PolynomialExpressionBound.exi_104 {E E' : Matrix m m ℂ} (h : PolynomialExpressionBound F R j E) (e : E' * E = 1) : PolynomialExpressionBound F R (j + 1) E' := fun a b =>
  (transfer_invariant_valuation_predicate.inst_matrix_inverse_regularity h e (cd.trans (iterate_le_succ_level (j := 0) transfer_invariant_valuation_predicate)) (definable_vector_combination transfer_invariant_valuation_predicate B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem PolynomialExpressionBound.det {E : Matrix m m ℂ} (h : PolynomialExpressionBound F R j E) : is_dependent_over_set (F^[j + 1] R) E.det :=
  (transfer_invariant_valuation_predicate.analytic_at_det_of_entries h (cd.trans (iterate_le_succ_level (j := 0) transfer_invariant_valuation_predicate)) (definable_vector_combination transfer_invariant_valuation_predicate B j)).up (Function.iterate_succ_apply' F j R).ge
end
theorem lattice_pair_dependence_bound (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (B : PolynomialMethods.ContainsSpecialLinear_1 R) (n : D.n ≤ R) {q a : transform_compatible D.n ℂ} (h : PolynomialExpressionBound F R 3 q) (k : PolynomialExpressionBound F R 2 a) (t : ℂ) :
    is_dependent_over_set (F^[8] R) (BoundedLatticePairs D.L t q a 0) := by
  have cd : Fintype.card (Fin D.n) ≤ R := by simpa using n
  have r := (PolynomialExpressionBound.tendsto_of_flat_valuation_transfer transfer_invariant_valuation_predicate B).fg_adjoin_and_is_transcendence_basis transfer_invariant_valuation_predicate B h
  simpa [BoundedLatticePairs, ad_zero_2] using (((((h.up transfer_invariant_valuation_predicate).mul transfer_invariant_valuation_predicate B cd (k.up transfer_invariant_valuation_predicate)).mul transfer_invariant_valuation_predicate B cd (h.up transfer_invariant_valuation_predicate)).add transfer_invariant_valuation_predicate B
    ((r.mul transfer_invariant_valuation_predicate B cd (k.up transfer_invariant_valuation_predicate)).mul transfer_invariant_valuation_predicate B cd (r.up transfer_invariant_valuation_predicate))).det transfer_invariant_valuation_predicate B cd :)
open MvPolynomial IsLocalRing in
theorem finset_of_iteration (ch : N.analytic_matrix_condition_17) (t1 : orbit_data_product_and_uniqueness) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (tor : PolynomialMethods.M.rational_box_arithmetic_condition F) (partial_derivative_relations : PolynomialMethods.M.repeated_block_matrix F) (ce : PolynomialMethods.M.analytic_polynomial_system_condition F) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition F) :
    PolynomialMethods.M.valuation_presentation_condition (mem_succ_of_bounded_iteration F) := fun D c 𝔱 M R z ⟨M0, lie_word_functional_list, conjugate_orbit_condition⟩ => by
  classical
  have b := z.2.1
  have m : c ∈ D.X := b.1.1
  have constantZero_1 := z.1.1
  have nR : D.n ≤ R := z.1.2.1.1
  have cn : Fintype.card (Fin D.n) ≤ R := by simpa using nR
  obtain ⟨E, E', w, i, h_loc_19501, tez_100, e, hδ⟩ := theta_integrality_of_polynomial_bounds partial_derivative_relations z
  replace h_loc_19501 : PolynomialExpressionBound F R 1 E := h_loc_19501
  have h_loc_2057 := h_loc_19501.exi_104 transfer_invariant_valuation_predicate constantZero_1 cn i
  obtain ⟨k, ε, mul_ad_eq_zero_of_weights, f⟩ := factorial_mem_prime_of_log_norm_bound i tez_100 e m
  have qq : PolynomialExpressionBound F R 3 (D.pm c) := f ▸ PolynomialExpressionBound.mul transfer_invariant_valuation_predicate constantZero_1 (by simpa using (mul_ad_eq_zero_of_weights.trans ((Nat.div_le_self _ 2).trans (rank_le_width _))).trans nR)
    (fun _ _ => h_loc_19501.up transfer_invariant_valuation_predicate (j' := 2) (by decide) _ _) fun _ _ => h_loc_2057 _ _
  obtain ⟨s₀, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := ce D c 𝔱 R z
  let J := {x // x ∈ s₀}
  let a : J → {α // ∃ d, WeightedPullbackData D D d α} := fun j => ⟨j.1, (s2 _ j.2).2⟩
  have skew_adjoint_of_hermitian_contraction : ∀ j, PolynomialExpressionBound F R 1 (intermediate_field_of_polynomial_hypotheses (a j).1) := fun j x y => PolynomialMethods.M.exists_bounded_annihilator_rat ((s2 _ j.2).1 x y)
  have h_loc_9301 := fun j => (skew_adjoint_of_hermitian_contraction j).exi_104 transfer_invariant_valuation_predicate constantZero_1 cn (pullback_inverse_mul (a j).2.choose_spec)
  have exists_subst_hom_preserving_constant : ∀ {S : Subring ℂ}, LabelledRowArray S E → LabelledRowArray S E' → LabelledRowArray S (E.submatrix id ε) ∧ LabelledRowArray S (E'.submatrix ε id) ∧ LabelledRowArray S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ LabelledRowArray.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => BoundedLatticePairs D.L (C 2⁻¹) ((D.pm c).map C) ((intermediate_field_of_polynomial_hypotheses (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = BoundedLatticePairs D.L 2⁻¹ (D.pm c) (intermediate_field_of_polynomial_hypotheses (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [linear_coeff_vector_map]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  refine PolynomialMethods.M.holds_after_finite_extension_mono (P := fun p v => ∀ j P, PolynomialMethods.M.AnalyticParametrization (F^[j] R) P → j ≤ 99 → P p v)
    (fun p hp t V l l' s j P h k => PolynomialMethods.M.analytic_parametrization_mono_1 h (transfer_invariant_valuation_predicate.homogeneous_relation_matrix j k) p hp t V l l' s) (fun p v hp U δ ty => ?_) le_rfl
  have T := U 1 _ (tor D c 𝔱 M R z M0 conjugate_orbit_condition) (by decide)
  have U' := U 1 _ (PolynomialMethods.M.analytic_parametrization_of_finite_data mul_vec_eq_zero_of_det_ne_zero) (by decide)
  have exi_138 : M + Fintype.card J * (Finset.univ.sup fun j => (Q j).totalDegree) < p := by
    have vector_submodule_of_matrix : PolynomialMethods.ContainsSpecialLinear_1 (F R) := definable_vector_combination transfer_invariant_valuation_predicate constantZero_1 1
    exact U 2 _ (PolynomialMethods.M.analytic_parametrization_mono_1 (PolynomialMethods.M.analytic_parametrization_large_primes _) ((PolynomialMethods.NumberFieldPolynomials_5.ad vector_submodule_of_matrix (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (conjugate_orbit_condition.trans (transfer_invariant_valuation_predicate.m768693 R))) (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (by simpa [J] using s1))
      ((Finset.sup_le fun j _ => linear_substitution_total_degree_bound _ _ _ _).trans (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) vector_submodule_of_matrix (PolynomialMethods.K.P.exists_rescaled_parameter_bounds vector_submodule_of_matrix) (nR.trans (transfer_invariant_valuation_predicate.m768693 R)))))).trans transfer_invariant_valuation_predicate.image_mem_of_dual_frames)) (by decide)
  have sum_mul_vec_smul : ∀ {x : ℂ}, is_dependent_over_set (F^[2] R) x → x ∈ HermitianLieRepresentation v := fun h => U 3 _ (PolynomialMethods.M.analytic_parametrization_mono_1 (coordinate_bound_of_growth.algebraic_mem_after_finite_extension h (definable_vector_combination transfer_invariant_valuation_predicate constantZero_1 2))
    (max_le (iterate_le_succ_level transfer_invariant_valuation_predicate) (Function.iterate_succ_apply' F 2 R).ge)) (by decide)
  have coordinate_matrix_linear_map_2 : LabelledRowArray (HermitianLieRepresentation v) E := fun x y => sum_mul_vec_smul (h_loc_19501.up transfer_invariant_valuation_predicate (by decide) x y)
  have h_loc_7862 : LabelledRowArray (HermitianLieRepresentation v) E' := fun x y => sum_mul_vec_smul (h_loc_2057 x y)
  have exists_residue_hom : integral_family_condition_2 (HermitianLieRepresentation v) (Complex.I • block_mem_lie_algebra_iff c) := fun x => sum_mul_vec_smul ((transfer_invariant_valuation_predicate.siegel_arithmetic_action_mul (PolynomialMethods.K.P.dependent_of_quartic_eq_one constantZero_1 1 (by decide) (by simp)) (dependent_block_coordinate z.2.2.1 x) constantZero_1).up
    (iterate_le_succ_level (j := 1) transfer_invariant_valuation_predicate))
  have r2 : (2 : ℂ)⁻¹ ∈ HermitianLieRepresentation v := sum_mul_vec_smul (PolynomialMethods.K.P.dependent_of_quartic_eq_one (definable_vector_combination transfer_invariant_valuation_predicate constantZero_1 2) 16 le_rfl (by norm_num))
  have bounded_relation_complexity_of_section_coordinate : ∀ j, (LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses (a j).1) ∧ LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses (a j).1⁻¹)) ∧ v.V.valuation (BoundedLatticePairs D.L 2⁻¹ (D.pm c) (intermediate_field_of_polynomial_hypotheses (a j).1⁻¹) 0) = 1 := fun j =>
    ⟨⟨fun x y => sum_mul_vec_smul ((skew_adjoint_of_hermitian_contraction j).up transfer_invariant_valuation_predicate (by decide) x y), fun x y => sum_mul_vec_smul (h_loc_9301 j x y)⟩,
      U 8 _ (PolynomialMethods.M.eventually_valuation_eq_one_1 (lattice_pair_dependence_bound transfer_invariant_valuation_predicate constantZero_1 nR qq (h_loc_9301 j) _) (exists_iterate_stable_prime_subset ch m (a j).2.choose_spec).2.2.2) (by decide)⟩
  obtain ⟨h_arg_6260, h_loc_9297, aeval_eq_zero_iff_of_prime_relation⟩ := exists_subst_hom_preserving_constant coordinate_matrix_linear_map_2 h_loc_7862
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, valuation_specialization_of_integral_generator⟩ := conj i tez_100 e hp (coordinate_matrix_linear_map_2.le hermitian_subring_le) (h_loc_7862.le hermitian_subring_le) hk fl ul
  have := Nat.le_of_dvd M0 lie_word_functional_list
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, weighted_pullback_self one_pos, weighted_pullback_self one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 hk
    exact weighted_pullback_self_iff.2 ⟨hp.pos, h1, h2, h3, exists_matrix_prime_smul hp hk c1, exists_matrix_prime_smul hp (exists_left_inverse_pullback hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, equivalence_of_level_dvd lie_word_functional_list t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := exists_galois_equivariant_injection (v := v) hp
  have cm : ∀ {x}, x ∈ HermitianLieRepresentation v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, hermitian_subring_le h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    bounded_lattice_pairs_mem (cm r2) (fun _ _ => cm (aeval_eq_zero_iff_of_prime_relation _ _)) (fun _ _ => cm ((bounded_relation_complexity_of_section_coordinate j).1.2 _ _)) (LabelledRowArray.exi_110 (fun _ _ => cm (h_arg_6260 _ _)) fun x => ⟨X x, map_X ..⟩)
  have eventually_residue_span_bound : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (BoundedLatticePairs D.L 2⁻¹ (D.pm c) (intermediate_field_of_polynomial_hypotheses (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, submodule_bound_of_compatible_valuations, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := count_1 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (eventually_residue_span_bound j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (bounded_relation_complexity_of_section_coordinate j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → transform_compatible D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, WeightedPullbackData D D d (a' o)) ∧ LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses (a' o)) ∧ LabelledRowArray (HermitianLieRepresentation v) (intermediate_field_of_polynomial_hypotheses (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, weighted_pullback_self one_pos⟩, labelled_rows_of_weighted_pullback hp p.coprime_one_left (weighted_pullback_self one_pos), labelled_rows_of_weighted_pullback hp p.coprime_one_left (exists_left_inverse_pullback (weighted_pullback_self one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, exists_left_inverse_pullback h⟩, (bounded_relation_complexity_of_section_coordinate j).1.2, (pullback_inv_inv h).symm ▸ (bounded_relation_complexity_of_section_coordinate j).1.1⟩
  let u := fun {ξ} (x : integral_family_condition_2 (HermitianLieRepresentation v) ξ) y => (⟨_, hermitian_subring_le (h_loc_9297.exi_110 x y)⟩ : v.V)
  let ConvexCoordinateChart := fun β (z : Option J × _) => β ∈ matrix_coordinate_polynomial.period_comparison_family D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ WeightedPullbackData D D d η ∧ WeightedPullbackData D D d η' ∧ β * η = η' * δ ∧
    ∃ x : integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ matrix_coordinate_polynomial.period_comparison_family D p M δ, ∃ z ∈ Z, ConvexCoordinateChart β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have unit_equation_ratio_height_le := fun {ξ} (x : integral_family_condition_2 (HermitianLieRepresentation v) ξ) => determinant_product_equations_of_fintype (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := h_loc_9297.exi_110 x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, submodule_bound_of_compatible_valuations]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (cont_diff_at_smul_fderiv_apply t' v.lt)
    by_cases x : integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c (1 * η'))
    · exact ⟨_, (unit_equation_ratio_height_le x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ : ∃ j, integral_family_condition_2 (HermitianLieRepresentation v) (hermitian_pairing_eq_twice_norm_sq c ((a j).1⁻¹ * η')) := by
      obtain ⟨b, u, y⟩ := U' d η' o h'
      exact ⟨⟨b, u⟩, lie_representation_field_compatibility ch m hp (s2 b u).2.choose_spec h' aeval_eq_zero_iff_of_prime_relation exists_residue_hom (bounded_relation_complexity_of_section_coordinate ⟨b, u⟩).1.1 (labelled_rows_of_weighted_pullback hp o (exists_left_inverse_pullback h')) y⟩
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (unit_equation_ratio_height_le y).2 j ((eventually_residue_span_bound j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ hermitian_pairing_eq_twice_norm_sq c ((a j).1⁻¹ * η') = _ from (exists_iterate_stable_prime_subset ch m (weighted_pullback_comp r h')).1] at n
    exact (one_mul η').symm ▸ exists_common_exceptional_integer ch m hp h' r aeval_eq_zero_iff_of_prime_relation exists_residue_hom r2 (bounded_relation_complexity_of_section_coordinate j).1.2 y n
  have B : ∀ β β' z, ConvexCoordinateChart β z → ConvexCoordinateChart β' z → LabelledRowArray v.V.toSubring (intermediate_field_of_polynomial_hypotheses (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, h_loc_1158⟩ := ha z.1
    choose t t1 t2 using fun n => prime_dvd_of_valuation_lt_one_1 hp (sub_mem (h_loc_9297.exi_110 x' n) (h_loc_9297.exi_110 x n)) ((submodule_bound_of_compatible_valuations (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := sta_101 ch m (weighted_pullback_comp r g) (weighted_pullback_comp r g') hk (hermitian_subring_le r2) valuation_specialization_of_integral_generator (by
      rw [Matrix.mul_inv_rev, matrix_lift_mul_2]; exact ((labelled_rows_of_weighted_pullback hp o (exists_left_inverse_pullback g)).mul h_loc_1158).le hermitian_subring_le) (matrix_lift_mul_2 .. ▸ (r1.mul (labelled_rows_of_weighted_pullback hp o' g')).le hermitian_subring_le)
      (fun n => hermitian_subring_le (x n)) (fun n => hermitian_subring_le (x' n)) (by
        rw [neg_add_eq_sub, ← (exists_iterate_stable_prime_subset ch m (weighted_pullback_comp r g)).1, ← (exists_iterate_stable_prime_subset ch m (weighted_pullback_comp r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.exi_110 ((h_arg_6260.le hermitian_subring_le).exi_110 t1))
    have := (((labelled_rows_of_weighted_pullback hp o h).le hermitian_subring_le).mul this).mul ((labelled_rows_of_weighted_pullback hp o' (exists_left_inverse_pullback h')).le hermitian_subring_le)
    rwa [← matrix_lift_mul_2, ← matrix_lift_mul_2, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), inv_mul_of_weighted_pullback r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, mul_inv_eq_one_of_weighted_pullback h, one_mul, mul_assoc, mul_assoc,
      mul_inv_eq_one_of_weighted_pullback h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, ConvexCoordinateChart β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (map_zeta_ratio_inv_action.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos mul_ad_eq_zero_of_weights)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, exists_witness_of_equiv_pullbacks hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (eqv_trans r.1.2.1 (eqv_symm hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
