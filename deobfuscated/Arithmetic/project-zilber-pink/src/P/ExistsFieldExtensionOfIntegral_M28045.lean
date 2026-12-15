import P.FgAdjoinAndIsTranscendenceBasis_M15935
import P.PolynomialExpressionBoundMapOfMonomial_M55910
import P.FgAdjoinAndIsTranscendenceBasis_M84468
import P.PrimeDegreeBoundsMapCastIntMatrix_M98250
import P.ExistsDualCoordinateExpansion_M56106

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le con_101 valuation_comparison_of_relations le_expansion exp_bound_mono exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {M : ℕ}
theorem doubled_bot_le (l : ComplexMatrixIdentities) (𝔥 : Lie (g + r)) : bounded_doubled_coordinates g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem derivation_defect_eq_dim_sub (l : ComplexMatrixIdentities) (L : SeparatingLevelCoordinates g M) {𝔥 : Lie (g + r)} {T} (a : SmallRangeSequence 𝔥 T) {W} (h : W ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) :
    transfer_definable_iff_from_distinguished_model M W + mollify_support_and_fderiv M W ≤ dyadic_quadratic_valuation_bound 𝔥 T := by
  have := Nat.sInf_le (s := {n | ∃ S, IndexedLocus M S ∧ W ⊆ S ∧ mollify_support_and_fderiv M S = n}) ⟨_, ⟨𝔥, T, a, doubled_bot_le l 𝔥, rfl⟩, h, (L.exists_nonzero_specialization_factor r 𝔥 T a).2.1⟩
  simp only [F.local_derivation_defect, sub_add_cancel]
  exact_mod_cast this
theorem linearized_chart_bound (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (L : SeparatingLevelCoordinates g M) {W : Set (WittCoordinateLift (g + r))} (s : W ⊆ theta_coordinate_value_pow_four_transform g r) {x} (h : x ∈ W) :
    (sd x : ℤ) ≤ transfer_definable_iff_from_distinguished_model M W + mollify_support_and_fderiv M W := by
  obtain ⟨𝔭, -, hp⟩ := (l.module_condition_1 g r).2.1
  obtain ⟨_, ⟨𝔥, T, a, -, rfl⟩, u, e⟩ := Nat.sInf_mem (s := {n | ∃ S, IndexedLocus M S ∧ W ⊆ S ∧ mollify_support_and_fderiv M S = n})
    ⟨_, _, ⟨𝔭, x, (hp x (s h)).1, doubled_bot_le l 𝔭, rfl⟩, fun y hy => mem_orbit_closure_of_mem _ ((hp x (s h)).2.1.ge (s hy)), rfl⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := u h
  obtain ⟨𝔨, c⟩ := exists_rational_local_matrix_data G γ 𝔥
  obtain ⟨-, t1, -, t2⟩ := (transfer_lie_bounds G l (germ_computable_of_mem l hγ) c).2.2 y hy.1
  have m := dyadic_bound_mono ((t1 (a.mem_auxiliary_sequence_of_small_range.1 hy)).transform_subobject_le_lie l) (arithmeticAction_1 γ.1 y)
  rw [t2, a.twice_valuation_bound_eq_lift_add_finrank l (a.mem_auxiliary_sequence_of_small_range.1 hy), ← (L.exists_nonzero_specialization_factor r 𝔥 T a).2.1, e] at m
  simp only [F.local_derivation_defect, sub_add_cancel]
  exact_mod_cast m
theorem slice_intersection_dimension_bound (l : ComplexMatrixIdentities) (L : SeparatingLevelCoordinates g M) {𝔩 : Lie (g + r)} {τ₀ q} (n : lie_subspace_compatible 𝔩 τ₀) {V} (h : V ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀))
    (hq : q ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) : transfer_definable_iff_from_distinguished_model M V + mollify_support_and_fderiv M V + dyadic_quadratic_valuation_bound (𝔩 ⊓ subobject_of_weighted_submodule q) q ≤ dyadic_quadratic_valuation_bound 𝔩 τ₀ + sd q := by
  obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ := (l.analytic_continuity_2 g r 𝔩 τ₀ n).2.1 q hq
  have a := ((l.module_condition_1 g r).2.2 q hq.1).1
  obtain ⟨s1, s2⟩ := ((l.analytic_continuity_2 g r 𝔩 q x1).2.2.2.1 _ (a.exists_spanning_field_generators l)).2.2.2.2 ((((l.module_condition_1 g r).2.2 q hq.1).2.2.2.1 𝔩 x1.2.1).1 x1)
  have := derivation_defect_eq_dim_sub l L (a.up le_sup_right s1.2.1) (h.trans (orbit_locus_mono _ (deformed_anticommutator.ge.trans (auxiliary_set_mono le_sup_left q))))
  unfold sd
  omega
theorem coordinate_rank_le_weight (k : AdmissibleMatrixHypotheses) {w Z : ℕ} {x : WittCoordinateLift (g + r)} (h : x ∈ matrix_coefficient_family_1 g r M w Z) (x0 : co M x ≠ 0) : exi_111 F.Alg_100 (co M x) ≤ w := by
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 x0
  by_contra hn
  obtain ⟨j, hj⟩ := ((k.hRK _ _ F.Alg_100 _ _ x0 x0).1 c₀ h₀ (w + 1)).1 (by omega)
  obtain ⟨f, pair_eq_code_of_equality, -, ⟨e, f1⟩, f2⟩ := h.2 (Fin.cons c₀ j)
  refine pair_eq_code_of_equality (map_injective (algebraMap ℤ F.Alg_100) (algebraMap ℤ F.Alg_100).injective_int
    ((differentiable_function_integral_estimate.A.exists_nonzero_integer_specialization hj (f1.map _) ?_).trans (map_zero _).symm))
  have : (Fin.cons 1 fun i => co M x (j i) / co M x c₀ : Fin (w + 1 + 1) → ℂ) = (co M x c₀)⁻¹ • (co M x ∘ Fin.cons c₀ j) :=
    funext fun i => Fin.cases (inv_mul_cancel₀ h₀).symm (fun i => div_eq_inv_mul _ _) i
  rw [aeval_map_algebraMap, this, ← valuation_sum_monomials_le_one, homogeneous_ideal_vanishes_smul (f1.map _), valuation_sum_monomials_le_one, f2, mul_zero]
theorem exists_field_extension_of_integral (G : ValuationGrowthHypotheses) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (L : SeparatingLevelCoordinates g M) {w Z : ℕ} (K : Subfield ℂ) [IsAlgClosed K]
    (c : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set (co M) F.Alg_100) (matrix_coefficient_family_1 g r M w Z)) {x} (h : x ∈ matrix_coefficient_family_1 g r M w Z) :
    ∃ W, ideal_rank_relation M (matrix_coefficient_family_1 g r M w Z) W ∧ x ∈ W ∧ transfer_definable_iff_from_distinguished_model M W + mollify_support_and_fderiv M W + exi_111 K (co M x) ≤ sd x + w := by
  obtain ⟨⟨𝒯, local_congruence_of_intertwining⟩, -⟩ := b.finite_index_condition_24 g r M _ _ L.good
  have no := (G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := L.gen r K inferInstance x h.1
  have level_subgroup_of_matrix_and_polynomial := lift_compatibility_of_intertwining (exists_equivariant_coordinate_algebra M K x) (mem_own_fiber _ _ h.1) subset_rfl
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := local_defect_lower_bound (is_subalgebra_orbit_image := IndexedLocus M) (⟨Nat.sSup_mem ⟨0, is_admissible_matrix.K.NaturalArithmetic_4.interpolation_data_mono (is_admissible_matrix.subfield_descent.combine_coordinate_families g1.1)
    (is_admissible_matrix.K.NaturalArithmetic_4.zero_bounded_and_mem_polar g1)⟩ no.bdd, fun _ => le_csSup no.bdd⟩ : IsGreatest (F.exists_convex_interpolation_data (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) (theta_coordinate_value_pow_four_transform g r)) _)
    g1 (point_closure_subset_closed (closed_mono_coefficients (algebraic_closure_le_factor_field K) c) h)
  have invariant_period_coefficient : transfer_definable_iff_from_distinguished_model M W ≤ transfer_definable_iff_from_distinguished_model M (exists_equivariant_coordinate_algebra M K x) := analytic_tensor_entry
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (G.f.binary_polynomial_1 _ _ _ _ _ local_congruence_of_intertwining).1 W F.Alg_100 tez_100.1 (Algebraic.countable ℚ ℂ |>.mono fun _ h => mem_algebraicClosure_iff.1 h)
  have h_le_4472 : mollify_support_and_fderiv M W ≤ mollify_support_and_fderiv M (exists_equivariant_coordinate_algebra M F.Alg_100 y) := (G.f.symplectic_shift _ _ _ no).2.2.2.1 _ _ y2
  have distinguished_value_2 := (L.gen r F.Alg_100 inferInstance y (tez_100.2.1 mixed_anticommutator_eq_scaled_delta).1).2.1
  have h_loc_9460 := coordinate_rank_le_weight k (tez_100.2.1 mixed_anticommutator_eq_scaled_delta) (local_congruence_of_intertwining.ne _ (tez_100.2.1 mixed_anticommutator_eq_scaled_delta).1)
  exact ⟨W, tez_100, twm_100 (mem_own_fiber _ _ h.1), by omega⟩
def exists_unit_intertwiner_2 {m v : ℕ} (y : Fin m × Fin v → ℂ) (u : Fin v → ℂ) (x : Fin (m + 1) × Fin v) : ℂ :=
  Fin.lastCases (u x.2) (fun i => y (i, x.2)) x.1
theorem matrix_function_bound_slices {m v D : ℕ} {Φ : (Fin (m + 1) × Fin v → ℂ) → ℂ} (h : matrix_function_bound D Φ) :
    (∀ u, matrix_function_bound D fun y => Φ (exists_unit_intertwiner_2 y u)) ∧ ∀ y, matrix_function_bound D fun u => Φ (exists_unit_intertwiner_2 y u) := by
  refine ⟨fun u => ?_, fun y => ?_⟩
  · convert h.fg_adjoin_and_is_transcendence_basis fun x => Fin.lastCases (.inl (u x.2)) (fun i => .inr (i, x.2)) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [exists_unit_intertwiner_2]
  · convert h.fg_adjoin_and_is_transcendence_basis fun x => Fin.lastCases (.inr x.2) (fun i => .inl (y (i, x.2))) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [exists_unit_intertwiner_2]
theorem reassemble_last_row {m v : ℕ} (y : Fin (m + 1) × Fin v → ℂ) : exists_unit_intertwiner_2 (fun x => y (x.1.castSucc, x.2)) (fun i => y (Fin.last m, i)) = y := by
  ext ⟨i, x⟩
  induction i using Fin.lastCases <;> simp [exists_unit_intertwiner_2]
theorem matrix_function_bound.mono {σ : Type} {d d' : ℕ} {f : (σ → ℂ) → ℂ} (h : matrix_function_bound d f) (l : d ≤ d') : matrix_function_bound d' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem matrix_representation_condition.mono {R R' : ℕ} (h : matrix_representation_condition g r M R) (l : R ≤ R') : matrix_representation_condition g r M R' := fun c =>
  let ⟨𝓔, a, b⟩ := h c
  ⟨𝓔, fun f x => ⟨(a f x).1.mono l (pow_le_pow_right₀ one_le_two l), (a f x).2⟩, b⟩

theorem n746359 {R μ j v n e M : ℕ} (b : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (h1 : μ ≤ R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) (h5 : e ≤ R) (abv_100 : M ≤ R) :
    8 * M ^ 2 ≤ E 1 R ∧ μ + j * v + 2 + j * n ≤ E 1 R ∧ (e + 1) ^ (v + 1) ≤ E 1 R ∧ 1 + (v + 1) * e ≤ E 1 R ∧ 1 + j ≤ E 1 R :=
  ⟨valuation_comparison_of_relations b (Le.mul Le.exists_exponential_counting_parameters (Le.pow (Le.measure_singleton_eq_zero abv_100) Le.exists_exponential_counting_parameters)), valuation_comparison_of_relations b (Le.add (Le.add (Le.add (Le.measure_singleton_eq_zero h1)
    (Le.mul (Le.measure_singleton_eq_zero h2) (Le.measure_singleton_eq_zero h3))) Le.exists_exponential_counting_parameters) (Le.mul (Le.measure_singleton_eq_zero h2) (Le.measure_singleton_eq_zero h4))),
    valuation_comparison_of_relations b (Le.pow (Le.add (Le.measure_singleton_eq_zero h5) Le.exists_exponential_counting_parameters) (Le.add (Le.measure_singleton_eq_zero h3) Le.exists_exponential_counting_parameters)),
    valuation_comparison_of_relations b (Le.add Le.exists_exponential_counting_parameters (Le.mul (Le.add (Le.measure_singleton_eq_zero h3) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero h5))), valuation_comparison_of_relations b (Le.add Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero h2))⟩
theorem power_bounds_of_rank_le {R n : ℕ} (b : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (h : n ≤ R) : (R + 2) ^ differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images n ≤ E 1 R ∧ R + 1 ≤ E 1 R ∧ (R + 1) ^ n ≤ E 1 R :=
  ⟨valuation_comparison_of_relations b (Le.pow (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.mul (Le.pow Le.exists_exponential_counting_parameters (Le.mul (Le.add (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters)
    (Le.add (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters))) (Le.pow (Le.add (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters) Le.exists_exponential_counting_parameters))), valuation_comparison_of_relations b (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters),
    valuation_comparison_of_relations b (Le.pow (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero h))⟩
theorem quadratic_terms_le_exp_bound {R j v n : ℕ} (b : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) :
    R * R + R * R + j * v ≤ E 1 R ∧ j * n + 1 ≤ E 1 R ∧ (j + 1) * R ≤ E 1 R :=
  ⟨valuation_comparison_of_relations b (Le.add (Le.add (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero le_rfl)) (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero le_rfl)))
    (Le.mul (Le.measure_singleton_eq_zero h2) (Le.measure_singleton_eq_zero h3))), valuation_comparison_of_relations b (Le.add (Le.mul (Le.measure_singleton_eq_zero h2) (Le.measure_singleton_eq_zero h4)) Le.exists_exponential_counting_parameters),
    valuation_comparison_of_relations b (Le.mul (Le.add (Le.measure_singleton_eq_zero h2) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero le_rfl))⟩
theorem degree_expression_le_exp {Z R c n e : ℕ} (b : PolynomialMatrix_4.ContainsSpecialLinear_1 Z) (h1 : R ≤ Z) (h2 : c ≤ Z) (h3 : n ≤ Z) (h4 : e ≤ Z) :
    2 * (n * e + c * ((2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ R * Z)) + 1 ≤ E 1 Z :=
  valuation_comparison_of_relations b (Le.add (Le.mul Le.exists_exponential_counting_parameters (Le.add (Le.mul (Le.measure_singleton_eq_zero h3) (Le.measure_singleton_eq_zero h4)) (Le.mul (Le.measure_singleton_eq_zero h2) (Le.mul (Le.pow
    (Le.add (Le.add (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)) (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl))) Le.exists_exponential_counting_parameters)
    (Le.pow (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero h1))) (Le.measure_singleton_eq_zero le_rfl))))) Le.exists_exponential_counting_parameters)
end is_admissible_matrix.period_block_projection
