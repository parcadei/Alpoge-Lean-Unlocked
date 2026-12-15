import P.EventualLinearChangeHeightCriterion_M46262
import P.IsUnitOfSpecializedBlockMatrix_M88099
import P.ExPowSuccNeZero_M22192
import P.ToRealMul_M22272

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition SiegelGeometry.ArithmeticMatrixTheory

theorem field_valuation_of_integrality (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (c0 : uniformized_torsion_subgroup) (g2 : finite_place_chordal_distance_properties.weierstrass_series_ideal) (lift_compatibility_of_intertwining : finite_place_chordal_distance_properties.assemble_complex_blocks)
    (continuous_polynomial_of_lie_reduction : finite_place_chordal_distance_properties.coordinate_algebra_intermediate_integrality) : galois_level_intertwining_congruence :=
  fun _ _ _ _ _ _ _ mk h4 a p _ is_compatible_lie_extension _ _ h => complex_automorphism_period_relation l1 exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 polynomial_matrix_data_5 c0 g2 lift_compatibility_of_intertwining continuous_polynomial_of_lie_reduction mk h4 a p is_compatible_lie_extension h

theorem mul_mem_of_gap_induction (y z : HomogeneousDerivationPolynomial g ℤ) (A : upper_half_plane_relation g ℤ) : cont_diff_at_complex_linear_apply (y * z) A = cont_diff_at_complex_linear_apply y (cont_diff_at_complex_linear_apply z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : power_series_order_ideal g × power_series_order_ideal g => A q.1 q.2) y z).symm (i, j)
theorem eval_period_action_polynomial (γ : GermExpressionBound g) (A : upper_half_plane_relation g ℤ) : cont_diff_at_complex_linear_apply (germ_derivation_polynomial γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [cont_diff_at_complex_linear_apply, germ_derivation_polynomial, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem matrix_action_single_1 (y : HomogeneousDerivationPolynomial g ℤ) (a b : power_series_order_ideal g × power_series_order_ideal g) : cont_diff_at_complex_linear_apply y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [cont_diff_at_complex_linear_apply, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem relative_derivation_of_equal_evaluations {l : ℕ} {y z : HomogeneousDerivationPolynomial g ℤ} (h : ∀ A, congruent_at_prime l (cont_diff_at_complex_linear_apply y A) (cont_diff_at_complex_linear_apply z A)) : Isr_100 l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, matrix_action_single_1, matrix_action_single_1] at this

theorem matrix_difference_mem (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (valuation_nat_cast_eq_one_of_base_mem _ a) (h.ge.trans (mul_le_of_le_one_right' (valuation_nat_cast_eq_one_of_base_mem _ c)))
theorem doubled_coordinates_vanish (sys : valuative_matrix_condition_2) {M l : ℕ} (analytic_at_of_local_condition : 0 < l) {c₀ : FiniteRelationWitnesses g M} {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g)
    (n0 : number_field_evaluation_estimate M τ c₀ ≠ 0) : DerivationEmbeddingInvariance (2 * l) (not_mem_of_residue_relations (2 * l)) (bounded_doubled_coordinates l c₀ τ) ∧ vanishes_on_lifts (2 * l) (bounded_doubled_coordinates l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert rational_witness_smul S (number_field_evaluation_estimate M τ c₀)⁻¹ using 2
  rw [bounded_doubled_coordinates, div_eq_inv_mul]
theorem hypersurface_equation_bound {l : ℕ} (analytic_at_of_local_condition : 0 < l) : satisfies_hypersurface_equations l (not_mem_of_residue_relations (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast analytic_at_of_local_condition.ne'
  refine ((ex_one_div_is_primitive_root analytic_at_of_local_condition).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [not_mem_of_residue_relations, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem doubled_coordinates_eq_tangent_minor {M l : ℕ} (M0 : 0 < M) (analytic_at_of_local_condition : 0 < l) (c₀ c : FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) {e : IntegralLieBracketBasis g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : bounded_doubled_coordinates l c₀ τ ((l : ℤ) • e) = tangent_minor_cross_identity M c₀ τ c := by
  rw [bounded_doubled_coordinates, tangent_minor_cross_identity, scaled_matrix_action, theta_value_eq_scaled_eval M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem doubled_coordinates_smul {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (analytic_at_of_local_condition : 0 < l) {c₀ : FiniteRelationWitnesses g M} {τ : WittCoordinateLift g}
    (S : DerivationEmbeddingInvariance (2 * l) (not_mem_of_residue_relations (2 * l)) (bounded_doubled_coordinates l c₀ τ)) (e : IntegralLieBracketBasis g) :
    ∃ n c, bounded_doubled_coordinates l c₀ τ ((l : ℤ) • e) = not_mem_of_residue_relations (2 * l) n * tangent_minor_cross_identity M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.eve_101 ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [doubled_coordinates_eq_tangent_minor M0 analytic_at_of_local_condition c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem valuation_mem_of_minor_relations {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (analytic_at_of_local_condition : 0 < l) {c₀ : FiniteRelationWitnesses g M} {τ : WittCoordinateLift g}
    (S : DerivationEmbeddingInvariance (2 * l) (not_mem_of_residue_relations (2 * l)) (bounded_doubled_coordinates l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, tangent_minor_cross_identity M c₀ τ c ∈ O)
    {T : Finset (FiniteRelationWitnesses g M)} (q : finite_witness_condition T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, tangent_minor_cross_identity M c₀ τ c = 1) :
    Num_100 O.valuation l (bounded_doubled_coordinates l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := doubled_coordinates_smul M0 d analytic_at_of_local_condition S a
    rw [e, map_mul, valuation_theta_factor_eq_one _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      doubled_coordinates_eq_tangent_minor M0 analytic_at_of_local_condition c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem algebraic_of_idempotent_presentation {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (analytic_at_of_local_condition : 0 < l) {c₀ : FiniteRelationWitnesses g M} {τ : WittCoordinateLift g}
    (S : DerivationEmbeddingInvariance (2 * l) (not_mem_of_residue_relations (2 * l)) (bounded_doubled_coordinates l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (tangent_minor_cross_identity M c₀ τ c)) (a : IntegralLieBracketBasis g) :
    IsAlgebraic ℚ (bounded_doubled_coordinates l c₀ τ a) := by
  have ist_101 : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * bounded_doubled_coordinates l c₀ τ a) :=
    finite_monomial_family_bound S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := doubled_coordinates_smul M0 d analytic_at_of_local_condition S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [theta_phase_pow_eq_one S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ ist_101)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem fixes_root_of_unity_of_unit_order {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have mem_zero_locus_iff := valuation_root_of_unity_2 O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at mem_zero_locus_iff
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 mem_zero_locus_iff.le)
  refine (div_eq_one_iff_eq z0).1 (root_of_unity_eq_one O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, mem_zero_locus_iff, div_one]

theorem prime_valuation_of_height (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (operator_relations_of_anticommutation : galois_level_intertwining_congruence) (c0 : uniformized_torsion_subgroup) (h4 : height_condition) (sys : valuative_matrix_condition_2) : etale_coordinate_intertwining := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, h_loc_22588, h_loc_2791, map_partial_sum⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have analytic_at_of_local_condition := lp.pos
  obtain ⟨S1, H1⟩ := doubled_coordinates_vanish sys analytic_at_of_local_condition hτ n0
  obtain ⟨paired_coordinate_locus_1, H2⟩ := doubled_coordinates_vanish sys analytic_at_of_local_condition hτ' h_loc_22588
  simp only [fun c => (map_partial_sum c).1] at e1
  simp only [fun c => (map_partial_sum c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → preserves_tagged_data O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : GermExpressionBound g, theta_conjugation_relation 32 γ.1 → Bou_100 (S I.ζ) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') O γ.1 →
      ∃ u, GaloisLevelCompatibility σ τ τ' u ∧ congruent_at_prime 4 (u 4) 1 ∧ (pow_100 l (u l) = pow_100 l γ.1 ∨ pow_100 l (u l) = -pow_100 l γ.1) := by
    rintro O σ v1 hO successor_submodule_condition hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have h_loc_22997 := matrix_difference_mem O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := matrix_difference_mem O (a := 2) (Dvd.dvd.trans (by norm_num) d) h_loc_22997
    have eip_100 : 0 < 8 * M ^ 2 := by positivity
    have map_zeta_ratio_inv_action : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (ex_one_div_is_primitive_root eip_100).pow_eq_one
    have mem_zero_locus_iff := valuation_root_of_unity_2 O.valuation eip_100.ne' map_zeta_ratio_inv_action
    obtain ⟨u, mk, eventually_one_le_weighted_norm_sq, k, hk⟩ := uniform_points_of_local_bounds_2 g M lv σ c₀ τ hτ τ' hτ' n0 (fixes_root_of_unity_of_unit_order successor_submodule_condition (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, h_loc_22997]
      simp) map_zeta_ratio_inv_action) fun c => by rw [← (map_partial_sum c).1, ← (map_partial_sum c).2, hσ]
    have h_loc_6072 : congruent_at_prime 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact congruent_at_prime_trans (mk.cyclotomic_exponents_compatible _ _ (by omega) this) (scaled_corrections_mem_valuation_subring.congruent_of_dvd this eventually_one_le_weighted_norm_sq)
    have residue_comparison_coordinate_transform : 0 < 32 * l ^ 2 := by positivity
    have extend_with_witnesses := valuation_mem_of_minor_relations M0 d analytic_at_of_local_condition S1 O (fun c => (map_partial_sum c).1 ▸ hO _) q (hO _) e1
    have G2 := valuation_mem_of_minor_relations M0 d analytic_at_of_local_condition paired_coordinate_locus_1 O (fun c => (map_partial_sum c).2 ▸ hO _) q (hO _) e2
    have fr := exists_embedding_transcendental_image O.valuation l lo paired_coordinate_locus_1 H2 v2 (matrix_difference_mem O (Dvd.intro_left M rfl) v1) (hypersurface_equation_bound analytic_at_of_local_condition) G2
      (.inl (congruent_at_prime_trans (congruent_at_prime_symm (mk.cyclotomic_exponents_compatible _ _ residue_comparison_coordinate_transform (Dvd.intro _ rfl))) h_loc_6072)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, mem_zero_locus_iff]; simp)
      fun x => by
        have h1 := successor_submodule_condition _ (algebraic_of_idempotent_presentation M0 d analytic_at_of_local_condition S1 (fun c => (map_partial_sum c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (curve_function_field_subspace_bound _ S1 H1 (by omega) v2 extend_with_witnesses x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ residue_comparison_coordinate_transform dvd_rfl, h_loc_2791, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (ex_pow_succ_ne_zero (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, mem_zero_locus_iff,
          one_pow, one_mul] at h2
    have co := scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 (mk.cyclotomic_exponents_compatible l _ residue_comparison_coordinate_transform ⟨32 * l, by ring⟩)
    exact ⟨u, mk, congruent_at_prime_trans (mk.cyclotomic_exponents_compatible 4 32 (by norm_num) (by norm_num)) (scaled_corrections_mem_valuation_subring.congruent_of_dvd (by norm_num) h_loc_6072),
      fr.imp (fun h => co.trans (scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 h)) fun h => co.trans ((scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : GermExpressionBound g, GaloisLevelCompatibility σ₀ τ τ' u₀ ∧ congruent_at_prime 4 (u₀ 4) 1 ∧
      (pow_100 l (u₀ l) = pow_100 l γ₀.1 ∨ pow_100 l (u₀ l) = -pow_100 l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨germ_derivation_polynomial γ₀ * v * germ_derivation_polynomial γ₀⁻¹, fun O σ v1 hO successor_submodule_condition hσ γ pm rel => relative_derivation_of_equal_evaluations fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO successor_submodule_condition hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 (hu' l analytic_at_of_local_condition).1
  have ist_101 := congrArg (pow_100 l) (val_mul_inv_val γ₀)
  have ite_101 := congrArg (pow_100 l) (val_mul_inv_val γ)
  have ite_102 := congrArg (pow_100 l) (inv_val_mul_val γ)
  rw [map_mul, map_one] at i0 ist_101 ite_101 ite_102
  have s' : pow_100 l (u' l) = pow_100 l (γ₀⁻¹).1 ∨ pow_100 l (u' l) = -pow_100 l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) ist_101) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, ist_101])
  have ope_100 : ∀ Y Z : upper_half_plane_relation g ℤ, congruent_at_prime l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      pow_100 l (γ₀⁻¹).1 * pow_100 l γ.1 * pow_100 l Y = pow_100 l Z * (pow_100 l (γ₀⁻¹).1 * pow_100 l γ.1) := fun Y Z => by
    rw [scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (ope_100 _ _).1 (operator_relations_of_anticommutation g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (congruent_at_prime_trans (congruent_intertwiner_mul (congruent_at_prime_refl _ _) (congruent_at_prime_trans f (congruent_at_prime_symm f₀))) (hu' 4 (by norm_num)).1)) a p l analytic_at_of_local_condition A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((ope_100 _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (pow_100 l γ₀.1), ist_101, one_mul, ite_102, mul_one])))
  simp only [mul_mem_of_gap_induction, eval_period_action_polynomial, inv_inv]
  rw [scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul, map_mul, map_mul, map_mul, map_mul, ← one_mul (pow_100 l γ.1), ← ist_101, mul_assoc (pow_100 l γ₀.1),
    mul_assoc (pow_100 l γ₀.1), this]
  simp only [mul_assoc, ite_101, mul_one]

end SiegelGeometry.MatrixSpecialization
