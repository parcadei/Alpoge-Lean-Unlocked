module
public import P.WittGaloisParameters_M21911
public import P.GaloisFieldMeasureCondition_M09036
public import P.UniformBasisCoordinates_M00621
public import P.UniformSingleCoordinate_M44247
public import P.BilinearFormLowerBound_M42036
public import P.ResidueAlgebraMapMul_M37888
public import P.AbsSqSubSqLe_M70639

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_finset_sum_le_1 {E : BlowupSequenceOpenCover L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.cone_sum_le_add _ _).trans (add_le_add le_rfl ih)

theorem le_two_mul_of_sq_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ 4 * t ^ 2) : x ≤ 2 * t := by
  nlinarith [sq_nonneg (x - 2 * t), sq_nonneg (x + 2 * t)]

theorem filtered_submodule_growth_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r F → ∀ h_loc_20758 : ℕ, cF ≤ h_loc_20758 → ∀ (K : WittGaloisParameters E m r F h_loc_20758) (j : Fin 2),
      ∀ (A : characteristic_locus → mem_of_coordinate_extension E.w.D E.top), siegel_uniformization_1 A →
      thi_100 (fun ω => E.w.conjugate_integer_family 1 A ω ≠
        E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) ω) ≤ E.sc.τ / 4 →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) (K.g j • (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)))) - (E.Z ^ k)⁻¹ / 3 ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) E.top A) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm h_loc_17113 hmn hr h_linIndep_34 hF h_loc_20758 _ K j A hA hpr
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hcR : k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have nor_101 : 2 ≤ E.nat_matrix_to_real := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_le_4551 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.log_terms_le_fractional_powers.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hE.1))
  have hn : K.G.n = r := K.n_eq
  have form_nonneg_of_mem : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.exists_multiple_of_eigenvalue_mem (F r)) := by
    rw [← K.frame_eq_eigenvalue_data r hrn]; exact K.inertia_action_of_finite_order r hrn
  have h_loc_19743 : SmallRangeSequence E.w E.sc m (K.G.M 0) := (K.adm 0 form_nonneg_of_mem).2
  have h_loc_17165 : SmallRangeSequence E.w E.sc m E.top := K.M_eq ▸ h_loc_19743
  have h_loc_10578 : siegel_uniformization_1 (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) :=
    com_125.Field.IntegralBasisPrimeParameters.uniform_basis_coordinates K.G (Nat.zero_le _)
  have dedekind_valuation := h_loc_10578.prime_power_lift_condition_reindex (K.g j)
  have homogeneous_component_mem_move : K.g j • E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) =
      E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) := by
    simp only [BlowupSequenceOpenCover.commute_or_bounded_common_multiple]
    rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul E.S, E.ℛ.eqv global_bound_of_local_estimates h_loc_19743 (K.g j) _ h_loc_10578]
  rw [homogeneous_component_mem_move]
  have h_loc_5136 : thi_100 (fun o => E.w.conjugate_integer_family 1 A o ≠
      E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.tau_pos]
  have hd := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.uniform_coordinate_extension_estimate E.ℛ hc1 global_bound_of_local_estimates h_loc_17165 h_loc_19743 hA dedekind_valuation h_loc_5136
  have hδ : dist (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)))
      (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) E.top A) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm]; exact (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans hd
  have key := bilinear_form_lower_of_dist_le (x := E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) hδ
  have h_le_5719 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      (Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound)).le
    have h2 : ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) ≤ E.Z := by push_cast; exact E.pow_le
    exact le_trans (by exact_mod_cast h1) (h2.trans h_le_4551)
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T → x ≤ 2 * E.sc.T := by
    intro x hx h
    apply le_two_mul_of_sq_le hx adj_101.le
    nlinarith [mul_le_mul_of_nonneg_right h_le_5719 adj_101.le]
  have hny : isi_100 (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)))
      ≤ 2 * E.sc.T := by
    simp only [BlowupSequenceOpenCover.commute_or_bounded_common_multiple]
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value]
    exact hsq _ dist_nonneg (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.power_basis_different_norm_bound E.ℛ hc1 nor_101 global_bound_of_local_estimates h_loc_19743 dedekind_valuation)
  have h_loc_23486 : isi_100 (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) ≤ r * (2 * E.sc.T) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value]
    unfold galois_weight_series
    refine (norm_finset_sum_le_1 (E := E) _ _).trans ?_
    have : ∀ i ∈ Finset.range K.G.n, isi_100 (E.ℛ.pow_100 (K.C.frame_vanishing_and_independence (K.G.n - i)) (K.G.MonotoneOrbitBounds i) (K.G.X i)) ≤ 2 * E.sc.T := by
      intro i hi
      have hi' : i < K.G.n := Finset.mem_range.1 hi
      exact hsq _ dist_nonneg (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.power_basis_different_norm_bound E.ℛ hc1 nor_101 (K.inertia_action_of_finite_order _ (Nat.sub_le _ _)) (K.adm i hi').1
        (com_125.Field.IntegralBasisPrimeParameters.NumberFieldResidues_1.uniformization_of_lt K.G hi'))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  set t := E.sc.T with ht
  set u : ℝ := t ^ (k + 2) with hu
  have hu0 : 0 < u := by positivity
  have hlo_128 : (r : ℝ) ≤ t ^ 3 := h_linIndep_34.trans (pow_le_pow_left₀ (by linarith) h_le_4551 3)
  have analytic_estimate_of_local_bounds : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ pol_110
  have hδ1 : E.sc.e * t ^ 2 ≤ 1 / (u * t ^ 4) := by
    have : (t ^ (k + 8))⁻¹ * t ^ 2 = 1 / (u * t ^ 4) := by
      rw [hu, show k + 8 = (k + 2) + 4 + 2 by ring, pow_add, pow_add]
      first | (field_simp; ring) | field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have prime_bound_le : 0 ≤ E.sc.e * t ^ 2 := by have := E.sc.ramification_index_pos; positivity
  have h_le_141 : E.sc.e * t ^ 2 ≤ t ^ 4 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u := one_le_pow₀ pol_110
    nlinarith [mul_le_mul analytic_estimate_of_local_bounds (mul_le_mul this analytic_estimate_of_local_bounds zero_le_one (by positivity)) (by norm_num) (by positivity)]
  have hsum : isi_100 (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) +
      2 * isi_100 (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω))) +
      E.sc.e * t ^ 2 ≤ 7 * t ^ 4 := by
    have h1 : (r : ℝ) * (2 * t) ≤ 2 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hlo_128 (by positivity : (0 : ℝ) ≤ 2 * t)]
    have h2 : t ≤ t ^ 4 := le_self_pow₀ pol_110 (by norm_num)
    linarith
  have hS0 : 0 ≤ isi_100 (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) +
      2 * isi_100 (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (prime_power_lift_condition_reindex (K.g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω))) +
      E.sc.e * t ^ 2 := add_nonneg (add_nonneg dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)) prime_bound_le
  have hmul := mul_le_mul hδ1 hsum hS0 (by positivity)
  have h7 : 1 / (u * t ^ 4) * (7 * t ^ 4) = 7 / u := by
    first | (field_simp; ring) | field_simp
  have height_bound_prod := hmul.trans h7.le
  have h_lt_1098 : 21 * E.Z ^ k ≤ u := by
    have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) h_le_4551 k
    have h2 : (21 : ℝ) ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_loc_22210 2
      linarith
    rw [hu, pow_add, mul_comm (21 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hfin : 7 / u ≤ (E.Z ^ k)⁻¹ / 3 := by
    have hz : 0 < E.Z ^ k := by positivity
    rw [div_le_iff₀ hu0]
    calc (7 : ℝ) = (E.Z ^ k)⁻¹ / 3 * (21 * E.Z ^ k) := by first | (field_simp; ring) | field_simp
      _ ≤ (E.Z ^ k)⁻¹ / 3 * u := mul_le_mul_of_nonneg_left h_lt_1098 (by positivity)
  linarith

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData

end
