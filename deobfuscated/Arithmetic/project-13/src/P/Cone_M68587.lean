module

public import P.MeasurableBoundedOne_M83477
public import P.PrimePowerFiberScalingFinsetSum_M02210

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPosition_1 (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | exists_glued_residue_data (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPosition_1 T E ((T l).G j E) (residue_profile_mem D n (nonnegative_scale_weight η l j) E)
  | com_108 : GeneralPosition_1 T E (cutoff_reduction D n η Λ E) (cutoff_reduction D n η Λ E)
  | top : GeneralPosition_1 T E (witt_lift_matrix_condition W E) (witt_lift_matrix_condition W E)
def con_100 (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (E : characteristic_locus → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (GeneralPosition_1 T E) x y}
structure SeparatedPrimeScales (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, HomogeneousEliminationData p η l
  disjoint_span_image_1 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l'

variable (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (E : characteristic_locus → ZMod (p ^ n))
theorem scaled_lift_mem_polar_and_bounded (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ con_100 T E := ⟨_, .gen (.exists_glued_residue_data l hj)⟩
theorem smul_differential_mem_top : witt_lift_matrix_condition W E ∈ con_100 T E := ⟨_, .gen .top⟩
theorem residue_profile_linear_combination (a : Λ × Fin n → ℝ≥0) : Span (GeneralPosition_1 T E) (reduction_of_interval_quotients T a E)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun q => a q • residue_profile_mem D n (nonnegative_scale_weight η q.1 (q.2 + 1)) E) :=
  Span.prime_power_fiber_scaling_finset_sum fun q _ => .smul _ (.gen (.exists_glued_residue_data q.1 q.2.2))
theorem convex_combination_mem_unit_interval (a : Λ × Fin n → ℝ≥0) : reduction_of_interval_quotients T a E ∈ con_100 T E := ⟨_, residue_profile_linear_combination T E a⟩

variable [W.IsDense] {E} (hE : siegel_uniformization_1 E)
include hE
omit T in
theorem observable_relation_transfer : bou_100 E (cutoff_reduction D n η Λ E) := (residue_profile_equivariant fun _ => fundamental_interval_measurable_bound).eqv.exists_base_coordinates_of_galois_stable_line hE
theorem GeneralPosition_1.exists_base_coordinates_of_galois_stable_line {T : ∀ l : Λ, SubobjectIntervalQuotient D n η l} {x y : W.M.F} (h : GeneralPosition_1 T E x y) : bou_100 E x := by
  cases h with
  | exists_glued_residue_data l hj => exact ((T l).equivariant_filtration_of_le _ hj).eqv.exists_base_coordinates_of_galois_stable_line hE
  | com_108 => exact observable_relation_transfer hE
  | top => exact bounded_parameter_set_of_loc hE.1

theorem lifted_bilinear_form_nonneg (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : bou_100 E u) : 0 ≤ matrix_family_bilinear_form ((T l).G j E) u :=
  bilinear_form_nonneg_of_equivariant ((T l).equivariant_filtration_of_le j hj) ((T l).g_mono_of_inseparable_residue_comparison j j le_rfl hj) hE (hu.parameter_condition_of_local hE.1)
theorem scaled_pairing_lower_bound (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * det_scaled_evaluations_eq_smul η ≤ matrix_family_bilinear_form ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := equivariant_filtration_local_estimate (ϱ := 1) ((T l).equivariant_filtration_of_le j hn) (by simpa using (T l).le_smul_of_weight_le j hn) hE.1 (f := id) hE
    (((T l).equivariant_filtration_of_le j' hj').eqv.exists_base_coordinates_of_galois_stable_line hE) (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 ((T l).g_mono_of_inseparable_residue_comparison j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).pairing_eq_index_mul j hn E hE).2] at this

variable {T} (h : SeparatedPrimeScales p η Λ)
include h
private theorem residue_form_le_original (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPosition_1 T E x y) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) y ≤ matrix_family_bilinear_form ((T l).G j E) x := by
  have fix := hx.exists_base_coordinates_of_galois_stable_line hE
  cases hx with
  | com_108 => exact (cutoff_pairing_zero hE l.2 hj).trans_le (lifted_bilinear_form_nonneg T hE l hj fix)
  | top => rw [valuation_pairing_eq_scaled_coeff hE (h.par l l.2) hj, matrix_family_pairing_comm, ((T l).pairing_eq_index_mul j hj E hE).1]
  | @exists_glued_residue_data l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with h_loc_15441 | h_loc_15441
      · exact (residue_profile_pairing_eq hE (h.par l l.2) h_loc_15441 hj').trans_le (scaled_pairing_lower_bound T hE l h_loc_15441 hj')
      · rw [matrix_family_pairing_comm, matrix_family_pairing_comm ((T l).G j E)]
        exact (residue_profile_pairing_eq hE (h.par l l.2) h_loc_15441 hj).trans_le (scaled_pairing_lower_bound T hE l h_loc_15441 hj)
    · exact (distinct_residue_profiles_orthogonal hE h.disjoint_span_image_1 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (lifted_bilinear_form_nonneg T hE l hj fix)

private theorem pairing_mono {x y x' y' : W.M.F} (hx : GeneralPosition_1 T E x y) (hx' : GeneralPosition_1 T E x' y') : matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x' := by
  cases hx with
  | exists_glued_residue_data l hj => exact residue_form_le_original hE h l hj hx'
  | com_108 =>
    cases hx' with
    | exists_glued_residue_data l hj => rw [matrix_family_pairing_comm, matrix_family_pairing_comm (cutoff_reduction D n η Λ E)]; exact residue_form_le_original hE h l hj .com_108
    | com_108 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | exists_glued_residue_data l hj => rw [matrix_family_pairing_comm, matrix_family_pairing_comm (witt_lift_matrix_condition W E)]; exact residue_form_le_original hE h l hj .top
    | com_108 => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem projective_ideal_of_chart_generators : ∃ h_arg_3910, CompatiblePairingCone (invariant_form_matrix W n E) h_arg_3910 (residue_lift_set D E) (GeneralPosition_1 T E) ∧
    ∀ u : W.M.F, admissible_point u → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W n E) h_arg_3910 u ∧ matrix_family_bilinear_form (invariant_form_matrix W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨adj_100, hermitian_pairing_eq_twice_norm_sq, h_loc_5215, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  refine ⟨filtered_generator_reduction W n B E, ⟨adj_100, residue_lift_pairing_cone hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => pairing_mono hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact the_104 γ hγ
  · cases hx with
    | exists_glued_residue_data l hj => exact ⟨_, measurable_bounded_low l _, rfl⟩
    | com_108 => exact ⟨_, fun _ => fundamental_interval_measurable_bound, rfl⟩
    | top => exact ⟨_, fun _ => measurable_bounded_one, (residue_profile_one hE).symm⟩
  · cases hx with
    | exists_glued_residue_data l hj => exact (T l).square_corner_bounds_of_inseparable _ hj E hE
    | com_108 => exact SquareCornerBounds.exists_root_reflection_matrix _ _
    | top => exact SquareCornerBounds.exists_root_reflection_matrix _ _
  · have := exists_common_orthogonal_point adj_100 ⟨hermitian_pairing_eq_twice_norm_sq.1, hermitian_pairing_eq_twice_norm_sq.2.parameter_condition_of_loc hE.1⟩ ⟨h_loc_5215.1, h_loc_5215.2.parameter_condition_of_loc⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem additive_pairing_cone : AdditivePairingCone (con_100 T E) :=
  let ⟨_, G, _⟩ := projective_ideal_of_chart_generators T hE h
  G.span_domain_additive_cone

theorem polar_and_bounded_of_mem_cone {x : W.M.F} (hx : x ∈ con_100 T E) : mem_polar_cone_1 x ∧ bou_100 E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := projective_ideal_of_chart_generators T hE h
  refine ⟨?_, hx.polynomial_relations_of_system_labels (box_cone_and_is_closed_of_bounded_parameters E).1 fun _ _ hS => hS.exists_base_coordinates_of_galois_stable_line hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.matrix_image_mem hx
  simpa using (G.corner_bounds_of_span hx).preserved_under_nonneg_shift G.adj_100 (G.the_104 _ (G.matrix_image_mem hx)) ((residue_profile_equivariant hγ).preserved_under_nonneg_shift E hE) inv 0

variable (T)
theorem breakpoint_pairing_bound (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    matrix_family_bilinear_form ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * det_scaled_evaluations_eq_smul η else 0 := by
  obtain ⟨_, G, -⟩ := projective_ideal_of_chart_generators T hE h
  rw [G.pairing_eq_of_span (.gen (.exists_glued_residue_data l hj)) (.gen (.exists_glued_residue_data l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with h_loc_15441 | h_loc_15441
    · rw [residue_profile_pairing_eq hE (h.par l l.2) h_loc_15441 hj', min_eq_left h_loc_15441]
    · rw [matrix_family_pairing_comm, residue_profile_pairing_eq hE (h.par l l.2) h_loc_15441 hj, min_eq_right h_loc_15441]
  · exact distinct_residue_profiles_orthogonal hE h.disjoint_span_image_1 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem sum_components_add_cutoff : prime_power_fiber_scaling_finset_sum Finset.univ (fun l => (T l).G n E) ⊞₂ cutoff_reduction D n η Λ E = witt_lift_matrix_condition W E := by
  obtain ⟨_, G, -⟩ := projective_ideal_of_chart_generators T hE h
  refine G.span_left_unique ?_ (.gen .top)
  rw [← sum_scaled_components_add_cutoff (D := D) hE h.disjoint_span_image_1]
  exact .box (Span.prime_power_fiber_scaling_finset_sum fun l _ => .gen (.exists_glued_residue_data l le_rfl)) (.gen .com_108)

theorem window_profile_sum_identity (a : Λ × Fin n → ℝ≥0) : SquareCornerBounds (invariant_form_matrix W n E) (reduction_of_interval_quotients T a E)
    (residue_profile_mem D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • window_indicator η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := projective_ideal_of_chart_generators T hE h
  have := G.corner_bounds_of_span (residue_profile_linear_combination T E a)
  simp only [← residue_profile_smul hE (measurable_bounded_low _ _)] at this
  rw [sum_residue_profile hE _ (γ := fun q : Λ × Fin n => a q • nonnegative_scale_weight η q.1 (q.2 + 1)) fun q i =>
    (measurable_bounded_low _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, nonnegative_scale_weight, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem weight_bound_of_coeff_filtration (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ con_100 T E :=
  (additive_pairing_cone T hE h).smul _ _ (scaled_lift_mem_polar_and_bounded T E q.1 q.2.2)
theorem weierstrass_operator_add (a b : Λ × Fin n → ℝ≥0) : reduction_of_interval_quotients T (a + b) E = reduction_of_interval_quotients T a E ⊞₂ reduction_of_interval_quotients T b E := by
  rw [reduction_of_interval_quotients, reduction_of_interval_quotients, reduction_of_interval_quotients,
    ← (additive_pairing_cone T hE h).pair_finset_sum (fun q _ => weight_bound_of_coeff_filtration T hE h a q) fun q _ => weight_bound_of_coeff_filtration T hE h b q]
  exact finset_sum_character_congr_1 fun q _ => (smul_add_smul_same _ _ _).symm
theorem eval_single_eq_coordinate {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    reduction_of_interval_quotients T a E = a q • (T q.1).G (q.2 + 1) E :=
  (additive_pairing_cone T hE h).sum_character_eq_single (Finset.mem_univ q) (weight_bound_of_coeff_filtration T hE h a q) fun q' _ e => by
    rw [ha q' e, MetricCone.nnreal_zero_smul]
theorem bilinear_form_eq_sum_pairings {z : W.M.F} (hz : z ∈ con_100 T E) (a : Λ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form z (reduction_of_interval_quotients T a E) = ∑ l, ∑ j, a (l, j) * matrix_family_bilinear_form z ((T l).G (j + 1) E) := by
  rw [reduction_of_interval_quotients, (additive_pairing_cone T hE h).sum_bilinear_form_le hz fun q _ => weight_bound_of_coeff_filtration T hE h a q, Fintype.sum_prod_type]
  simp only [matrix_family_bilinear_form_smul_right]
theorem window_pairing_eq_sum_min (a b : Λ × Fin n → ℝ≥0) : matrix_family_bilinear_form (reduction_of_interval_quotients T a E) (reduction_of_interval_quotients T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η := by
  rw [matrix_family_pairing_comm, bilinear_form_eq_sum_pairings T hE h (convex_combination_mem_unit_interval T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matrix_family_pairing_comm, bilinear_form_eq_sum_pairings T hE h (scaled_lift_mem_polar_and_bounded T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [breakpoint_pairing_bound T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [breakpoint_pairing_bound T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem valuation_pairing_eq_weighted_sum (a : Λ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (reduction_of_interval_quotients T a E) (witt_lift_matrix_condition W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * det_scaled_evaluations_eq_smul η := by
  rw [matrix_family_pairing_comm, bilinear_form_eq_sum_pairings T hE h (smul_differential_mem_top T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).pairing_eq_index_mul _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem interval_reduction_equivariant (a : Λ × Fin n → ℝ≥0) : EquivariantFiltrationAssignment (reduction_of_interval_quotients T a) where
  eqv g E hE := by
    rw [reduction_of_interval_quotients, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun q _ => by rw [smul_comm, ((T q.1).equivariant_filtration_of_le _ q.2.2).eqv g E hE]
  preserved_under_nonneg_shift E hE := (polar_and_bounded_of_mem_cone hE h (convex_combination_mem_unit_interval T E a)).1

omit [W.IsDense] hE h
theorem valuation_witness_zero (E : characteristic_locus → ZMod (p ^ n)) : reduction_of_interval_quotients T 0 E = 0 := finset_sum_character_eq_zero fun _ _ => MetricCone.nnreal_zero_smul _
theorem valuation_witness_smul (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) : reduction_of_interval_quotients T (t • a) E = t • reduction_of_interval_quotients T a E := by
  rw [reduction_of_interval_quotients, reduction_of_interval_quotients, smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun q _ => mul_smul _ _ _
theorem interval_reduction_scale (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) :
    reduction_of_interval_quotients T a (fun ω => β * E ω) = reduction_of_interval_quotients T a E :=
  finset_sum_character_congr_1 fun q _ => by rw [(T q.1).unit_mul_invariant _ q.2.2 β E hE]
theorem interval_reduction_congr (a : Λ × Fin n → ℝ≥0) {E E' : characteristic_locus → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    reduction_of_interval_quotients T a E = reduction_of_interval_quotients T a E' :=
  finset_sum_character_congr_1 fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul]
    · rw [(T q.1).congr_mod_prime_pow _ q.2.2 E E' (e q.1 q.2 h0)]

end Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
