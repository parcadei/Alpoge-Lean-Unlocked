module

public import P.MeasurableBoundedOne_M20343
public import P.PrimePowerFiberScalingFinsetSum_M02210

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (CompatiblePairingCone exists_common_orthogonal_point Span finset_sum_character_eq_zero comparison_iff_forall_uniformizations valuation_le_iff_inv_mul_mem_comap)
export _root_.Ari_102.PrimeLocalAnalysis (smul_finset_sum_character)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Span
export _root_.Ari_102.PrimeLocalAnalysis.Span (prime_power_fiber_scaling_finset_sum)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Span
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPosition_1 (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | exists_glued_residue_data (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPosition_1 T E ((T l).G j E) (residue_profile_mem D n (nonnegative_scale_weight η l j) E)
  | com_108 : GeneralPosition_1 T E (cutoff_reduction D n η Λ E) (cutoff_reduction D n η Λ E)
  | top : GeneralPosition_1 T E (witt_lift_matrix_condition W E) (witt_lift_matrix_condition W E)
def con_100 (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (E : characteristic_locus → ZMod (p ^ n)) : Set W.M.F :=
  {x | ∃ y, Span (GeneralPosition_1 T E) x y}
structure SeparatedPrimeScales (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, HomogeneousEliminationData p η l
  disjoint_span_image_1 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l'

variable (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l) (E : characteristic_locus → ZMod (p ^ n))
theorem scaled_lift_mem_polar_and_bounded (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ con_100 T E := ⟨_, .gen (.exists_glued_residue_data l hj)⟩
theorem smul_differential_mem_top : witt_lift_matrix_condition W E ∈ con_100 T E := ⟨_, .gen .top⟩
theorem residue_profile_linear_combination (a : Λ × Fin n → ℝ≥0) : Span (GeneralPosition_1 T E) (reduction_of_interval_quotients T a E)
    (prime_power_fiber_scaling_finset_sum Finset.univ fun q => a q • residue_profile_mem D n (nonnegative_scale_weight η q.1 (q.2 + 1)) E) :=
  Span.prime_power_fiber_scaling_finset_sum fun q _ => .smul _ (.gen (.exists_glued_residue_data q.1 q.2.isLt))
theorem convex_combination_mem_unit_interval (a : Λ × Fin n → ℝ≥0) : reduction_of_interval_quotients T a E ∈ con_100 T E := ⟨_, residue_profile_linear_combination T E a⟩
variable [W.IsDense] {E} (hE : siegel_uniformization_1 E)
include hE
omit T in
theorem observable_relation_transfer : bou_100 E (cutoff_reduction D n η Λ E) :=
  (residue_profile_equivariant fun _ => fundamental_interval_measurable_bound).eqv.exists_base_coordinates_of_galois_stable_line hE
theorem GeneralPosition_1.exists_base_coordinates_of_galois_stable_line {T : ∀ l : Λ, SubobjectIntervalQuotient D n η l} {x y : W.M.F} (h : GeneralPosition_1 T E x y) : bou_100 E x := by
  cases h
  exacts [((T _).equivariant_filtration_of_le _ ‹_›).eqv.exists_base_coordinates_of_galois_stable_line hE, observable_relation_transfer hE, bounded_parameter_set_of_loc hE.1]
theorem lifted_bilinear_form_nonneg (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : bou_100 E u) :
    0 ≤ matrix_family_bilinear_form ((T l).G j E) u :=
  bilinear_form_nonneg_of_equivariant ((T l).equivariant_filtration_of_le j hj) ((T l).g_mono_of_inseparable_residue_comparison j j le_rfl hj) hE (hu.parameter_condition_of_local hE.1)
theorem scaled_pairing_lower_bound (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * det_scaled_evaluations_eq_smul η ≤ matrix_family_bilinear_form ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := equivariant_filtration_local_estimate ((T l).equivariant_filtration_of_le j hn) (ϱ := 1) (by simpa using (T l).le_smul_of_weight_le j hn) hE.1
    (f := id) hE (((T l).equivariant_filtration_of_le j' hj').eqv.exists_base_coordinates_of_galois_stable_line hE)
    (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 ((T l).g_mono_of_inseparable_residue_comparison j j' hj hj')) E hE)
  simpa [((T l).pairing_eq_index_mul j hn E hE).2] using this
variable {T} (h : SeparatedPrimeScales p η Λ)
include h
private theorem residue_form_le_original (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPosition_1 T E x y) :
    matrix_family_bilinear_form (residue_profile_mem D n (nonnegative_scale_weight η l j) E) y ≤ matrix_family_bilinear_form ((T l).G j E) x := by
  have fix := GeneralPosition_1.exists_base_coordinates_of_galois_stable_line hE hx
  have hl := h.par l l.2
  cases hx with
  | @exists_glued_residue_data l' j' hj' =>
    by_cases e : l = l'
    · subst e
      rcases le_total j j' with h_loc_15441 | h_loc_15441
      · exact (residue_profile_pairing_eq hE hl h_loc_15441 hj').trans_le (scaled_pairing_lower_bound T hE l h_loc_15441 hj')
      · simpa only [matrix_family_pairing_comm] using (residue_profile_pairing_eq hE hl h_loc_15441 hj).trans_le (scaled_pairing_lower_bound T hE l h_loc_15441 hj)
    · exact (distinct_residue_profiles_orthogonal hE h.disjoint_span_image_1 l.2 l'.2 (e <| Subtype.ext ·) hj j').trans_le
        (lifted_bilinear_form_nonneg T hE l hj fix)
  | com_108 => exact (cutoff_pairing_zero hE l.2 hj).trans_le (lifted_bilinear_form_nonneg T hE l hj fix)
  | top => rw [valuation_pairing_eq_scaled_coeff hE hl hj, matrix_family_pairing_comm, ((T l).pairing_eq_index_mul j hj E hE).1]
private theorem pairing_mono {x y x' y' : W.M.F} (hx : GeneralPosition_1 T E x y) (hx' : GeneralPosition_1 T E x' y') :
    matrix_family_bilinear_form y y' ≤ matrix_family_bilinear_form x x' := by
  cases hx with
  | exists_glued_residue_data l hj => exact residue_form_le_original hE h l hj hx'
  | com_108 => cases hx' with
    | exists_glued_residue_data l hj => simpa only [matrix_family_pairing_comm] using residue_form_le_original hE h l hj .com_108
    | _ => exact le_rfl
  | top => cases hx' with
    | exists_glued_residue_data l hj => simpa only [matrix_family_pairing_comm] using residue_form_le_original hE h l hj .top
    | _ => exact le_rfl
variable (T) in
theorem projective_ideal_of_chart_generators : ∃ h_arg_3910, CompatiblePairingCone (invariant_form_matrix W n E) h_arg_3910 (residue_lift_set D E) (GeneralPosition_1 T E) ∧
    ∀ u : W.M.F, admissible_point u → Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W n E) h_arg_3910 u ∧ matrix_family_bilinear_form (invariant_form_matrix W n E) u = 0 := by
  obtain ⟨_, _, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨adj_100, ⟨h_le_6819, modular_invariant_identity⟩, ⟨h_lt_639, h_loc_11509⟩, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  refine ⟨_, ⟨adj_100, residue_lift_pairing_cone hE, fun _ ⟨γ, hγ, e⟩ => e ▸ the_104 γ hγ, fun x y hx => ?_,
    fun x y hx => ?_, fun _ _ _ _ => pairing_mono hE h⟩,
    fun u hu => (exists_common_orthogonal_point adj_100 ⟨h_le_6819, modular_invariant_identity.parameter_condition_of_loc hE.1⟩ ⟨h_lt_639, h_loc_11509.parameter_condition_of_loc⟩ hu).imp_right And.left⟩ <;>
    cases hx
  exacts [⟨_, fun i => measurable_bounded_low _ _ i, rfl⟩, ⟨_, fun _ => fundamental_interval_measurable_bound, rfl⟩,
    ⟨_, fun _ => measurable_bounded_one, (residue_profile_one hE).symm⟩, (T _).square_corner_bounds_of_inseparable _ ‹_› E hE, .exists_root_reflection_matrix _ _, .exists_root_reflection_matrix _ _]
variable (T) in
theorem additive_pairing_cone : AdditivePairingCone (con_100 T E) :=
  let ⟨_, hG, _⟩ := projective_ideal_of_chart_generators T hE h
  hG.span_domain_additive_cone
theorem polar_and_bounded_of_mem_cone {x : W.M.F} (hx : x ∈ con_100 T E) : mem_polar_cone_1 x ∧ bou_100 E x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨_, hG, hk⟩ := projective_ideal_of_chart_generators T hE h
  obtain ⟨γ, hγ, rfl⟩ := hG.matrix_image_mem hy
  refine ⟨?_, hy.polynomial_relations_of_system_labels (box_cone_and_is_closed_of_bounded_parameters E).1 fun _ _ => GeneralPosition_1.exists_base_coordinates_of_galois_stable_line hE⟩
  simpa using SquareCornerBounds.preserved_under_nonneg_shift hG.adj_100 (hG.the_104 _ (hG.matrix_image_mem hy)) (hG.corner_bounds_of_span hy)
    ((residue_profile_equivariant hγ).preserved_under_nonneg_shift E hE) hk 0
variable (T)
theorem breakpoint_pairing_bound (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    matrix_family_bilinear_form ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * det_scaled_evaluations_eq_smul η else 0 := by
  obtain ⟨_, hG, -⟩ := projective_ideal_of_chart_generators T hE h
  have hl := h.par l l.2
  rw [hG.pairing_eq_of_span (.gen (.exists_glued_residue_data l hj)) (.gen (.exists_glued_residue_data l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with h_loc_15441 | h_loc_15441
    · rw [residue_profile_pairing_eq hE hl h_loc_15441 hj', min_eq_left h_loc_15441]
    · rw [matrix_family_pairing_comm, residue_profile_pairing_eq hE hl h_loc_15441 hj, min_eq_right h_loc_15441]
  · exact distinct_residue_profiles_orthogonal hE h.disjoint_span_image_1 l.2 l'.2 (e <| Subtype.ext ·) hj j'
theorem sum_components_add_cutoff :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun l => (T l).G n E) ⊞₂ cutoff_reduction D n η Λ E = witt_lift_matrix_condition W E := by
  obtain ⟨_, hG, -⟩ := projective_ideal_of_chart_generators T hE h
  have s := (Span.prime_power_fiber_scaling_finset_sum (S := GeneralPosition_1 T E) (s := .univ) fun l _ => .gen (.exists_glued_residue_data l le_rfl)).box (.gen .com_108)
  rw [sum_scaled_components_add_cutoff hE h.disjoint_span_image_1] at s
  exact hG.span_left_unique s (.gen .top)
theorem window_profile_sum_identity (a : Λ × Fin n → ℝ≥0) : SquareCornerBounds (invariant_form_matrix W n E) (reduction_of_interval_quotients T a E)
    (residue_profile_mem D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • window_indicator η q.1 else 0) E) := by
  obtain ⟨_, hG, -⟩ := projective_ideal_of_chart_generators T hE h
  convert hG.corner_bounds_of_span (residue_profile_linear_combination T E a) using 1
  rw [finset_sum_character_congr_1 fun q _ => (residue_profile_smul hE (measurable_bounded_low q.1 (q.2 + 1)) (a q)).symm,
    sum_residue_profile (γ := fun q => a q • nonnegative_scale_weight η q.1 (q.2 + 1)) hE _
      fun q i => (measurable_bounded_low _ _ i).smul (a q)]
  congr with i : 1
  simp [Finset.sum_apply, nonnegative_scale_weight, Nat.lt_add_one_iff, smul_ite]
private theorem weight_bound_of_coeff_filtration (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) :
    a q • (T q.1).G (q.2 + 1) E ∈ con_100 T E :=
  ⟨_, .smul _ (.gen (.exists_glued_residue_data q.1 q.2.isLt))⟩
theorem weierstrass_operator_add (a b : Λ × Fin n → ℝ≥0) :
    reduction_of_interval_quotients T (a + b) E = reduction_of_interval_quotients T a E ⊞₂ reduction_of_interval_quotients T b E := by
  simp only [reduction_of_interval_quotients, Pi.add_apply, ← smul_add_smul_same]
  exact (additive_pairing_cone T hE h).pair_finset_sum (fun q _ => weight_bound_of_coeff_filtration T hE h a q) fun q _ => weight_bound_of_coeff_filtration T hE h b q
theorem eval_single_eq_coordinate {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    reduction_of_interval_quotients T a E = a q • (T q.1).G (q.2 + 1) E :=
  (additive_pairing_cone T hE h).sum_character_eq_single (Finset.mem_univ q) (weight_bound_of_coeff_filtration T hE h a q)
    fun q' _ e => by rw [ha q' e, MetricCone.nnreal_zero_smul]
theorem bilinear_form_eq_sum_pairings {z : W.M.F} (hz : z ∈ con_100 T E) (a : Λ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form z (reduction_of_interval_quotients T a E) = ∑ l, ∑ j, a (l, j) * matrix_family_bilinear_form z ((T l).G (j + 1) E) := by
  simp only [reduction_of_interval_quotients, (additive_pairing_cone T hE h).sum_bilinear_form_le hz fun q _ => weight_bound_of_coeff_filtration T hE h a q, matrix_family_bilinear_form_smul_right]
  exact Fintype.sum_prod_type _
private theorem weighted_min_sum_formula (l : Λ) (j' : Fin n) (a : Λ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (reduction_of_interval_quotients T a E) ((T l).G (j' + 1) E) =
      ∑ j : Fin n, (a (l, j) : ℝ) * ((min (j : ℕ) j' + 1 : ℕ) * det_scaled_evaluations_eq_smul η) := by
  rw [matrix_family_pairing_comm, bilinear_form_eq_sum_pairings T hE h (scaled_lift_mem_polar_and_bounded T E l j'.isLt), Finset.sum_eq_single l
    (fun l' _ e => Finset.sum_eq_zero fun j _ => by simp [breakpoint_pairing_bound T hE h l l' _ j.isLt, Ne.symm e])
    (by simp)]
  simp [breakpoint_pairing_bound T hE h l l j'.isLt (Fin.isLt _), min_add_add_right, min_comm]
theorem window_pairing_eq_sum_min (a b : Λ × Fin n → ℝ≥0) : matrix_family_bilinear_form (reduction_of_interval_quotients T a E) (reduction_of_interval_quotients T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * det_scaled_evaluations_eq_smul η := by
  simp only [bilinear_form_eq_sum_pairings T hE h (convex_combination_mem_unit_interval T E a), weighted_min_sum_formula T hE h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem valuation_pairing_eq_weighted_sum (a : Λ × Fin n → ℝ≥0) :
    matrix_family_bilinear_form (reduction_of_interval_quotients T a E) (witt_lift_matrix_condition W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * det_scaled_evaluations_eq_smul η := by
  simp [matrix_family_pairing_comm _ (witt_lift_matrix_condition W E), bilinear_form_eq_sum_pairings T hE h (smul_differential_mem_top T E), ((T _).pairing_eq_index_mul _ (Fin.isLt _) E hE).1,
    mul_assoc]
omit hE in
theorem interval_reduction_equivariant (a : Λ × Fin n → ℝ≥0) : EquivariantFiltrationAssignment (reduction_of_interval_quotients T a) := by
  refine ⟨fun g E' hle_121 => ?_, fun E' hle_121 => (polar_and_bounded_of_mem_cone hle_121 h (convex_combination_mem_unit_interval T E' a)).1⟩
  simp only [reduction_of_interval_quotients, smul_finset_sum_character_1, smul_comm g, ((T _).equivariant_filtration_of_le _ (Fin.isLt _)).eqv g E' hle_121]
omit [W.IsDense] hE h
theorem valuation_witness_zero (E : characteristic_locus → ZMod (p ^ n)) : reduction_of_interval_quotients T 0 E = 0 :=
  finset_sum_character_eq_zero fun _ _ => MetricCone.nnreal_zero_smul _
theorem valuation_witness_smul (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) :
    reduction_of_interval_quotients T (t • a) E = t • reduction_of_interval_quotients T a E :=
  (smul_finset_sum_character _ _ _).trans (finset_sum_character_congr_1 fun q _ => (mul_smul t (a q) _).symm) |>.symm
theorem interval_reduction_scale (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) :
    reduction_of_interval_quotients T a (fun ω => β * E ω) = reduction_of_interval_quotients T a E :=
  finset_sum_character_congr_1 fun q _ => by rw [(T q.1).unit_mul_invariant _ q.2.isLt β E hE]
theorem interval_reduction_congr (a : Λ × Fin n → ℝ≥0) {E E' : characteristic_locus → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    reduction_of_interval_quotients T a E = reduction_of_interval_quotients T a E' :=
  finset_sum_character_congr_1 fun q _ => by
    by_cases hq : a q = 0
    · simp [hq]
    · rw [(T q.1).congr_mod_prime_pow _ q.2.isLt E E' (e q.1 q.2 hq)]
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures
