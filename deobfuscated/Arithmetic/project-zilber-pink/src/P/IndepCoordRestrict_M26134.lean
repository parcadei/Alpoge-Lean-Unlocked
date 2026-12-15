module
public import P.ContinuousDepthEstimate_M50351
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

section MatrixNormScaling
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : characteristic_locus → Γ} {matrix_pair_compatible_1 : characteristic_locus → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem indep_coord_restrict {T : characteristic_locus → Fin N → Γ} (hT : siegel_uniformization_1 T) (k : Fin N) :
    Indep (fun ω => T ω k) (fun ω (j : {j : Fin N // j ≠ k}) => T ω j) :=
  ((uniform_pair_iff (E := fun ω => T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) => T ω j)).1
    (siegel_uniformization_comp_equiv hT (Equiv.piSplitAt k fun _ => Γ))).2.2

theorem uniform_add_independent_left (hYW : siegel_uniformization_1 (exi_114 Y matrix_pair_compatible_1)) :
    siegel_uniformization_1 (fun ω j => Y ω + matrix_pair_compatible_1 ω j) ∧ Indep (fun ω j => Y ω + matrix_pair_compatible_1 ω j) Y := by
  obtain ⟨-, hW, hi⟩ := uniform_pair_iff.1 hYW
  exact Indep.finite_polynomial_system_estimate hW hi.symm fun y => Equiv.addLeft fun _ => y

theorem uniform_add_independent_right (hYW : siegel_uniformization_1 (exi_114 Y matrix_pair_compatible_1)) (k : Fin N) :
    siegel_uniformization_1 (fun ω => Y ω + matrix_pair_compatible_1 ω k) ∧ Indep (fun ω => Y ω + matrix_pair_compatible_1 ω k) matrix_pair_compatible_1 := by
  obtain ⟨hY, -, hi⟩ := uniform_pair_iff.1 hYW
  exact Indep.finite_polynomial_system_estimate hY hi fun w => Equiv.addRight (w k)

end MatrixNormScaling

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (η : scalar_extension_condition_1 p W.M) (s : OnePoint (padic_matrix_set_transform p))

theorem independent_trace_pairing_bound {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : characteristic_locus → Γ'} {Y : characteristic_locus → Γ}
    {matrix_pair_compatible_1 : characteristic_locus → Fin N → Γ} (hYW : siegel_uniformization_1 (exi_114 Y matrix_pair_compatible_1)) (h_loc_11844 : Indep L (exi_114 Y matrix_pair_compatible_1)) {z : W.M.F} (hz : mem_polar_cone_1 z)
    (h_mem_2075 : bou_100 L z) {e : (characteristic_locus → Γ) → W.M.F} (he : EquivariantFiltrationAssignment e) (c : ℝ≥0) (σ : Fin N → residue_coordinate_space)
    (h_loc_13210 : ∀ j, prime_power_lift_condition_reindex (σ j) L = L) (h_loc_23827 : ∀ j, prime_power_lift_condition_reindex (σ j) Y = fun ω => Y ω + matrix_pair_compatible_1 ω j)
    (h_loc_1997 : ∀ j s', σ j • η.exi_113 s' = η.exi_113 s') :
    TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η - c * matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (e Y) - isi_100 (e Y) * dist η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • witt_lift_matrix_condition W matrix_pair_compatible_1)) / √(N : ℝ) ≤
      TranscendentalParameter.estimate_of_single_depth_weight s z η := by
  classical
  obtain ⟨hY, hW, h_arg_5575⟩ := uniform_pair_iff.1 hYW
  have h_loc_7266 : Loc Y := hY.1
  have h_loc_1460 : Loc matrix_pair_compatible_1 := hW.1
  have hT : siegel_uniformization_1 (fun ω j => Y ω + matrix_pair_compatible_1 ω j) := (uniform_add_independent_left hYW).1
  have h_loc_18882 : ∀ k : Fin N, Indep (fun ω => Y ω + matrix_pair_compatible_1 ω k) Y := fun k =>
    (uniform_add_independent_left hYW).2.mono (fun ω ω' h => congrFun h k) (random_variable_relation_refl Y)
  have h_loc_19196 : ∀ k : Fin N, Indep (fun ω => Y ω + matrix_pair_compatible_1 ω k) matrix_pair_compatible_1 := fun k => (uniform_add_independent_right hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω => Y ω + matrix_pair_compatible_1 ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + matrix_pair_compatible_1 ω j.1) := fun k h =>
    (indep_coord_restrict hT ⟨k, h⟩).mono (random_variable_relation_refl _) fun ω ω' h' => funext fun j =>
      congrFun h' ⟨j.1, fun hj => by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have h_loc_24255 : ∀ k : Fin N, observable_relation (fun ω => Y ω + matrix_pair_compatible_1 ω k) (exi_114 Y matrix_pair_compatible_1) := fun k ω ω' h => by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : matrix_pair_compatible_1 ω = matrix_pair_compatible_1 ω' := congrArg Prod.snd h
    show Y ω + matrix_pair_compatible_1 ω k = Y ω' + matrix_pair_compatible_1 ω' k
    rw [h1, h2]
  have h_loc_19962 : ∀ k, σ k • e Y = e (fun ω => Y ω + matrix_pair_compatible_1 ω k) := fun k => by
    rw [he.eqv (σ k) Y hY, h_loc_23827 k]
  have h_loc_5217 : ∀ k, mem_polar_cone_1 (σ k • e Y) := fun k => by
    rw [h_loc_19962 k]; exact he.preserved_under_nonneg_shift _ (uniform_add_independent_right hYW k).1
  have h_loc_16618 : ∀ k, bou_100 (fun ω => Y ω + matrix_pair_compatible_1 ω k) (σ k • e Y) := fun k => by
    have h := (he.eqv.exists_base_coordinates_of_galois_stable_line hY).smul (σ k)
    rwa [h_loc_23827 k] at h
  have h_loc_15473 : ∀ k, isi_100 (σ k • e Y) = isi_100 (e Y) := fun k => by
    have h := bilinear_form_smul_invariant_1 (σ k) (e Y) (e Y)
    rw [MetricCone.pairing_self_eq_norm_sq, MetricCone.pairing_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _) two_ne_zero).1 h
  have h_loc_2428 : ∀ k, matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 Y matrix_pair_compatible_1)) (σ k • e Y) = matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (e Y) := fun k => by
    have hc : witt_lift_matrix_condition W (exi_114 Y matrix_pair_compatible_1) = witt_lift_matrix_condition W (exi_114 (fun ω => Y ω + matrix_pair_compatible_1 ω k) matrix_pair_compatible_1) := by
      refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · have h1 : Y ω + matrix_pair_compatible_1 ω k = Y ω' + matrix_pair_compatible_1 ω' k := congrArg Prod.fst h
        have h2 : matrix_pair_compatible_1 ω = matrix_pair_compatible_1 ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : matrix_pair_compatible_1 ω = matrix_pair_compatible_1 ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + matrix_pair_compatible_1 ω k = Y ω' + matrix_pair_compatible_1 ω' k by rw [h1, h2]) h2
    rw [hc, MetricCone.matrix_family_pairing_comm, (bilinear_pair_of_indep (W := W) (h_loc_19196 k) (h_loc_16618 k)).1, ← h_loc_23827 k, ← smul_local_observable (σ k) h_loc_7266, bilinear_form_smul_invariant_1,
      MetricCone.matrix_family_pairing_comm]
  have h_loc_15825 : ∀ (a : ℝ≥0) {y : W.M.F}, mem_polar_cone_1 y → mem_polar_cone_1 (a • y) := fun a y hy q hq => by
    rw [MetricCone.bilinear_form_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have h_le_4111 : mem_polar_cone_1 (0 : W.M.F) := fun q _ => by rw [MetricCone.bilinear_form_zero_left]
  have h_loc_22815 : ∀ {Δ : Type} (Z : characteristic_locus → Δ), bou_100 Z (0 : W.M.F) := fun Z g _ => pri_109 g
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k => if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h => by simp [h]⟩
  have key : ∀ k, k ≤ N →
      bou_100 (exi_114 Y matrix_pair_compatible_1) (MetricCone.large_parameter_bound_add e' k) ∧
      bou_100 (fun ω (j : {j : Fin N // (j : ℕ) < k}) => Y ω + matrix_pair_compatible_1 ω j.1) (MetricCone.large_parameter_bound_add e' k) ∧
      isi_100 (MetricCone.large_parameter_bound_add e' k) ^ 2 = k * isi_100 (e Y) ^ 2 ∧
      matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 Y matrix_pair_compatible_1)) (MetricCone.large_parameter_bound_add e' k) = k * matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (e Y) ∧
      MetricCone.large_parameter_bound_add (fun i => z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ MetricCone.large_parameter_bound_add e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [MetricCone.large_parameter_bound_add, Nat.cast_zero, zero_mul, MetricCone.prime_local_map_zero, MetricCone.bilinear_form_zero_right, MetricCone.nnreal_zero_smul,
        MetricCone.box_zero_eq_top]
      exact ⟨h_loc_22815 _, h_loc_22815 _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := ih h.le
      have h_le_7055 : e' k = σ ⟨k, h⟩ • e Y := lie_bracket_eq_zero_of_ne k h
      have h_loc_8237 : bou_100 (exi_114 Y matrix_pair_compatible_1) (e' k) := h_le_7055 ▸ (h_loc_16618 _).mono (h_loc_24255 _)
      show bou_100 (exi_114 Y matrix_pair_compatible_1) (MetricCone.large_parameter_bound_add e' k ⊞₂ e' k) ∧
        bou_100 (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) => Y ω + matrix_pair_compatible_1 ω j.1) (MetricCone.large_parameter_bound_add e' k ⊞₂ e' k) ∧
        isi_100 (MetricCone.large_parameter_bound_add e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * isi_100 (e Y) ^ 2 ∧
        matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 Y matrix_pair_compatible_1)) (MetricCone.large_parameter_bound_add e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (e Y) ∧
        MetricCone.large_parameter_bound_add (fun i => z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (MetricCone.large_parameter_bound_add e' k ⊞₂ e' k)
      refine ⟨(box_cone_and_is_closed_of_bounded_parameters _).1.box _ ist_101 _ h_loc_8237, ?_, ?_, ?_, ?_⟩
      · refine (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (ite_101.mono fun ω ω' h' => funext fun j => ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [h_le_7055]
          exact (h_loc_16618 _).mono fun ω ω' h' => congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
      · have h0 : matrix_family_bilinear_form (MetricCone.large_parameter_bound_add e' k) (e' k) = 0 := by
          rw [MetricCone.matrix_family_pairing_comm, h_le_7055]
          exact bilinear_form_eq_zero_of_indep (hU k h) (h_loc_5217 _) (h_loc_16618 _) ite_101
        rw [MetricCone.norm_add_sq_1, ite_102, h0, h_le_7055, h_loc_15473]
        push_cast; ring
      · rw [bilinear_form_add (W := W) hYW ist_101 h_loc_8237, fou_104, h_le_7055, h_loc_2428]
        push_cast; ring
      · have hb := MetricCone.smul_add_smul_same (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : mem_polar_cone_1 ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact h_loc_15825 _ hz
        have hp := (polar_cone_of_indep h_loc_11844 (h_loc_15825 k hz) hz hN2 ((box_cone_and_is_closed_of_bounded_parameters L).1.smul _ _ h_mem_2075) h_mem_2075 ist_101 h_loc_8237).2.2
        rw [iterate_five_apply, hp, hb]
        push_cast; rfl
  obtain ⟨h_finite_53, -, hSn, h_loc_22687, hbx⟩ := key N le_rfl
  have lie_103 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have log_size_le : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : inductive_mean (fun k => z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N := by
    rw [MetricCone.inductive_mean_eq_scaled_sum, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, MetricCone.smul_metric_cone_box, smul_smul, inv_mul_cancel₀ lie_103, one_smul]
  have hcon : TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) η := by
    rw [← hm]
    have hK : admissible_measure_set {w : W.M.F | TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s w η} := by
      intro a ha b hb t ht
      have ha' : TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s a η := ha
      have hb' : TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s b η := hb
      show TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (exists_iterate_stable_prime_subset a b t) η
      refine le_trans ?_ (TranscendentalParameter.depth_weight_measure_condition η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine inductive_mean_pair_mem hK (N - 1) fun i hi => ?_
    have hi' : i < N := by omega
    show TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e Y) η ≤ TranscendentalParameter.estimate_of_single_depth_weight s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [smul_box_add, h_mem_2075 _ (h_loc_13210 _), lie_bracket_eq_zero_of_ne i hi']
    rw [hx, single_depth_estimate_smul η s (h_loc_1997 _)]
  have h_loc_9951 : bou_100 (exi_114 Y matrix_pair_compatible_1) ((N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) := (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ h_finite_53
  have h_le_891 : bou_100 (exi_114 Y matrix_pair_compatible_1) (witt_lift_matrix_condition W matrix_pair_compatible_1) := (bounded_parameter_set_of_loc h_loc_1460).mono (coordinate_pair_relation Y matrix_pair_compatible_1)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) z = isi_100 (e Y) / √(N : ℝ) := by
    have h1 := (indep_dist_and_assoc h_loc_11844 hz h_mem_2075 h_loc_9951 (h_loc_22815 _)).1
    rw [MetricCone.box_zero_eq_top] at h1
    rw [h1]
    show isi_100 ((N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) = _
    have hs : isi_100 (MetricCone.large_parameter_bound_add e' N) = √(N : ℝ) * isi_100 (e Y) := by
      rw [← Real.sqrt_sq (MetricCone.matrix_norm_nonneg (MetricCone.large_parameter_bound_add e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (MetricCone.matrix_norm_nonneg _)]
    have h_loc_5812 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 => log_size_le (by rw [← h_loc_5812, h0, zero_mul])
    rw [MetricCone.gauss_valuation_smul, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at h_loc_5812 hr0 ⊢
    rw [← h_loc_5812]
    field_simp
  have h_ne_zero_699 : matrix_family_bilinear_form z (witt_lift_matrix_condition W matrix_pair_compatible_1) = 0 := bilinear_form_eq_zero_of_indep h_loc_11844 hz h_mem_2075 h_le_891
  have h_loc_9846 : matrix_family_bilinear_form (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) (witt_lift_matrix_condition W matrix_pair_compatible_1) = matrix_family_bilinear_form ((N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) (witt_lift_matrix_condition W matrix_pair_compatible_1) := by
    have hp := (polar_cone_of_indep h_loc_11844 hz h_le_4111 (by rwa [MetricCone.box_zero_eq_top]) h_mem_2075 (h_loc_22815 _) h_loc_9951 h_le_891).2.1
    rwa [MetricCone.zero_box_add_1, MetricCone.bilinear_form_zero_right, zero_add] at hp
  have h_le_4406 : 0 ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (MetricCone.large_parameter_bound_add e' N) := by
    refine le_trans (le_of_eq ?_) (MetricCone.sum_pairing_le_pairing_sum (witt_lift_matrix_condition W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [lie_bracket_eq_zero_of_ne i hi', MetricCone.matrix_family_pairing_comm]
    exact bilinear_form_eq_zero_of_indep (h_loc_18882 _) (h_loc_5217 _) (h_loc_16618 _) (bounded_parameter_set_of_loc h_loc_7266)
  have h_loc_21451 : matrix_family_bilinear_form ((N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) (witt_lift_matrix_condition W matrix_pair_compatible_1) ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (e Y) := by
    have hb := MetricCone.pairing_box_add_of_opposite ((N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) (witt_lift_matrix_condition W Y) (witt_lift_matrix_condition W matrix_pair_compatible_1)
    rw [← (independent_sum_and_orthogonality (W := W) h_arg_5575).1, MetricCone.matrix_family_pairing_comm _ (witt_lift_matrix_condition W (exi_114 Y matrix_pair_compatible_1)), MetricCone.matrix_family_pairing_comm _ (witt_lift_matrix_condition W Y),
      MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right, h_loc_22687, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ log_size_le] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (MetricCone.large_parameter_bound_add e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) h_le_4406
    linarith
  have hq := TranscendentalParameter.single_depth_weight_lipschitz η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • witt_lift_matrix_condition W matrix_pair_compatible_1)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) z
  rw [TranscendentalParameter.single_depth_eq_pairing, TranscendentalParameter.single_depth_eq_pairing, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right, h_loc_9846, h_ne_zero_699, hdist] at hq
  have hc : (c : ℝ) * matrix_family_bilinear_form ((N : ℝ≥0)⁻¹ • MetricCone.large_parameter_bound_add e' N) (witt_lift_matrix_condition W matrix_pair_compatible_1) ≤ c * matrix_family_bilinear_form (witt_lift_matrix_condition W Y) (e Y) :=
    mul_le_mul_of_nonneg_left h_loc_21451 c.coe_nonneg
  have hr : isi_100 (e Y) / √(N : ℝ) * dist η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • witt_lift_matrix_condition W matrix_pair_compatible_1)) =
      isi_100 (e Y) * dist η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (c • witt_lift_matrix_condition W matrix_pair_compatible_1)) / √(N : ℝ) := by ring
  linarith

end com_125.Cone
