module

public import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (preserved_under_nonneg_shift)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (bilinear_form_eq_zero_of_polar_1 prime_condition_of_surjective finset_sum_character_congr_1 sum_character_const)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev reduce_coordinates (i : ℕ) (E : σ → characteristic_locus → ZMod (p ^ n)) : characteristic_locus → σ → ZMod (p ^ i) := fun ω α => dist_le_of_rare_residue_error p i (E α ω)

abbrev upper_digits (i : ℕ) (E : σ → characteristic_locus → ZMod (p ^ n)) : characteristic_locus → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => admissible_ray_of_local_bounds p a.1.2 (E a.1.1 ω)

structure InvariantIndicatorCone (D : CommonMeasureFamily W) (E : σ → characteristic_locus → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : AdditivePairingCone 𝒦
  indicator_transform_at_six : ∀ {γ}, measurable_bounded_on_fundamental_interval p γ → ∀ α, ∀ i < n, D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ E α) ∈ 𝒦
  preserved_under_nonneg_shift : ∀ x ∈ 𝒦, mem_polar_cone_1 x
  fix : ∀ x ∈ 𝒦, bou_100 (fun ω α => E α ω) x
  differential_height_data_of_coordinates_2 : ∀ {Δ : Type} (Z : characteristic_locus → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → admissible_ray_of_local_bounds p i (E α ω) = admissible_ray_of_local_bounds p i (E α ω')) → witt_lift_matrix_condition W Z ∈ 𝒦

namespace InvariantIndicatorCone

variable {D : CommonMeasureFamily W} {E : σ → characteristic_locus → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : InvariantIndicatorCone D E 𝒦)

include h

omit [Fintype σ] in
theorem dist_le_of_rare_residue_error (α : σ) {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ E α) ∈ 𝒦 := by
  refine h.differential_height_data_of_coordinates_2 _ (fun β k => β = α ∧ k < i) fun ω ω' => ?_
  rw [Function.comp_apply, Function.comp_apply, admissible_ray_congr hi]
  exact ⟨fun hd => by rintro β k - ⟨rfl, hk⟩; exact hd k hk, fun hd k hk => hd α k (hk.trans_le hi) ⟨rfl, hk⟩⟩

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (reduce_coordinates i E) ∈ 𝒦 := by
  refine h.differential_height_data_of_coordinates_2 _ (fun _ k => k < i) fun ω ω' => ?_
  simp only [reduce_coordinates, funext_iff, admissible_ray_congr hi]
  exact ⟨fun hd β k _ hk => hd β k hk, fun hd β k hk => hd β k (hk.trans_le hi) hk⟩

omit [Fintype σ] in
theorem high (i : ℕ) : witt_lift_matrix_condition W (upper_digits i E) ∈ 𝒦 := by
  refine h.differential_height_data_of_coordinates_2 _ (fun _ k => i ≤ k) fun ω ω' => ?_
  simp only [upper_digits, funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]

omit [Fintype σ] in
theorem hermitian_pairing_eq_twice_norm_sq (α : σ) : invariant_form_matrix W n (E α) ∈ 𝒦 := by
  exact h.flat.finset_sum_mem_cone fun i hi => h.dist_le_of_rare_residue_error α (Finset.mem_range.1 hi).le

theorem eval_auxiliary_family : observable_family_value W n E ∈ 𝒦 := by
  exact h.flat.finset_sum_mem_cone fun α _ => h.hermitian_pairing_eq_twice_norm_sq α

omit [Fintype σ] in
theorem residue_profile_mem {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (α : σ) : residue_profile_mem D n γ (E α) ∈ 𝒦 := by
  exact h.flat.finset_sum_mem_cone fun i hi => h.indicator_transform_at_six (hγ i) α i (Finset.mem_range.1 hi)

end InvariantIndicatorCone

variable [W.IsDense] [DecidableEq σ] {E L : σ → characteristic_locus → ZMod (p ^ n)}

theorem exists_common_uniform_family (D : CommonMeasureFamily W) (hE : siegel_uniformization_1 fun ω α => E α ω) : ∃ 𝒦, InvariantIndicatorCone D E 𝒦 := by
  classical
  have hF := siegel_uniformization_digits hE
  obtain ⟨𝒦, exists_chain_preimage, h_loc_19966, hfix, -⟩ := CommonMeasureFamily.flat D hF
  refine ⟨𝒦, exists_chain_preimage, fun hγ α i hi => h_loc_19966 _ (α, ⟨i, hi⟩) hγ, fun x hx => (hfix x hx).1,
    fun x hx => (hfix x hx).2.mono fun ω ω' hw => funext fun q => congrArg (admissible_ray_of_local_bounds p q.2) (congrFun hw q.1),
    fun Z P int_109 => ?_⟩
  rw [valuation_condition_joint_eq_sum hF (Finset.univ.filter fun q : σ × Fin n => P q.1 q.2) fun ω ω' => by
    rw [int_109]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Fin.forall_iff, Function.comp_apply]]
  refine exists_chain_preimage.finset_sum_mem_cone fun q _ => ?_
  rw [← D.one (admissible_ray_of_local_bounds p q.2 ∘ E q.1) ((joint_iff_marginals_and_independence.1 hF).1 q)]
  exact h_loc_19966 1 q PrimeMeasureEstimates_1.measurable_bounded_one

omit [W.IsDense] in
theorem uniformization_reduce_coordinates (hE : siegel_uniformization_1 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : siegel_uniformization_1 (reduce_coordinates i E) := by
  let c := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hf : Function.Surjective (AddMonoidHom.compLeft c.toAddMonoidHom σ) := fun v =>
    ⟨fun α => (ZMod.ringHom_surjective c (v α)).choose,
      funext fun α => (ZMod.ringHom_surjective c (v α)).choose_spec⟩
  convert hE.comp (prime_condition_of_surjective _ hf) using 1
  funext ω α
  exact prime_power_reduction_eq_cast_hom hi (E α ω)

theorem valuation_matrix_eq_sum_1 (hE : siegel_uniformization_1 fun ω α => E α ω) : observable_family_value W n E = prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => witt_lift_matrix_condition W (reduce_coordinates i E) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨𝒦, h⟩ := exists_common_uniform_family D hE
  unfold observable_family_value invariant_form_matrix
  rw [h.flat.character_sum_comm (u := fun α i => witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ E α)) fun α _ i hi => h.dist_le_of_rare_residue_error α (Finset.mem_range.1 hi).le]
  exact finset_sum_character_congr_1 fun i hi => (valuation_condition_joint_eq_sum (e := fun α => dist_le_of_rare_residue_error p i ∘ E α) (uniformization_reduce_coordinates hE (Finset.mem_range.1 hi).le)
    Finset.univ fun ω ω' => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem residue_family_compatible_2.reduced_coordinate_matrix_eq (h : residue_family_compatible_2 E L) {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (reduce_coordinates i L) = witt_lift_matrix_condition W (reduce_coordinates i E) := by
  exact valuation_matrix_eq_of_same_fibers (fun ω ω' hw => funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw => funext ((h i hi ω ω').2 (congrFun hw))

theorem residue_family_compatible_2.eval_auxiliary_family (h : residue_family_compatible_2 E L) (hE : siegel_uniformization_1 fun ω α => E α ω) : observable_family_value W n L = observable_family_value W n E := by
  rw [valuation_matrix_eq_sum_1 (h.eventually_norm_sub_fderiv_le_second_variable hE), valuation_matrix_eq_sum_1 hE]
  exact finset_sum_character_congr_1 fun i hi => h.reduced_coordinate_matrix_eq (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indep_reduced_upper_digits (hE : siegel_uniformization_1 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (reduce_coordinates i E) (upper_digits i E) := by
  exact indep_coordinate_of_not_mem (siegel_uniformization_digits hE) (fun q : σ × Fin n => (q.2 : ℕ) < i)
    (fun ω ω' hd => funext fun α => (admissible_ray_congr hi _ _).2 fun k hk => hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd => funext fun a => hd a.1 (not_lt.2 a.2)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem valuation_matrix_of_digit_reconstruction {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (exi_114 (reduce_coordinates i E) (upper_digits i E)) = witt_lift_matrix_condition W fun ω α => E α ω := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' hw => Prod.ext (funext fun α => congrArg (dist_le_of_rare_residue_error p i) (congrFun hw α))
    (funext fun a => congrArg (admissible_ray_of_local_bounds p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw => funext fun α => ?_
  have h2 := (admissible_ray_congr le_rfl (E α ω) (E α ω')).2 fun k hk => by
    by_cases hki : k < i
    · exact (admissible_ray_congr hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
    · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
  rwa [residue_comp_self, residue_comp_self] at h2

private theorem uniform_polynomial_of_admissible (B : FilteredNilpotentGenerators) {q : W.M.F} (hq : admissible_point q) : B.uniform_polynomial_criterion W q :=
  supported_on_variables.exists_common_exceptional_integer (I := ∅) (fun g _ _ _ => by rw [hq B.g⁻¹, hq g]) (Finset.disjoint_empty_right _)

omit [W.IsDense] in
private theorem evaluation_condition_smul_2 {B : FilteredNilpotentGenerators} {y : W.M.F} (hy : B.power_series_evaluation_condition y) (c : ℝ≥0) : B.power_series_evaluation_condition (c • y) := by
  show supported_on_variables B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd => by rw [smul_comm, hy g I' hr hd]

omit [W.IsDense] in
private theorem bilinear_term_le_sum (y : W.M.F) {τ : Type} (s : Finset τ) (u : τ → W.M.F) :
    ∑ j ∈ s, matrix_family_bilinear_form y (u j) ≤ matrix_family_bilinear_form y (prime_power_fiber_scaling_finset_sum s u) := by
  rw [prime_power_fiber_scaling_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons]; linarith [pairing_box_add_of_opposite y (u a) (l.map u |>.foldr (· ⊞₂ ·) 0)]

theorem polar_cone_membership_pair {B : FilteredNilpotentGenerators} {x definable_exists_of_reindexing : W.M.F} (hxc : mem_polar_cone_1 definable_exists_of_reindexing ∧ B.power_series_evaluation_condition definable_exists_of_reindexing) (hx : B.power_series_evaluation_condition x) {ϱ : ℝ≥0}
    (h : x ⊞₂ definable_exists_of_reindexing = ϱ • B.top W) : Mri_100.compatible_ring_filtrations x (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) ∧ mem_polar_cone_1 (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) ∧
      B.power_series_evaluation_condition (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) ∧
      ∀ u, B.power_series_evaluation_condition u → ϱ * matrix_family_bilinear_form u (B.top W) ≤ matrix_family_bilinear_form u x + matrix_family_bilinear_form u definable_exists_of_reindexing → Mri_100.weighted_witt_matrix_condition x (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) u := by
  have h_loc_6434 : mem_polar_cone_1 x := fun q hq => by
    have h1 := pairing_box_add_of_opposite q x definable_exists_of_reindexing
    rw [h, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm q x, matrix_family_pairing_comm q definable_exists_of_reindexing, bilinear_form_eq_zero_of_polar_1 hxc.1 hxc.2 (uniform_polynomial_of_admissible B hq), matrix_family_pairing_comm q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((FilteredNilpotentGenerators.preserved_under_nonneg_shift B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | h_loc_1054
  · rw [MetricCone.nnreal_zero_smul] at h
    rw [MetricCone.nnreal_zero_smul, box_zero_eq_top]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu => (Mri_100.compatible_ring_filtrations.weighted_condition_iff_elimination h).2 ?_⟩
    have h1 := pairing_box_add_of_opposite u x definable_exists_of_reindexing
    rw [h, bilinear_form_zero_right] at h1
    show matrix_family_bilinear_form u x + matrix_family_bilinear_form u definable_exists_of_reindexing = 0
    simp only [NNReal.coe_zero, zero_mul] at hu
    linarith
  have hlo_120 : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := fun y => by rw [smul_smul, mul_inv_cancel₀ h_loc_1054, one_smul]
  have h1 : ϱ⁻¹ • x ⊞₂ ϱ⁻¹ • definable_exists_of_reindexing = B.top W := by rw [← smul_metric_cone_box, h, smul_smul, inv_mul_cancel₀ h_loc_1054, one_smul]
  obtain ⟨h_loc_8599, hN, hon, hk⟩ := power_series_map_of_derivations ⟨h_loc_6434.smul _, evaluation_condition_smul_2 hx _⟩ ⟨hxc.1.smul _, evaluation_condition_smul_2 hxc.2 _⟩ h1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ϱ • (ϱ⁻¹ • definable_exists_of_reindexing ⊞₂ B.exi_106 W) = definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W := by rw [smul_metric_cone_box, hlo_120]
  refine ⟨by simpa only [hlo_120, exists_ad_nilpotent_eigenvector_of_row_pairings] using h_loc_8599.smul ϱ, exists_ad_nilpotent_eigenvector_of_row_pairings ▸ hN.smul ϱ, exists_ad_nilpotent_eigenvector_of_row_pairings ▸ evaluation_condition_smul_2 hon ϱ, fun u hu hle => ?_⟩
  have hk := (hk u hu).2 (by
    rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add]
    calc matrix_family_bilinear_form u (B.top W) = ((ϱ⁻¹ : ℝ≥0) : ℝ) * (ϱ * matrix_family_bilinear_form u (B.top W)) := by
          rw [← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ h_loc_1054, NNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (ϱ⁻¹).coe_nonneg)
  simpa only [hlo_120, exists_ad_nilpotent_eigenvector_of_row_pairings] using h_loc_8599.weighted_matrix_condition_smul_1 hk ϱ

theorem observable_family_polar_bounds (hE : siegel_uniformization_1 fun ω α => E α ω) {B : FilteredNilpotentGenerators} (hB : B.Is fun ω α => E α ω) :
    ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (observable_family_value W n E) h_arg_3910 ∧ (mem_polar_cone_1 (observable_family_value W n E) ∧ B.power_series_evaluation_condition (observable_family_value W n E)) ∧
      (mem_polar_cone_1 h_arg_3910 ∧ B.power_series_evaluation_condition h_arg_3910) ∧ (∀ y, B.uniform_polynomial_criterion W y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y) ∧
      ∀ i < n, ∀ y, bou_100 (fun ω α => admissible_ray_of_local_bounds p i (E α ω)) y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨𝒦, h⟩ := exists_common_uniform_family D hE
  have hon : ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x := fun x hx => ⟨h.preserved_under_nonneg_shift x hx, (h.fix x hx).on hB.ge⟩
  have hm : ∀ i ∈ Finset.range n, witt_lift_matrix_condition W (reduce_coordinates i E) ∈ 𝒦 := fun i hi => h.low (Finset.mem_range.1 hi).le
  have hm' : ∀ i ∈ Finset.range n, witt_lift_matrix_condition W (upper_digits i E) ∈ 𝒦 := fun i _ => h.high i
  have hmm : ∀ i ∈ Finset.range n, witt_lift_matrix_condition W (reduce_coordinates i E) ⊞₂ witt_lift_matrix_condition W (upper_digits i E) ∈ 𝒦 :=
    fun i hi => h.flat.box _ (hm i hi) _ (hm' i hi)
  have hT : ∀ i ≤ n, B.top W = witt_lift_matrix_condition W (exi_114 (reduce_coordinates i E) (upper_digits i E)) := fun i hi => by rw [hB.top, valuation_matrix_of_digit_reconstruction hi]
  have hsum : observable_family_value W n E ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range n) (fun i => witt_lift_matrix_condition W (upper_digits i E)) = (n : ℝ≥0) • B.top W := by
    rw [valuation_matrix_eq_sum_1 hE, show (n : ℝ≥0) = ((Finset.range n).card : ℝ≥0) by simp, ← sum_character_const,
      finset_sum_character_congr_1 fun i hi => (hT i (Finset.mem_range.1 hi).le).trans (independent_sum_and_orthogonality (indep_reduced_upper_digits hE (Finset.mem_range.1 hi).le)).1]
    refine h.flat.ext (h.flat.box _ (h.flat.finset_sum_mem_cone hm) _ (h.flat.finset_sum_mem_cone hm')) (h.flat.finset_sum_mem_cone hmm) fun z hz => ?_
    rw [h.flat.add _ (h.flat.finset_sum_mem_cone hm) _ (h.flat.finset_sum_mem_cone hm') _ hz, h.flat.sum_bilinear_form_le hz hm, h.flat.sum_bilinear_form_le hz hm',
      h.flat.sum_bilinear_form_le hz hmm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h.flat.add _ (hm i hi) _ (hm' i hi) _ hz).symm
  have hx := hon _ h.eval_auxiliary_family
  obtain ⟨h_loc_8599, hN, h_mem_1067, hk⟩ := polar_cone_membership_pair (hon _ (h.flat.finset_sum_mem_cone hm')) hx.2 hsum
  refine ⟨_, h_loc_8599, hx, ⟨hN, h_mem_1067⟩, fun y hy => (h_loc_8599.filtration_split_iff y).2 ?_, fun i hi y hy => ?_⟩
  · rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y, bilinear_form_eq_zero_of_polar_1 hx.1 hx.2 hy, bilinear_form_eq_zero_of_polar_1 hN h_mem_1067 hy, add_zero]
  have h_loc_18099 : bou_100 (fun ω α => E α ω) y := hy.mono fun ω ω' hw => funext fun α => congrArg (admissible_ray_of_local_bounds p i) (congrFun hw α)
  refine hk y (h_loc_18099.on hB.ge) ?_
  have key : ∀ j ∈ Finset.range n, matrix_family_bilinear_form y (B.top W) = matrix_family_bilinear_form y (witt_lift_matrix_condition W (reduce_coordinates j E)) + matrix_family_bilinear_form y (witt_lift_matrix_condition W (upper_digits j E)) := by
    intro j hj
    have hjn := (Finset.mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · have hl : bou_100 (reduce_coordinates j E) y := hy.mono fun ω ω' hw => funext fun α =>
        (admissible_ray_congr hjn _ _).1 (congrFun hw α) i hij
      obtain ⟨e1, e2⟩ := bilinear_pair_of_indep (indep_reduced_upper_digits hE hjn) hl
      rw [hT j hjn, e1, e2, add_zero]
    · have hh : bou_100 (upper_digits j E) y := hy.mono fun ω ω' hw => funext fun α => congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩
      obtain ⟨e1, e2⟩ := bilinear_pair_of_indep (indep_reduced_upper_digits hE hjn).symm hh
      rw [hT j hjn, valuation_matrix_eq_of_same_fibers (Z' := exi_114 (upper_digits j E) (reduce_coordinates j E)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw)
        (congrArg Prod.fst hw)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)), e1, e2, zero_add]
  have hs := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [valuation_matrix_eq_sum_1 hE, NNReal.coe_natCast, hs]
  linarith [bilinear_term_le_sum y (Finset.range n) fun j => witt_lift_matrix_condition W (reduce_coordinates j E), bilinear_term_le_sum y (Finset.range n) fun j => witt_lift_matrix_condition W (upper_digits j E)]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
