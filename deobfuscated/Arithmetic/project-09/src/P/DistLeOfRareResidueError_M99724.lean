module

public import P.EventuallyNormSubFderivLeSecondVariabl_M94378

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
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
theorem dist_le_of_rare_residue_error (α : σ) {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (dist_le_of_rare_residue_error p i ∘ E α) ∈ 𝒦 :=
  h.differential_height_data_of_coordinates_2 _ (fun β k => β = α ∧ k < i) fun _ _ => (admissible_ray_congr hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (reduce_coordinates i E) ∈ 𝒦 :=
  h.differential_height_data_of_coordinates_2 _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (admissible_ray_congr hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : witt_lift_matrix_condition W (upper_digits i E) ∈ 𝒦 :=
  h.differential_height_data_of_coordinates_2 _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem hermitian_pairing_eq_twice_norm_sq (α : σ) : invariant_form_matrix W n (E α) ∈ 𝒦 := h.flat.finset_sum_mem_cone fun _ hi => h.dist_le_of_rare_residue_error α (Finset.mem_range.1 hi).le
theorem eval_auxiliary_family : observable_family_value W n E ∈ 𝒦 := h.flat.finset_sum_mem_cone fun α _ => h.hermitian_pairing_eq_twice_norm_sq α
omit [Fintype σ] in
theorem residue_profile_mem {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (α : σ) : residue_profile_mem D n γ (E α) ∈ 𝒦 :=
  h.flat.finset_sum_mem_cone fun i hi => h.indicator_transform_at_six (hγ i) α i (Finset.mem_range.1 hi)
end InvariantIndicatorCone

variable [W.IsDense] [DecidableEq σ] {E L : σ → characteristic_locus → ZMod (p ^ n)}
theorem exists_common_uniform_family (D : CommonMeasureFamily W) (hE : siegel_uniformization_1 fun ω α => E α ω) : ∃ 𝒦, InvariantIndicatorCone D E 𝒦 := by
  classical
  have hd := siegel_uniformization_digits hE
  obtain ⟨𝒦, flat, indicator_transform_at_six, mem, -⟩ := D.flat (E := fun a : σ × Fin n => admissible_ray_of_local_bounds p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => indicator_transform_at_six _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (admissible_ray_of_local_bounds p a.2) (congrFun e a.1), fun Z P int_109 => ?_⟩
  rw [valuation_condition_joint_eq_sum hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (int_109 ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.finset_sum_mem_cone fun a _ => ?_
  rw [← D.one _ ((joint_iff_marginals_and_independence.1 hd).1 a)]
  exact indicator_transform_at_six _ a (measurable_bounded_on_fundamental_interval.const 1)

omit [W.IsDense] in
theorem uniformization_reduce_coordinates (hE : siegel_uniformization_1 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : siegel_uniformization_1 (reduce_coordinates i E) := by
  have := hE.comp (prime_condition_of_surjective ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact prime_power_reduction_eq_cast_hom hi _

theorem valuation_matrix_eq_sum_1 (hE : siegel_uniformization_1 fun ω α => E α ω) : observable_family_value W n E = prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => witt_lift_matrix_condition W (reduce_coordinates i E) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨𝒦, h⟩ := exists_common_uniform_family D hE
  refine (h.flat.character_sum_comm fun α _ i hi => h.dist_le_of_rare_residue_error α (Finset.mem_range.1 hi).le).trans (finset_sum_character_congr_1 fun i hi => ?_)
  exact (valuation_condition_joint_eq_sum (e := fun α => dist_le_of_rare_residue_error p i ∘ E α) (uniformization_reduce_coordinates hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem residue_family_compatible_2.reduced_coordinate_matrix_eq (h : residue_family_compatible_2 E L) {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (reduce_coordinates i L) = witt_lift_matrix_condition W (reduce_coordinates i E) :=
  valuation_matrix_eq_of_same_fibers (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem residue_family_compatible_2.eval_auxiliary_family (h : residue_family_compatible_2 E L) (hE : siegel_uniformization_1 fun ω α => E α ω) : observable_family_value W n L = observable_family_value W n E := by
  rw [valuation_matrix_eq_sum_1 hE, valuation_matrix_eq_sum_1 (h.eventually_norm_sub_fderiv_le_second_variable hE)]
  exact finset_sum_character_congr_1 fun i hi => h.reduced_coordinate_matrix_eq (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indep_reduced_upper_digits (hE : siegel_uniformization_1 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (reduce_coordinates i E) (upper_digits i E) :=
  indep_coordinate_of_not_mem (siegel_uniformization_digits hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (admissible_ray_congr hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem valuation_matrix_of_digit_reconstruction {i : ℕ} (hi : i ≤ n) : witt_lift_matrix_condition W (exi_114 (reduce_coordinates i E) (upper_digits i E)) = witt_lift_matrix_condition W fun ω α => E α ω := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => Prod.ext (funext fun α => congrArg (dist_le_of_rare_residue_error p i) (congrFun e α))
    (funext fun a => congrArg (admissible_ray_of_local_bounds p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (residue_digits_bijective n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (admissible_ray_congr hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem polar_cone_membership_pair {B : FilteredNilpotentGenerators} {x definable_exists_of_reindexing : W.M.F} (hxc : mem_polar_cone_1 definable_exists_of_reindexing ∧ B.power_series_evaluation_condition definable_exists_of_reindexing) (hx : B.power_series_evaluation_condition x) {ϱ : ℝ≥0}
    (h : x ⊞₂ definable_exists_of_reindexing = ϱ • B.top W) : Mri_100.compatible_ring_filtrations x (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) ∧ mem_polar_cone_1 (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) ∧
      B.power_series_evaluation_condition (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) ∧
      ∀ u, B.power_series_evaluation_condition u → ϱ * matrix_family_bilinear_form u (B.top W) ≤ matrix_family_bilinear_form u x + matrix_family_bilinear_form u definable_exists_of_reindexing → Mri_100.weighted_witt_matrix_condition x (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) u := by
  have adj_100 : ϱ • B.exi_106 W ⊞₂ ϱ • B.top W = 0 := compatible_pair_smul_1 ((binary_sum_comm _ _).trans B.adj_100) ϱ
  have par : ∀ u : W.M.F, B.power_series_evaluation_condition u → MetricCone.HomogeneousEliminationData (ϱ • B.exi_106 W) (ϱ • B.top W) u := fun u hu =>
    (MetricCone.HomogeneousEliminationData.symm ((B.adj_100.filtration_split_iff u).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series hu))).bilinear_rat_smul_left ϱ
  have compatible_pair_of_eval_ne_zero : Mri_100.compatible_ring_filtrations x (definable_exists_of_reindexing ⊞₂ ϱ • B.exi_106 W) := by
    rw [Mri_100.compatible_ring_filtrations, ← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 (par x hx) (par definable_exists_of_reindexing hxc.2), h, binary_sum_comm]
    exact adj_100
  refine ⟨compatible_pair_of_eval_ne_zero, (polar_cone_add_smul_pair B.adj_100 ⟨B.preserved_under_nonneg_shift.1, B.power_series_evaluation_conditions.1.parameter_condition_of_loc⟩ ⟨B.preserved_under_nonneg_shift.2, B.power_series_evaluation_conditions.2.parameter_condition_of_loc⟩ hxc.1
    (FilteredNilpotentGenerators.weighted_condition_of_power_series hxc.2) ϱ).2, (box_cone_and_is_closed B).1.box _ hxc.2 _ ((box_cone_and_is_closed B).1.smul _ _ B.power_series_evaluation_conditions.2), fun u hu e => ?_⟩
  have h₁ := pairing_box_add_of_opposite u x definable_exists_of_reindexing
  have h₂ : matrix_family_bilinear_form u (ϱ • B.exi_106 W) + matrix_family_bilinear_form u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [compatible_pair_of_eval_ne_zero.filtration_split_iff, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite adj_100 (par definable_exists_of_reindexing hxc.2) (par u hu)]
  rw [matrix_family_bilinear_form_smul_right _ u (B.top W)] at h₁ h₂
  linarith

theorem observable_family_polar_bounds (hE : siegel_uniformization_1 fun ω α => E α ω) {B : FilteredNilpotentGenerators} (hB : B.Is fun ω α => E α ω) :
    ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (observable_family_value W n E) h_arg_3910 ∧ (mem_polar_cone_1 (observable_family_value W n E) ∧ B.power_series_evaluation_condition (observable_family_value W n E)) ∧
      (mem_polar_cone_1 h_arg_3910 ∧ B.power_series_evaluation_condition h_arg_3910) ∧ (∀ y, B.uniform_polynomial_criterion W y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y) ∧
      ∀ i < n, ∀ y, bou_100 (fun ω α => admissible_ray_of_local_bounds p i (E α ω)) y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  obtain ⟨𝒦, h⟩ := exists_common_uniform_family D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, mem_polar_cone_1 x ∧ B.power_series_evaluation_condition x := fun x hx => ⟨h.preserved_under_nonneg_shift x hx, (h.fix x hx).on hB.ge⟩
  have high : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => witt_lift_matrix_condition W (upper_digits i E)) ∈ 𝒦 := h.flat.finset_sum_mem_cone fun i _ => h.high i
  have sum : observable_family_value W n E ⊞₂ (prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => witt_lift_matrix_condition W (upper_digits i E)) = (n : ℝ≥0) • B.top W := by
    rw [valuation_matrix_eq_sum_1 hE, ← h.flat.pair_finset_sum (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      finset_sum_character_congr_1 fun i hi => (independent_sum_and_orthogonality (indep_reduced_upper_digits hE (le i hi))).1.symm.trans (valuation_matrix_of_digit_reconstruction (le i hi)),
      sum_character_const, Finset.card_range, hB.top]
  obtain ⟨adj_100, preserved_under_nonneg_shift, finset_condition_4, the_104⟩ := polar_cone_membership_pair (on _ high) (on _ h.eval_auxiliary_family).2 sum
  refine ⟨_, adj_100, on _ h.eval_auxiliary_family, ⟨preserved_under_nonneg_shift, finset_condition_4⟩, fun y hy => (pair_vanishing_of_compatible adj_100 (on _ h.eval_auxiliary_family) ⟨preserved_under_nonneg_shift, finset_condition_4⟩ hy).1, fun i hi y hy => ?_⟩
  refine the_104 y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have theta_addition_condition_of_plane_curve : ∀ k ∈ Finset.range n, matrix_family_bilinear_form y (B.top W) = matrix_family_bilinear_form y (witt_lift_matrix_condition W (reduce_coordinates k E)) + matrix_family_bilinear_form y (witt_lift_matrix_condition W (upper_digits k E)) := by
    intro k hk
    have ind := indep_reduced_upper_digits hE (le k hk)
    rw [hB.top, ← valuation_matrix_of_digit_reconstruction (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := bilinear_pair_of_indep ind (hy.mono fun ω ω' e => funext fun α =>
        (admissible_ray_congr (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := bilinear_pair_of_indep ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (valuation_matrix_eq_of_same_fibers (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [valuation_matrix_eq_sum_1 hE]
  refine le_trans (le_of_eq ?_) (add_le_add (sum_bilinear_form_le y _ _) (sum_bilinear_form_le y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl theta_addition_condition_of_plane_curve]
  simp

end Ari_102.PrimeLocalAnalysis
