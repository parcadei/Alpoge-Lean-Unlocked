module
public import P.ExistsComputableThetaLevel_M25589
public import P.ExistsIterateCloseToConstant_M80932

@[expose] public section

open Set
noncomputable section
namespace Ari_102.FiniteSumIntegration_1
open configuration_space
set_option linter.unusedSectionVars false
variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : configuration_space N} {Y Y' : RelationTerm N}

def frame_vanishing_and_independence (I : Finset N) (x : configuration_space N) (t : ℝ) : ℝ := exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)

theorem trace_integral_profile (x : configuration_space N) (I : Finset N) : x.hom_congruence_of_trace_nondegenerate I = integral_profile (frame_vanishing_and_independence I x) := rfl

theorem antitone_data_of_finite_filtration (h : x.FiniteLeftContinuousFiltration I) : IsLeftContinuousTail (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)) (frame_vanishing_and_independence I x) where
  anti _ _ hst := residue_bound_antitone I (galois_weight_bound_mono h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [frame_vanishing_and_independence, configuration_space.relative_differential_annulus_bound, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [frame_vanishing_and_independence, configuration_space.relative_differential_annulus_bound, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [frame_vanishing_and_independence, configuration_space.relative_differential_annulus_bound, top_le_iff.1 (hb.ge.trans (h.mono ht)), residue_bound_top_1]⟩

theorem integral_bound_of_pointwise {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)), u r = v r) :
    ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), u r = ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), v r := by
  simp only [intervalIntegral.integral_of_le (residue_bound_nonneg I (exists_integral_tuple_of_valuation_bound I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section FiltrationBreakpoints
variable {r : ℝ}

theorem trace_coordinate_scaling (x : configuration_space N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.eval_weighted_homogeneous_scale ξ).hom_congruence_of_trace_nondegenerate I r = ξ * x.hom_congruence_of_trace_nondegenerate I r :=
  by
  open Pointwise in
  have e : {t | r ≤ exists_uniform_residue_bound I ((x.eval_weighted_homogeneous_scale ξ).relative_differential_annulus_bound I t)} = ξ • {t | r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', configuration_space.relative_differential_annulus_bound, configuration_space.eval_weighted_homogeneous_scale, div_eq_inv_mul]
  show sSup {t | r ≤ exists_uniform_residue_bound I ((x.eval_weighted_homogeneous_scale ξ).relative_differential_annulus_bound I t)} = ξ * sSup {t | r ≤ exists_uniform_residue_bound I (x.relative_differential_annulus_bound I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem trace_congruence_translate (h : x.FiniteLeftContinuousFiltration I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) :
    (x.lift ϱ I).hom_congruence_of_trace_nondegenerate I r = ϱ + x.hom_congruence_of_trace_nondegenerate I r := by
  rw [trace_integral_profile, trace_integral_profile]
  refine integral_profile_eq_of_iff fun t => ?_
  show r ≤ exists_uniform_residue_bound I ((x.lift ϱ I).relative_differential_annulus_bound I t) ↔ _
  rw [annulus_bound_eq_shift]
  exact ((antitone_data_of_finite_filtration h).le_profile_iff hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem congruence_coordinate_eq {a : ℝ} (h : ∀ t, x.relative_differential_annulus_bound I t = if t ≤ a then exists_integral_tuple_of_valuation_bound I else ⊤)
    (hr : r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) : x.hom_congruence_of_trace_nondegenerate I r = a := by
  rw [trace_integral_profile]
  refine integral_profile_eq_of_iff fun t => ?_
  simp only [frame_vanishing_and_independence, h]
  split_ifs with ht <;> simp [ht, residue_bound_top_1, hr.1, hr.2]

theorem trace_indicator_eq_ite (h : Y.power_series_evaluation_condition I) (hr : r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) :
    (F Y).hom_congruence_of_trace_nondegenerate I r = if r ≤ exists_uniform_residue_bound I Y then 1 else 0 := by
  rw [trace_integral_profile]
  refine integral_profile_eq_of_iff fun t => ?_
  simp only [frame_vanishing_and_independence, annulus_bound_eq_piecewise h]
  split_ifs <;> (try rw [residue_bound_top_1]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem trace_congruence_move {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) : (x.move g).hom_congruence_of_trace_nondegenerate I = x.hom_congruence_of_trace_nondegenerate I := by
  funext r
  simp only [configuration_space.hom_congruence_of_trace_nondegenerate, annulus_bound_move hg, (hg.move_preserves_residue_bound (configuration_eval_condition x I _)).2]

end FiltrationBreakpoints

theorem pairing_local_expansion_eq_zero (x : configuration_space N) : pairing_eq_weighted_sum I x exists_bounded_local_ideal_expansion = 0 := by
  have hz : ∀ r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)), x.hom_congruence_of_trace_nondegenerate I r * (exists_bounded_local_ideal_expansion : configuration_space N).hom_congruence_of_trace_nondegenerate I r = 0 :=
    fun r hr => by rw [congruence_coordinate_eq (a := 0) step_bound_formula hr, mul_zero]
  show ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), x.hom_congruence_of_trace_nondegenerate I r * (exists_bounded_local_ideal_expansion : configuration_space N).hom_congruence_of_trace_nondegenerate I r = 0
  rw [integral_bound_of_pointwise hz]
  simp

theorem pairing_eq_residue_bound_of_le (h : Y.power_series_evaluation_condition I) (le : Y ≤ Y') : pairing_eq_weighted_sum I (F Y) (F Y') = exists_uniform_residue_bound I Y' := by
  have h' : Y'.power_series_evaluation_condition I := le_trans h le
  have hc : exists_uniform_residue_bound I Y' ≤ exists_uniform_residue_bound I Y := residue_bound_antitone I le
  have key : ∀ r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)),
      (F Y).hom_congruence_of_trace_nondegenerate I r * (F Y').hom_congruence_of_trace_nondegenerate I r = (Iic (exists_uniform_residue_bound I Y')).indicator 1 r := fun r hr => by
    rw [trace_indicator_eq_ite h hr, trace_indicator_eq_ite h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), (F Y).hom_congruence_of_trace_nondegenerate I r * (F Y').hom_congruence_of_trace_nondegenerate I r = _
  rw [integral_bound_of_pointwise key, intervalIntegral.integral_of_le (residue_bound_nonneg _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (residue_bound_antitone I h)),
    Real.volume_real_Ioc_of_le (residue_bound_nonneg _ _), sub_zero]

theorem frame_value_add_union (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') (t : ℝ) :
    frame_vanishing_and_independence (I ∪ I') (x.add x') t = frame_vanishing_and_independence I x t + frame_vanishing_and_independence I' x' t := by
  simp only [frame_vanishing_and_independence, annulus_bound_union h h' hd, residue_bound_union_inf hd (configuration_eval_condition _ _ _) (configuration_eval_condition _ _ _)]

theorem self_pairing_add_blocks (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    pairing_eq_weighted_sum (I ∪ I') (x.add x') (x.add x') = pairing_eq_weighted_sum I x x + pairing_eq_weighted_sum I' x' x' :=
  (antitone_data_of_finite_filtration h).integral_profile_sq_add (antitone_data_of_finite_filtration h') (antitone_data_of_finite_filtration (h.add h' hd)) (frame_value_add_union h h' hd)

theorem annulus_bound_le_of_nonpos (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) (hd : Disjoint I D) (hc : agree_on_finset (I ∪ D) x x')
    (hD : exists_uniform_residue_bound D (exists_integral_tuple_of_valuation_bound D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.relative_differential_annulus_bound I s ≤ x'.relative_differential_annulus_bound I t := by
  have hxs : x.relative_differential_annulus_bound (I ∪ D) s = x.relative_differential_annulus_bound I s ⊓ exists_integral_tuple_of_valuation_bound D := by simp [annulus_bound_intersection h hd, step_bound_formula, hs]
  have hxt : x'.relative_differential_annulus_bound (I ∪ D) t = x'.relative_differential_annulus_bound I t := by simp [annulus_bound_intersection h' hd, step_bound_formula, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact le_of_inf_disjoint_coordinates_le (configuration_eval_condition _ _ _) (configuration_eval_condition _ _ _) hd hle
  ·
    have hIE : exists_integral_tuple_of_valuation_bound I ≤ exists_integral_tuple_of_valuation_bound D := le_trans (le_trans (configuration_eval_condition x' I t) hle) inf_le_right
    have e := residue_bound_union_inf hd (Y := exists_integral_tuple_of_valuation_bound I) (Y' := exists_integral_tuple_of_valuation_bound D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, residue_bound_eq_of_evaluation Finset.subset_union_left (Y := exists_integral_tuple_of_valuation_bound I) le_rfl] at e
    exact absurd (by linarith) hD

theorem agree_on_finset_symm (h : agree_on_finset I x x') : agree_on_finset I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem pairing_union_eq_of_vanishing (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) (hd : Disjoint I D) (hc : agree_on_finset (I ∪ D) x x') :
    pairing_eq_weighted_sum (I ∪ D) x x' = pairing_eq_weighted_sum I x x' := by
  have fixed_subfield : 0 ≤ exists_uniform_residue_bound D (exists_integral_tuple_of_valuation_bound D) := residue_bound_nonneg _ _
  have hf : ∀ s, frame_vanishing_and_independence D exists_bounded_local_ideal_expansion s = if s ≤ 0 then exists_uniform_residue_bound D (exists_integral_tuple_of_valuation_bound D) else 0 := fun s => by
    split_ifs with hs <;> simp [frame_vanishing_and_independence, step_bound_formula, hs, residue_bound_top_1]
  have hg : ∀ y : configuration_space N, y.FiniteLeftContinuousFiltration I → ∀ s, frame_vanishing_and_independence (I ∪ D) y s = frame_vanishing_and_independence I y s + frame_vanishing_and_independence D exists_bounded_local_ideal_expansion s :=
    fun y hy s => by
    simp only [frame_vanishing_and_independence, annulus_bound_intersection hy hd, residue_bound_union_inf hd (configuration_eval_condition _ _ _) (configuration_eval_condition _ _ _)]
  have h_loc_20426 := pairing_local_expansion_eq_zero (I := D) (exists_bounded_local_ideal_expansion : configuration_space N)
  simp only [configuration_space.pairing_eq_weighted_sum, trace_integral_profile] at h_loc_20426 ⊢
  have hz := antitone_data_of_finite_filtration (x := exists_bounded_local_ideal_expansion) (I := D) empty_configuration_filtration
  rw [IsLeftContinuousTail.integral_add_of_min_eq_add (antitone_data_of_finite_filtration h) (antitone_data_of_finite_filtration h') hz hz (antitone_data_of_finite_filtration (h.finite_left_continuous_filtration_mono Finset.subset_union_left))
    (antitone_data_of_finite_filtration (h'.finite_left_continuous_filtration_mono Finset.subset_union_left)) ?_, h_loc_20426, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (exists_uniform_residue_bound D (exists_integral_tuple_of_valuation_bound D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, frame_vanishing_and_independence, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [residue_bound_antitone I (annulus_bound_le_of_nonpos h h' hd hc hF hs ht)]
    | linarith [residue_bound_antitone I (annulus_bound_le_of_nonpos h' h hd (agree_on_finset_symm hc) hF ht hs)]

theorem pairing_eq_of_agree_on_finset (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) (le : I ⊆ I') (hc : agree_on_finset I' x x') :
    pairing_eq_weighted_sum I' x x' = pairing_eq_weighted_sum I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact pairing_union_eq_of_vanishing h h' Finset.disjoint_sdiff hc

theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : agree_on_finset I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (galois_weight_bound_mono h ·) (galois_weight_bound_mono h ·)⟩

theorem eq_base_of_self_pairing_eq_zero (h : x.FiniteLeftContinuousFiltration I) (h₀ : pairing_eq_weighted_sum I x x = 0) : x = exists_bounded_local_ideal_expansion := by
  obtain ⟨hp, hn⟩ := (antitone_data_of_finite_filtration h).tail_of_integral_sq_zero h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : exists_integral_tuple_of_valuation_bound I = x.relative_differential_annulus_bound I t := eq_of_residue_bound_le le_rfl (configuration_eval_condition x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, exceptional_inf_eq_bot]
    simp [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← filtration_eq_of_pos h ht', eq_of_residue_bound_le (configuration_eval_condition x I t) le_top (by rw [residue_bound_top_1]; exact (hp t ht').le)]
    simp [configuration_space.exists_bounded_local_ideal_expansion, configuration_space.F, ht]

end Ari_102.FiniteSumIntegration_1
