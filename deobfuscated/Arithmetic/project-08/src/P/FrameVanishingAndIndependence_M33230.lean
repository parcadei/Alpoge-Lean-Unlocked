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
  anti _ _ st := residue_bound_antitone I (galois_weight_bound_mono h st)
  left t := (h.left t).imp fun _ mab_100 => ⟨mab_100.1, fun s hs => by rw [frame_vanishing_and_independence, frame_vanishing_and_independence, configuration_space.relative_differential_annulus_bound, mab_100.2 s hs, configuration_space.relative_differential_annulus_bound]⟩
  low := h.low.imp fun a ha t ht => by
    rw [frame_vanishing_and_independence, configuration_space.relative_differential_annulus_bound, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [frame_vanishing_and_independence, configuration_space.relative_differential_annulus_bound, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, residue_bound_top_1]

theorem integral_bound_of_pointwise {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)), u r = v r) :
    ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), u r = ∫ r in (0 : ℝ)..exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (residue_bound_nonneg _ _)] at hr))

section FiltrationBreakpoints
variable {r : ℝ}

theorem trace_coordinate_scaling (x : configuration_space N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.eval_weighted_homogeneous_scale ξ).hom_congruence_of_trace_nondegenerate I r = ξ * x.hom_congruence_of_trace_nondegenerate I r := by
  rw [configuration_space.hom_congruence_of_trace_nondegenerate, configuration_space.hom_congruence_of_trace_nondegenerate, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem trace_congruence_translate (h : x.FiniteLeftContinuousFiltration I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) :
    (x.lift ϱ I).hom_congruence_of_trace_nondegenerate I r = ϱ + x.hom_congruence_of_trace_nondegenerate I r :=
  integral_profile_eq_of_iff (e := frame_vanishing_and_independence I (x.lift ϱ I)) fun t => by
    rw [frame_vanishing_and_independence, annulus_bound_eq_shift, ← sub_le_iff_le_add', trace_integral_profile, (antitone_data_of_finite_filtration h).le_profile_iff hr, frame_vanishing_and_independence]

theorem congruence_coordinate_eq {a : ℝ} (h : ∀ t, x.relative_differential_annulus_bound I t = if t ≤ a then exists_integral_tuple_of_valuation_bound I else ⊤)
    (hr : r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) : x.hom_congruence_of_trace_nondegenerate I r = a :=
  integral_profile_eq_of_iff (e := frame_vanishing_and_independence I x) fun t => by
    rw [frame_vanishing_and_independence, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [residue_bound_top_1]; exact hr.1.not_ge) ht

theorem trace_indicator_eq_ite (h : Y.power_series_evaluation_condition I) (hr : r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I))) :
    (F Y).hom_congruence_of_trace_nondegenerate I r = if r ≤ exists_uniform_residue_bound I Y then 1 else 0 :=
  integral_profile_eq_of_iff (e := frame_vanishing_and_independence I (F Y)) fun t => by
    rw [frame_vanishing_and_independence, annulus_bound_eq_piecewise h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [residue_bound_top_1]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [residue_bound_top_1]; exact hr.1.not_ge) ‹_›

theorem trace_congruence_move {g : Equiv.Perm (local_residue_space N)} (hg : Renaming g I) : (x.move g).hom_congruence_of_trace_nondegenerate I = x.hom_congruence_of_trace_nondegenerate I := by
  funext r
  simp only [configuration_space.hom_congruence_of_trace_nondegenerate, annulus_bound_move hg, (hg.move_preserves_residue_bound (configuration_eval_condition x I _)).2]

end FiltrationBreakpoints

theorem pairing_local_expansion_eq_zero (x : configuration_space N) : pairing_eq_weighted_sum I x exists_bounded_local_ideal_expansion = 0 := by
  rw [pairing_eq_weighted_sum, integral_bound_of_pointwise (v := fun _ => 0) fun r hr => by rw [congruence_coordinate_eq step_bound_formula hr, mul_zero],
    intervalIntegral.integral_zero]

theorem pairing_eq_residue_bound_of_le (h : Y.power_series_evaluation_condition I) (le : Y ≤ Y') : pairing_eq_weighted_sum I (F Y) (F Y') = exists_uniform_residue_bound I Y' := by
  have h' : Y'.power_series_evaluation_condition I := h.trans le
  have val : ∀ r ∈ Ioc 0 (exists_uniform_residue_bound I (exists_integral_tuple_of_valuation_bound I)), (F Y).hom_congruence_of_trace_nondegenerate I r * (F Y').hom_congruence_of_trace_nondegenerate I r =
      indicator {r | r ≤ exists_uniform_residue_bound I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [trace_indicator_eq_ite h hr, trace_indicator_eq_ite h' hr, indicator_apply]
    by_cases hr' : r ≤ exists_uniform_residue_bound I Y'
    · simp [hr', hr'.trans (residue_bound_antitone I le)]
    · simp [hr']
  rw [pairing_eq_weighted_sum, integral_bound_of_pointwise val, intervalIntegral.integral_indicator ⟨residue_bound_nonneg _ _, residue_bound_antitone I h'⟩]
  simp

theorem frame_value_add_union (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') (t : ℝ) :
    frame_vanishing_and_independence (I ∪ I') (x.add x') t = frame_vanishing_and_independence I x t + frame_vanishing_and_independence I' x' t := by
  rw [frame_vanishing_and_independence, annulus_bound_union h h' hd, residue_bound_union_inf hd (configuration_eval_condition _ _ _) (configuration_eval_condition _ _ _), frame_vanishing_and_independence, frame_vanishing_and_independence]

theorem self_pairing_add_blocks (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    pairing_eq_weighted_sum (I ∪ I') (x.add x') (x.add x') = pairing_eq_weighted_sum I x x + pairing_eq_weighted_sum I' x' x' :=
  (antitone_data_of_finite_filtration h).integral_profile_sq_add (antitone_data_of_finite_filtration h') (antitone_data_of_finite_filtration (h.add h' hd)) (frame_value_add_union h h' hd)

theorem annulus_bound_le_of_nonpos (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) (hd : Disjoint I D) (hc : agree_on_finset (I ∪ D) x x')
    (hD : exists_uniform_residue_bound D (exists_integral_tuple_of_valuation_bound D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.relative_differential_annulus_bound I s ≤ x'.relative_differential_annulus_bound I t := by
  have comp := hc.2.2 s t
  rw [annulus_bound_intersection h hd, annulus_bound_intersection h' hd, step_bound_formula, step_bound_formula, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact le_of_inf_disjoint_coordinates_le (configuration_eval_condition _ _ _) (configuration_eval_condition _ _ _) hd le
  · have top : ⊤ ≤ exists_integral_tuple_of_valuation_bound D := le_of_inf_disjoint_coordinates_le le_top le_rfl hd.symm
      (inf_le_right.trans ((configuration_eval_condition x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, residue_bound_top_1]) hD

theorem agree_on_finset_symm (h : agree_on_finset I x x') : agree_on_finset I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem pairing_union_eq_of_vanishing (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) (hd : Disjoint I D) (hc : agree_on_finset (I ∪ D) x x') :
    pairing_eq_weighted_sum (I ∪ D) x x' = pairing_eq_weighted_sum I x x' := by
  have h_loc_25146 : (exists_bounded_local_ideal_expansion : configuration_space N).FiniteLeftContinuousFiltration D := empty_configuration_filtration
  have more : ∀ {y : configuration_space N}, y.FiniteLeftContinuousFiltration I → ∀ t, frame_vanishing_and_independence (I ∪ D) y t = frame_vanishing_and_independence I y t + frame_vanishing_and_independence D exists_bounded_local_ideal_expansion t := fun hy t => by
    rw [← frame_value_add_union hy h_loc_25146 hd, add_zero_and_zero_add]
  have drop : ∀ t, frame_vanishing_and_independence D (exists_bounded_local_ideal_expansion : configuration_space N) t = if t ≤ 0 then exists_uniform_residue_bound D (exists_integral_tuple_of_valuation_bound D) else 0 := fun t => by
    rw [frame_vanishing_and_independence, step_bound_formula, apply_ite (exists_uniform_residue_bound D), residue_bound_top_1]
  rw [← add_zero (pairing_eq_weighted_sum I x x'), ← pairing_local_expansion_eq_zero (I := D) exists_bounded_local_ideal_expansion]
  refine (IsLeftContinuousTail.integral_add_of_min_eq_add (antitone_data_of_finite_filtration h) (antitone_data_of_finite_filtration h') (antitone_data_of_finite_filtration h_loc_25146) (antitone_data_of_finite_filtration h_loc_25146) (antitone_data_of_finite_filtration hc.1)
    (antitone_data_of_finite_filtration hc.2.1) fun s t => ?_ :)
  have pos := residue_bound_nonneg D (exists_integral_tuple_of_valuation_bound D)
  rw [more h, more h', drop, drop]
  by_cases hD : exists_uniform_residue_bound D (exists_integral_tuple_of_valuation_bound D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : frame_vanishing_and_independence I x' t ≤ frame_vanishing_and_independence I x s := residue_bound_antitone I (annulus_bound_le_of_nonpos h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : frame_vanishing_and_independence I x s ≤ frame_vanishing_and_independence I x' t := residue_bound_antitone I (annulus_bound_le_of_nonpos h' h hd (agree_on_finset_symm hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem pairing_eq_of_agree_on_finset (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) (le : I ⊆ I') (hc : agree_on_finset I' x x') :
    pairing_eq_weighted_sum I' x x' = pairing_eq_weighted_sum I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact pairing_union_eq_of_vanishing h h' Finset.disjoint_sdiff hc

theorem agree_on_finset_refl (h : x.FiniteLeftContinuousFiltration I) : agree_on_finset I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => galois_weight_bound_mono h st) fun residue_approximation_of_discrete_norm => galois_weight_bound_mono h residue_approximation_of_discrete_norm⟩

theorem eq_base_of_self_pairing_eq_zero (h : x.FiniteLeftContinuousFiltration I) (h₀ : pairing_eq_weighted_sum I x x = 0) : x = exists_bounded_local_ideal_expansion := by
  obtain ⟨above, below⟩ := (antitone_data_of_finite_filtration h).tail_of_integral_sq_zero h₀
  funext t
  rw [coefficient_order_condition.configuration_step_apply]
  split_ifs with ht
  · rw [h.neg t ht, ← eq_of_residue_bound_le (Y := exists_integral_tuple_of_valuation_bound I) le_rfl (configuration_eval_condition x I t) (below t ht).ge, exceptional_inf_eq_bot]
  · rw [← filtration_eq_of_pos h (not_le.1 ht)]
    exact eq_of_residue_bound_le (configuration_eval_condition x I t) le_top ((above t (not_le.1 ht)).trans (residue_bound_top_1 I).symm).le

end Ari_102.FiniteSumIntegration_1
