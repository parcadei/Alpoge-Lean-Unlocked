module

public import P.InjectiveFiberMapEstimate_M13121
public import P.IndependentFactorEstimate_M13521
public import P.SumCharacterMap_M52599
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.BoundedParameterSetAtZero_M54249
public import P.ArithmeticParameterEstimate_M64071
public import P.DistCharacterSumLe_M91596

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

theorem bounded_parameter_set_family {w : com_125.FlatUltrafilterModel} {Γ ι : Type} {Z : characteristic_locus → Γ} (s : Finset ι) (u : ι → w.A.M.F)
    (hu : ∀ i ∈ s, bou_100 Z (u i)) : bou_100 Z (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  have key : ∀ l : List ι, (∀ i ∈ l, bou_100 Z (u i)) → bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; exact ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero Z
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (box_cone_and_is_closed_of_bounded_parameters Z).1.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem box_transform_injective {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ) {q' : σ → ℕ} :
    Function.Injective fun X : Box q' => (e.transform_box X, e.restrict_series_degree X) := by
  intro X Y h
  simp only [Prod.mk.injEq] at h
  funext α
  by_cases hα : e.residue_index_condition_1 α
  · simpa [endpoint_order_condition.restrict_series_degree, hα] using congrFun h.2 α
  · simpa [endpoint_order_condition.transform_box, hα] using congrFun h.1 α

theorem endpoint_modulus_comparison {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn) (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J)
    (h_loc_12039 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) :
    SquareCornerBounds (square_corner_bounds_map 1 e.transform_box (box_index_data e h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)))
      (square_corner_bounds_map 1 e.transform_box (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ)) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_9292 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  have hσ1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hlo_101 : (Fintype.card Pl : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
    have e1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
    have e2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
    rw [e1, e2]
    calc (Fintype.card Pl : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (h_loc_9292.trans hσ) (Real.rpow_nonneg adj_101.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + -(1 / 3)) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := Real.rpow_nonneg adj_101.le _
  have hfin : (Fintype.card Pl : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ) :=
    hlo_101.trans (le_mul_of_one_le_right h_loc_20242 hσ1)
  have hP := ResidueMatrix_1.endpoint_transformed_modulus_bound h_loc_11852 (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)
    (e₁ := prime_power_residue_family_condition.neg_mul_error_bound sc 1) (Real.rpow_nonneg adj_101.le _)
    (fun X hX π => ResidueFiltration.endpoint_pair_estimate ha h_loc_11852 polynomial_differentiation hT hlo hσ hw hwH h_le_6175 weight_difference_bound blo_104 h_loc_12039 hQ h_loc_21966 J' h_loc_19163 X hX π)
  intro X hX
  exact (hP X hX).trans hfin

theorem endpoint_modulus_transfer {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a q) (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn) (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J)
    (h_loc_12039 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) :
    SquareCornerBounds (exists_annihilator_mod_principal 1 e.transform_box e.restrict_series_degree (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))
      (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)
      (prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  intro X hX
  have h_loc_8274 : ∀ α, siegel_uniformization_1 fun o => X o α := (joint_iff_marginals_and_independence.1 hX).1
  have hXI : joint_observable_condition fun α o => X o α := (joint_iff_marginals_and_independence.1 hX).2
  set u : σ → w.A.M.F := fun α => (J' α).toEquivariantApproximation.toInv_100.Y fun o => X o α with hu
  have h_loc_4743 : ∀ α, bou_100 (fun o => X o α) (u α) := fun α => (J' α).toEquivariantApproximation.toInv_100.fix _ (h_loc_8274 α)
  have h_loc_12846 : ∀ α, mem_polar_cone_1 (u α) := fun α => mem_polar_cone_of_eq_zero w.A.prod ((J' α).toEquivariantApproximation.toInv_100.mean _ (h_loc_8274 α))
  obtain ⟨K, hK, h_loc_12531, hKN⟩ := exists_pairing_cone_subset_polar hXI (x := u) fun α => ⟨h_loc_12846 α, h_loc_4743 α⟩
  have hy : (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y X =
      prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun α => ¬ e.residue_index_condition_1 α) u ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun α => e.residue_index_condition_1 α) u := by
    have hU : (Finset.univ : Finset σ) =
        (Finset.univ.filter fun α => ¬ e.residue_index_condition_1 α) ∪ Finset.univ.filter fun α => e.residue_index_condition_1 α := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; tauto
    show prime_power_fiber_scaling_finset_sum Finset.univ u = _
    rw [← hK.disjoint_union_character (Finset.disjoint_filter.2 fun _ _ h h' => h h') fun i _ => h_loc_12531 i]
    exact congrArg (prime_power_fiber_scaling_finset_sum · u) hU
  have hm : ∀ T : Finset σ, (prime_power_fiber_scaling_finset_sum T u).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun T => mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (hKN _ (hK.finset_sum_mem_cone fun i _ => h_loc_12531 i))
  have hsplit : siegel_uniformization_1 (exi_114 (fun o (i : {α // ¬ e.residue_index_condition_1 α}) => X o i) (fun o (i : {α // ¬¬ e.residue_index_condition_1 α}) => X o i)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piEquivPiSubtypeProd (fun α => ¬ e.residue_index_condition_1 α) fun α => ZMod (e.skew_adjoint_of_hermitian_contraction a Q α))
  have hI : Indep (fun o => e.transform_box (X o)) (fun o => e.restrict_series_degree (X o)) := by
    refine (uniform_pair_iff.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α; by_cases hα : e.residue_index_condition_1 α
      · simp [endpoint_order_condition.transform_box, hα]
      · simpa [endpoint_order_condition.transform_box, hα] using congrFun h ⟨α, hα⟩
    · funext α; by_cases hα : e.residue_index_condition_1 α
      · simpa [endpoint_order_condition.restrict_series_degree, hα] using congrFun h ⟨α, not_not.2 hα⟩
      · simp [endpoint_order_condition.restrict_series_degree, hα]
  have hx : bou_100 (fun o => e.transform_box (X o)) (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun α => ¬ e.residue_index_condition_1 α) u) :=
    bounded_parameter_set_family _ u fun α hα => (h_loc_4743 α).mono fun ω ω' h => by
      have hα' : ¬ e.residue_index_condition_1 α := (Finset.mem_filter.1 hα).2
      simpa [endpoint_order_condition.transform_box, hα'] using congrFun h α
  have hx' : bou_100 (fun o => e.restrict_series_degree (X o)) (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun α => e.residue_index_condition_1 α) u) :=
    bounded_parameter_set_family _ u fun α hα => (h_loc_4743 α).mono fun ω ω' h => by
      have hα' : e.residue_index_condition_1 α := (Finset.mem_filter.1 hα).2
      simpa [endpoint_order_condition.restrict_series_degree, hα'] using congrFun h α
  rw [independent_factor_estimate 1 (box_transform_injective e) _ X hX hI hx hx' (hm _) (hm _) hy, dist_self]
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _)
    (Real.sqrt_nonneg _)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
