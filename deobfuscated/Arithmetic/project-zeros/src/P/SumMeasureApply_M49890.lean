module

public import P.FinitePlaceSumPermLe_M41889
public import P.CombineResidueCoordinatesSpec_M58629
public import P.NegMulErrorBound_M48366
public import P.FiltrationEstimateOfIndep_M23301
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.SumCharacterMap_M52599
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.MeasureIntegral_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

private theorem sum_measure_apply {w : com_125.FlatUltrafilterModel} {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → Inv_100 w Γ)
    (X : characteristic_locus → Γ) : (finite_place_sum_perm_le F).Y X = prime_power_fiber_scaling_finset_sum Finset.univ fun i => (F i).Y X := by
  unfold finite_place_sum_perm_le prime_power_fiber_scaling_finset_sum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact congrArg (fun t => (F a).Y X ⊞₂ t) ih

private theorem sum_mem_cone {X' : Type} [MetricSpace X'] [MetricCone X'] [Had_100 X'] {𝒦 : Set X'}
    (h : AdditivePairingCone 𝒦) {ι : Type} (s : Finset ι) {u : ι → X'} (hu : ∀ i, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := by
  unfold prime_power_fiber_scaling_finset_sum
  generalize s.toList = l
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

private theorem bilinear_form_finset_sum_1 {X' : Type} [MetricSpace X'] [MetricCone X'] [Had_100 X'] {𝒦 : Set X'}
    (h : AdditivePairingCone 𝒦) {ι : Type} (s : Finset ι) {z : X'} (hz : z ∈ 𝒦) {u : ι → X'}
    (hu : ∀ i, u i ∈ 𝒦) : matrix_family_bilinear_form z (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form z (u i) := by
  have e1 : prime_power_fiber_scaling_finset_sum ({()} : Finset Unit) (fun _ => z) = z := by simp [prime_power_fiber_scaling_finset_sum]
  have := h.exists_compatible_parameter_fibers (s := ({()} : Finset Unit)) (u := fun _ => z) (fun _ _ => hz)
    (fun i _ => hu i) (t := s)
  rw [e1] at this
  simpa using this


theorem endpoint_integral_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction 1 Q α)] (ha : e.AuxiliarySizeBounds 1 Q) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction 1 Q α) (st' α)) (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π)))
    (X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction 1 Q)) (hX : siegel_uniformization_1 X) :
    isi_100 ((box_index_data e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)).Y X) ≤
      Real.sqrt (∑ α, profile_comparison sc.n (st' α) (st' α)) + Fintype.card σ * prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  classical
  have h_loc_8274 := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
  have hle_119 : ∀ π, siegel_uniformization_1 fun o => lower_endpoint_residue e (Q := Q) 1 π (X o) :=
    fun π => uniformization_comp_1 (padic_condition_of_size_bounds e ha π) X hX
  obtain ⟨U, pairwise_disjoint_1⟩ : ∃ U : Pl → w.A.M.F,
      U = fun π => (J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => proj (e.up π) (X o)) := ⟨_, rfl⟩
  obtain ⟨L, h_loc_13903⟩ : ∃ L : Pl → w.A.M.F,
      L = fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e 1 π (X o)) := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : h_arg_11590 → w.A.M.F,
      I = fun i => (J' (e (Sum.inr i))).toEquivariantApproximation.toInv_100.Y (fun o => proj (e (Sum.inr i)) (X o)) :=
    ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc : (Pl × Fin 2) ⊕ h_arg_11590 → w.A.M.F,
      pc = Sum.elim (fun p => ![U p.1, L p.1] p.2) I := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : σ → w.A.M.F, x = fun α => pc (e.symm α) := ⟨_, rfl⟩
  have hxe : ∀ k, x (e k) = pc k := fun k => by simp [hxd]
  have h_loc_758 : ∀ α, (x α).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (fun ω => X ω α) (x α) ∧
      isi_100 (x α) ^ 2 ≤ profile_comparison sc.n (st' α) (st' α) + 100 * sc.e * sc.T := by
    intro α
    obtain ⟨k, rfl⟩ := e.surjective α
    rw [hxe, hpc]
    rcases k with ⟨π, j⟩ | i
    · fin_cases j
      · have hu := h_loc_8274.1 (e (Sum.inl (π, 0)))
        simp only [Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, pairwise_disjoint_1]
        refine ⟨(J' (e.up π)).toEquivariantApproximation.toInv_100.mean _ hu, (J' (e.up π)).toEquivariantApproximation.toInv_100.fix _ hu, ?_⟩
        exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e.up π)).abs_sq_sub_profile_le w hu)).2
      · have hu := hle_119 π
        simp only [Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, h_loc_13903]
        refine ⟨(h_loc_19163 π).toEquivariantApproximation.toInv_100.mean _ hu, ?_, ?_⟩
        · refine bou_100.mono ((h_loc_19163 π).toEquivariantApproximation.toInv_100.fix _ hu) ?_
          intro ω ω' h
          simp only [lower_endpoint_residue, endpoint_order_condition.box_place_index, Nat.mod_one, add_zero, one_mul]
          exact congrArg (fun t : ZMod (e.skew_adjoint_of_hermitian_contraction 1 Q (e.lo π)) => ((t.val : ℕ) : ZMod (Q (e.lo π)))) h
        · exact sub_le_iff_le_add'.1 (abs_le.1 ((h_loc_19163 π).abs_sq_sub_profile_le w hu)).2
    · have hu := h_loc_8274.1 (e (Sum.inr i))
      simp only [Sum.elim_inr, hId]
      refine ⟨(J' (e (Sum.inr i))).toEquivariantApproximation.toInv_100.mean _ hu,
        (J' (e (Sum.inr i))).toEquivariantApproximation.toInv_100.fix _ hu, ?_⟩
      exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e (Sum.inr i))).abs_sq_sub_profile_le w hu)).2
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar h_loc_8274.2 (fun α => ⟨mem_polar_cone_of_action_eq_zero (h_loc_758 α).1, (h_loc_758 α).2.1⟩)
  have uniform_intermediate_valuation_condition_1 : ∀ k, pc k ∈ 𝒦 := fun k => hxe k ▸ hmem (e k)
  have h_loc_6669 : ∀ π, U π ∈ 𝒦 := fun π => by simpa [hpc] using uniform_intermediate_valuation_condition_1 (Sum.inl (π, 0))
  have h_loc_4295 : ∀ π, L π ∈ 𝒦 := fun π => by simpa [hpc] using uniform_intermediate_valuation_condition_1 (Sum.inl (π, 1))
  have hIm : ∀ i, I i ∈ 𝒦 := fun i => by simpa [hpc] using uniform_intermediate_valuation_condition_1 (Sum.inr i)
  have hf : (box_index_data e ha (fun α => (J' α).toEquivariantApproximation.toInv_100) (fun π => (h_loc_19163 π).toEquivariantApproximation.toInv_100)).Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ I := by
    show (finite_place_sum_perm_le _).Y X ⊞₂ (finite_place_sum_perm_le _).Y X = _
    rw [sum_measure_apply, sum_measure_apply, pairwise_disjoint_1, h_loc_13903, hId]
    rfl
  have h_mem_1710 : ∀ π, U π ⊞₂ L π ∈ 𝒦 := fun π => h_loc_5357.box _ (h_loc_6669 π) _ (h_loc_4295 π)
  have hfm : prime_power_fiber_scaling_finset_sum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ I ∈ 𝒦 :=
    h_loc_5357.box _ (sum_mem_cone h_loc_5357 _ h_mem_1710) _ (sum_mem_cone h_loc_5357 _ hIm)
  have hfx : prime_power_fiber_scaling_finset_sum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ I = prime_power_fiber_scaling_finset_sum Finset.univ x := by
    have h1 := h_loc_5357.sum_character_congr (s := ({()} : Finset Unit))
      (u := fun _ => prime_power_fiber_scaling_finset_sum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ I)
      (t := Finset.univ) (v := x) (fun _ _ => hfm) (fun α _ => hmem α) ?_
    · simpa [prime_power_fiber_scaling_finset_sum] using h1
    intro z hz
    rw [Finset.sum_singleton, h_loc_5357.add _ (sum_mem_cone h_loc_5357 _ h_mem_1710) _ (sum_mem_cone h_loc_5357 _ hIm) z hz,
      bilinear_form_finset_sum_1 h_loc_5357 _ hz h_mem_1710, bilinear_form_finset_sum_1 h_loc_5357 _ hz hIm,
      ← e.sum_comp (fun α => matrix_family_bilinear_form z (x α))]
    simp only [hxe, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hpc, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun π _ => h_loc_5357.add _ (h_loc_6669 π) _ (h_loc_4295 π) z hz
  have hreg := filtration_estimate_of_indep h_loc_8274.2 (x := x) (y := x) (fun α => ⟨(h_loc_758 α).1, (h_loc_758 α).2.1⟩)
    (fun α => ⟨(h_loc_758 α).1, (h_loc_758 α).2.1⟩)
  rw [hf, hfx]
  set G := ∑ α, profile_comparison sc.n (st' α) (st' α) with hG
  set c : ℝ := (Fintype.card σ : ℝ) with hc
  obtain ⟨-, -, h_loc_6344⟩ := hT
  have h_loc_18083 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
  have hsq : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ x) ^ 2 ≤ G + c * (100 * sc.e * sc.T) := by
    rw [hreg.2.1, hG, hc]
    refine (Finset.sum_le_sum fun α _ => (h_loc_758 α).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne_106 : 0 ≤ G := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have h_lt_179 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2 = sc.T ^ (-(2 / 3 : ℝ)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hE : 100 * sc.e * sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2 := by
    rw [h_lt_179]
    have h1 : 100 * sc.e * sc.T ≤ 100 * sc.T ^ (-19 : ℝ) := by
      have h2 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add adj_101, Real.rpow_one]
      rw [h2]
      have := mul_le_mul_of_nonneg_right h_loc_6344 adj_101.le
      nlinarith
    have h3 : sc.T ^ (-(2 / 3 : ℝ)) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
      rw [← Real.rpow_add adj_101]
      norm_num
    have h4 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
      calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg adj_101.le _
    rw [h3]
    nlinarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcc : c ≤ c ^ 2 := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h0
      nlinarith
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := Real.rpow_nonneg adj_101.le _
  have hsG := Real.sq_sqrt hne_106
  have h_loc_15558 := Real.sqrt_nonneg G
  have h_loc_15676 : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ x) ^ 2 ≤ (√G + c * prime_power_residue_family_condition.neg_mul_error_bound sc 1) ^ 2 := by
    have hce : c * (100 * sc.e * sc.T) ≤ c ^ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE hc0
      have abv_100 : c * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2 ≤ c ^ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg h_loc_15558 (mul_nonneg hc0 h_loc_20242)]
  calc isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ x) = √(isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ x) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ √((√G + c * prime_power_residue_family_condition.neg_mul_error_bound sc 1) ^ 2) := Real.sqrt_le_sqrt h_loc_15676
    _ = √G + c * prime_power_residue_family_condition.neg_mul_error_bound sc 1 := Real.sqrt_sq (by positivity)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.MeasureIntegral_2
