module
public import P.InjectiveFiberMapEstimate_M13121
public import P.IndependentFactorEstimate_M13521
public import P.SumCharacterMap_M52599
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.BoundedParameterSetAtZero_M54249
public import P.CoprimeUltrascaleEstimate_M41127
public import P.EventFunctionalMono_M01722
public import P.FinsetSumCharacterCongr_M81169
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.BinarySumComm_M19347
public import P.UniformizedNormSqLe_M92004

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueFiltration.ResidueFamily

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

namespace ResidueFinsets

theorem one_le_ultrascale_base (sc : RationalUltrascale) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  linarith [(sc.exists_computable_growth_exponent P hP).2]

def box_permutation {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) : Box (e.skew_adjoint_of_hermitian_contraction a Q) ≃ Box (e.skew_adjoint_of_hermitian_contraction a Q) :=
  Equiv.addRight (Pi.single (e.up π) ((c.val : ℕ) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π))))

theorem coordinate_update_at_upper {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) (x : Box (e.skew_adjoint_of_hermitian_contraction a Q)) :
    box_permutation e a π c x (e.up π) = x (e.up π) + ((c.val : ℕ) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π))) := by
  simp [box_permutation]

theorem finite_box_estimate {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {Q : σ → ℕ} {a : ℕ} [NeZero a] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (π : Pl)
    {X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q)} (hX : siegel_uniformization_1 X) {W : characteristic_locus → ZMod a} (h_loc_22594 : Indep W X) :
    siegel_uniformization_1 (fun o => box_permutation e a π (W o) (X o) (e.up π)) ∧
      Indep (fun o => box_permutation e a π (W o) (X o) (e.up π)) W := by
  have h := Indep.finite_polynomial_system_estimate hX h_loc_22594.symm (box_permutation e a π)
  exact ⟨(joint_iff_marginals_and_independence.1 h.1).1 (e.up π), h.2.mono (fun ω ω' hω => congrFun hω (e.up π)) (fun _ _ hω => hω)⟩

theorem box_coordinate_uniformization {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [NeZero a] [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)]
    (π : Pl) {X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q)} (hX : siegel_uniformization_1 X) {W : characteristic_locus → ZMod a} (hW : siegel_uniformization_1 W) (h_loc_22594 : Indep W X) :
    Indep (fun o => box_permutation e a π (W o) (X o) (e.up π)) (fun o => lower_endpoint_residue e a π (X o)) := by
  classical
  have hqa : e.skew_adjoint_of_hermitian_contraction a Q (e.up π) = a * Q (e.up π) := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]
  have hdvd : a ∣ e.skew_adjoint_of_hermitian_contraction a Q (e.up π) := ⟨Q (e.up π), hqa⟩
  have eva_108 : e.lo π ≠ e.up π := fun h => by
    have h' := e.injective h
    simp at h'
  let f : Box (e.skew_adjoint_of_hermitian_contraction a Q) × ZMod a →
      ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.skew_adjoint_of_hermitian_contraction a Q β))) :=
    fun p => (box_permutation e a π p.2 p.1 (e.up π), (((p.1 (e.up π)).val : ℕ) : ZMod a), fun β => p.1 β)
  have hinj : Function.Injective f := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    simp only [f, coordinate_update_at_upper, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : c = c' := by
      have h4 := congrArg (ZMod.castHom hdvd (ZMod a)) h1
      simp only [map_add, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val] at h4
      rw [h2] at h4
      exact add_left_cancel h4
    subst hc
    have hx : x (e.up π) = x' (e.up π) := add_right_cancel h1
    refine Prod.ext (funext fun β => ?_) rfl
    by_cases hβ : β = e.up π
    · subst hβ; exact hx
    · exact congrFun h3 ⟨β, hβ⟩
  have hcard : Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a Q) × ZMod a) = Fintype.card
      (ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.skew_adjoint_of_hermitian_contraction a Q β)))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (e.up π)]
    ring
  let Ψ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h_loc_7251 : siegel_uniformization_1 (exi_114 X W) := uniform_pair_iff.2 ⟨hX, hW, h_loc_22594.symm⟩
  have hΨ : siegel_uniformization_1 (exi_114 (fun o => box_permutation e a π (W o) (X o) (e.up π))
      (exi_114 (fun o => (((X o (e.up π)).val : ℕ) : ZMod a)) (fun o (β : {β // β ≠ e.up π}) => X o β))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 Ψ
  refine (uniform_pair_iff.1 hΨ).2.2.mono (fun _ _ h => h) ?_
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlo := congrFun h2 ⟨e.lo π, eva_108⟩
  have orbit_height : (X ω (e.up π)).val % a = (X ω' (e.up π)).val % a := by
    have := congrArg ZMod.val h1
    simpa only [ZMod.val_natCast] using this
  simp only [lower_endpoint_residue, endpoint_order_condition.box_place_index]
  rw [hlo, orbit_height]

end ResidueFinsets

theorem box_residue_compatibility {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : endpoint_order_condition Pl h_arg_11590 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (h_loc_11852 : e.AuxiliarySizeBounds a Q) (polynomial_differentiation : a ≤ 2) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hlo : 3 ≤ sc.lo)
    (h_loc_12039 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q α) (st' α))
    (h_loc_19163 : ∀ π, w.InvariantPairApproximation sc (Q (e.lo π)) (st' (e.lo π))) (X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q)) (hX : siegel_uniformization_1 X) (π : Pl) :
    -(50 * sc.e * isi_100 ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o)))) ≤
      matrix_family_bilinear_form ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π)))
        ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) := by
  classical
  haveI : NeZero a := ⟨by have := h_loc_11852.1; omega⟩
  have h_loc_8274 : ∀ α, siegel_uniformization_1 fun o => X o α := (joint_iff_marginals_and_independence.1 hX).1
  have hqa : e.skew_adjoint_of_hermitian_contraction a Q (e.up π) = a * Q (e.up π) := by simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]
  obtain ⟨W, h_le_4685, h_loc_22594⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod a) hX.1
  have h_loc_20003 : Loc W := h_le_4685.1
  obtain ⟨h_arg_7116, h_arg_3781⟩ := ResidueFinsets.finite_box_estimate π hX h_loc_22594
  have h_loc_9178 := ResidueFinsets.box_coordinate_uniformization π hX h_le_4685 h_loc_22594
  have hei_109 : siegel_uniformization_1 fun o => lower_endpoint_residue e a π (X o) := uniformization_comp_1 (padic_condition_of_size_bounds e h_loc_11852 π) X hX
  have h_le_7995 : observable_relation (fun o => X o (e.up π)) X := fun ω ω' h => congrArg (fun x => x (e.up π)) h
  have h_loc_18481 : observable_relation (fun o => lower_endpoint_residue e a π (X o)) X := fun ω ω' h => congrArg (fun x => lower_endpoint_residue e a π x) h
  have h_loc_4743 : bou_100 X ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) :=
    ((J' (e.up π)).toEquivariantApproximation.toInv_100.fix _ (h_loc_8274 _)).mono h_le_7995
  have h_loc_16187 : bou_100 (fun o => lower_endpoint_residue e a π (X o)) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) :=
    (h_loc_19163 π).toEquivariantApproximation.toInv_100.fix _ hei_109
  have h_loc_15508 : bou_100 (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))
      ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))) :=
    (J' (e.up π)).toEquivariantApproximation.toInv_100.fix _ h_arg_7116
  have h_loc_4886 : mem_polar_cone_1 ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))) :=
    mem_polar_cone_of_eq_zero w.A.prod ((J' (e.up π)).toEquivariantApproximation.toInv_100.mean _ h_arg_7116)
  have h_loc_20310 : mem_polar_cone_1 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W) := mem_polar_cone_of_local h_loc_20003
  have h_loc_4846 : bou_100 W (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W) := bounded_parameter_set_of_loc h_loc_20003
  have h_loc_20135 := PrimeAverages.pairing_add_of_indep h_loc_22594 h_loc_20310 h_loc_4846 h_loc_4743 (h_loc_16187.mono h_loc_18481)
  have h_loc_24610 : matrix_family_bilinear_form ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π)))
      ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) = 0 := by
    have := PrimeAverages.pairing_add_of_indep h_loc_9178 h_loc_4886 h_loc_15508 (Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) h_loc_16187
    simpa only [box_zero_eq_top, bilinear_form_zero_left] using this
  have h_loc_11630 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) = 0 := by
    have := PrimeAverages.pairing_add_of_indep (h_loc_22594.mono (fun _ _ h => h) h_loc_18481) h_loc_20310 h_loc_4846 (Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) h_loc_16187
    simpa only [box_zero_eq_top, bilinear_form_zero_left] using this
  have h_loc_24541 := pairing_box_add_of_opposite ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o)))
    ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π)))
    (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)
  rw [matrix_family_pairing_comm _ ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y _), matrix_family_pairing_comm _ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W), h_loc_24610, h_loc_11630,
    matrix_family_pairing_comm] at h_loc_24541
  have hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
      ((1 : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π)) o) ≤ sc.τ / 4 := by
    have hsub : ∀ o, exists_uniform_adjoint_residual_bound (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
        ((1 : ℕ) : ℤ) * exists_uniform_adjoint_residual_bound (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π)) o →
        X o (e.up π) = (((e.skew_adjoint_of_hermitian_contraction a Q (e.up π) - 1 : ℕ)) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π))) := by
      intro o ho
      by_contra eva_108
      apply ho
      have wed_100 := ZMod.val_lt (X o (e.up π))
      have hv' : (X o (e.up π)).val ≠ e.skew_adjoint_of_hermitian_contraction a Q (e.up π) - 1 := fun h => eva_108 (by rw [← h, ZMod.natCast_zmod_val])
      have hw := ZMod.val_lt (W o)
      have h_le_4044 : a ≤ e.skew_adjoint_of_hermitian_contraction a Q (e.up π) := by
        rw [hqa]; exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero (NeZero.ne _))
      have hwv : (((W o).val : ℕ) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π))).val = (W o).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (X o (e.up π)).val + (W o).val < e.skew_adjoint_of_hermitian_contraction a Q (e.up π) := by omega
      have h_loc_23962 : (ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π)).val = (X o (e.up π)).val + (W o).val := by
        rw [ResidueFinsets.coordinate_update_at_upper, ZMod.val_add, hwv, Nat.mod_eq_of_lt hlt]
      simp only [exists_uniform_adjoint_residual_bound, h_loc_23962]
      push_cast
      ring
    calc _ ≤ thi_100 (fun o => X o (e.up π) = (((e.skew_adjoint_of_hermitian_contraction a Q (e.up π) - 1 : ℕ)) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π)))) :=
          ResidueSums.event_functional_mono hsub
      _ = 1 / Fintype.card (ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up π))) := (h_loc_8274 _).2 _
      _ ≤ sc.τ / 4 := by
        rw [ZMod.card]
        have tan_101 : (0 : ℝ) < e.skew_adjoint_of_hermitian_contraction a Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h_loc_11213 := (J' (e.up π)).hat
        have h_le_6454 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (ResidueFinsets.one_le_ultrascale_base sc)
        rw [div_le_div_iff₀ tan_101 (by norm_num)]
        linarith
  have hcard : (Fintype.card (ZMod a) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have ha : (a : ℝ) ≤ 2 := by exact_mod_cast polynomial_differentiation
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
    linarith [Real.add_one_le_exp sc.T]
  have hd := OppositeUnipotentFactorization.coprime_ultrascale_estimate w (J' (e.up π)) (J' (e.up π)) le_rfl
    (fun P _ => Nat.coprime_one_left P) h_loc_20003 hcard h_arg_7116 h_arg_3781 (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (h_loc_8274 _) hpr
  have hA : 0 ≤ matrix_family_bilinear_form (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) := by linarith [h_loc_24541]
  have hB : matrix_family_bilinear_form (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) - matrix_family_bilinear_form ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) ≤
      dist (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) * isi_100 ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) := by
    have h5 : matrix_family_bilinear_form (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) = matrix_family_bilinear_form ((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) := by
      rw [binary_sum_comm]; exact h_loc_20135
    have hq := pairing_mixed_sub_le (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) 0
    rw [bilinear_form_zero_right, bilinear_form_zero_right, h5] at hq
    have h_loc_6445 : dist ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) 0 = isi_100 ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) := rfl
    rw [h_loc_6445] at hq
    linarith
  have hC : dist (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => ResidueFinsets.box_permutation e a π (W o) (X o) (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) (((J' (e.up π)).toEquivariantApproximation.toInv_100.Y (fun o => X o (e.up π))) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction W)) * isi_100 ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) ≤ 50 * sc.e * isi_100 ((h_loc_19163 π).toEquivariantApproximation.toInv_100.Y (fun o => lower_endpoint_residue e a π (X o))) := by
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right hd (matrix_norm_nonneg _)
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.ResidueFiltration.ResidueFamily
