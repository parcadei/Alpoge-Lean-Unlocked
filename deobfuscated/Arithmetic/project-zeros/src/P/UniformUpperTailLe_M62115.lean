module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SiegelUniformizationFstOfProd_M63204
public import P.FiltrationEstimateOfIndep_M18884
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.CombineResidueCoordinatesBijective_M33401
public import P.BoundedFamilyComparison_M48861
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SiegelUniformizationCompEquiv_M37323
public import P.RationalUltrascale_M24752
public import P.IndependentPairApproximation_M17583
public import P.EntropyLeLogCardOfLoc_M03106
public import P.IndexedPresentationEstimate_M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularMeasure_11.LocalResidueMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : com_125.FlatUltrafilterModel)

private theorem local_observable_card_bound {sc : RationalUltrascale} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) (J' : w.InvariantPairApproximation sc q' a) {Δ : Type} [Fintype Δ] {c : characteristic_locus → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : characteristic_locus → ZMod q'} (hX' : siegel_uniformization_1 X')
    (h_cont_87 : Indep X' c) (κ : Δ → ℤ) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {τ₀ : ℝ} (h_loc_6163 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound X o ≠ κ (c o) + exists_uniform_adjoint_residual_bound X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction c) (J'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction c) ≤
      50 * sc.e + 4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_ne_zero_449 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c))
        (w.A.map_105 P (J'.Y X') ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c)) ≤ 2 * sc.e + 4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names X hX
    have n₂ : sc.ω.hol_101 sc.e _ := J'.names X' hX'
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_6114 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_loc_19448) (Nat.cast_nonneg _)).trans sc.log_bound_eq
    obtain ⟨E', h_loc_19829, h_exists_54, hle_121, -⟩ := independent_shift_estimate hX' h_cont_87 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_loc_2278 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_449]
      push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      linarith only [h_mem_1963, J'.hat]
    obtain ⟨E, h_loc_18443⟩ : ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_loc_20222 := Indep.finite_polynomial_system_estimate h_loc_19829 h_exists_54 (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have h_loc_22855 : siegel_uniformization_1 E := by rw [h_loc_18443]; exact h_loc_20222.1
    have h_loc_13119 : modular_event_bound (sc.τ / 10) E (fun o => κ (c o) + exists_uniform_adjoint_residual_bound X' o) := by
      refine ⟨h_loc_22855, ?_⟩
      refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono (A := fun ω => E ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (fun o => κ (c o) + exists_uniform_adjoint_residual_bound X' o) ω)
        (B := fun ω => E' ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [derivation_residue_set] at hB ⊢
      rw [h_loc_18443]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, h_loc_16118⟩ := J.invariant_pair_prime_approximation w hX P hP
    have h_ne_zero_84 : modular_event_bound (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + exists_uniform_adjoint_residual_bound X' o) := modular_event_bound.prime_power_lift_compatibility h_loc_16118 hpr
    have eva_108 : thi_100 (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (modular_event_bound.approximation_disagreement_bound h_ne_zero_84 h_loc_13119).trans (by linarith)
    have hcf := w.uniformization_error_bound P J.concatenate_intervals J.le_one (modular_event_bound.eventually_norm_sub_fderiv_le_second_variable h_loc_16118) h_loc_22855 eva_108 h_loc_6163 h_le_6114
    have h_loc_1873 : modular_event_bound sc.τ E' (exists_uniform_adjoint_residual_bound X') := ⟨h_loc_19829, by linarith⟩
    have d₁ := h₁ E₀ (modular_event_bound.mono h_loc_16118 (by linarith))
    have d₂ := h₂ E' h_loc_1873
    have hcone : w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c = w.con_100 P sc.n a E' ⊞₂ witt_lift_matrix_condition (w.A.res P) c := by
      simp only [FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
      rw [← (w.core P).map_valuation_matrix_of_loc hc, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have hs := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.concatenate_intervals
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_19829 h_exists_54
      simp only [one_smul] at hs
      rw [h_loc_18443]
      exact hs
    rw [residue_map_valuation_matrix P hc]
    calc dist (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.A.map_105 P (J'.Y X') ⊞₂ witt_lift_matrix_condition (w.A.res P) c)
        ≤ dist (w.A.map_105 P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.con_100 P sc.n a E₀ ⊞₂ witt_lift_matrix_condition (w.A.res P) c) +
          dist (w.con_100 P sc.n a E₀ ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c) +
          dist (w.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) c) (w.A.map_105 P (J'.Y X') ⊞₂ witt_lift_matrix_condition (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * exists_uniform_approximation_exponent (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := entropy_le_log_card_of_loc hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.hundred_le_thirtieth_power]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.cubic_splitting_bound]
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have hF0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction c).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w hc hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_loc_22551
  linarith


end ExtendedRiemannHypothesis_1.ModularMeasure_11.LocalResidueMeasures

namespace ExtendedRiemannHypothesis_1.ModularMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_foldr_le_sum_dist {A : DenseRationalPlaceSystem} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_sum_le_sum_dist {A : DenseRationalPlaceSystem} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_le_sum_dist _ _ _

theorem combine_residues_padic_condition {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] :
    padic_coefficient_condition (fun z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) => combine_residue_families_1 z.1 z.2) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) // combine_residue_families_1 z.1 z.2 = c} ≃ (∀ α, ZMod (Q α)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun α => c α - ((b α).val : ZMod (Q₀ α)), b), by
        funext α; simp [combine_residue_families_1]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        ext α <;> simp [combine_residue_families_1]
      right_inv := fun b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem padic_condition_add_cast (M m : ℕ) [NeZero M] [NeZero m] :
    padic_coefficient_condition (fun z : ZMod M × ZMod m => z.1 + ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 + ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private def pi_zmod_prod_equiv (Q₀ Q : σ → ℕ) : (∀ α, ZMod (Q₀ α) × ZMod (Q α)) ≃ (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) where
  toFun f := (fun α => (f α).1, fun α => (f α).2)
  invFun p := fun α => (p.1 α, p.2 α)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniform_upper_tail_le {M m : ℕ} [NeZero M] (hmM : m ≤ M) {W : characteristic_locus → ZMod M} (hW : siegel_uniformization_1 W) :
    thi_100 (fun o => M - m ≤ (W o).val) ≤ (m : ℝ) / M := by
  classical
  have h := Ari_102.number_field_zeta_condition.ResidueDistributions.event_probability_le_card_ratio hW (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
  have hc : (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val).card ≤ m := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
      (t := Finset.Ico (M - m) M) ZMod.val (fun c hc => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hc, ZMod.val_lt c⟩) (ZMod.val_injective M).injOn
    simpa [Nat.card_Ico, Nat.sub_sub_self hmM] using this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.card] at h
  refine h.trans ?_
  gcongr

theorem invariant_family_modulus_comparison (_hT : modular_divisibility_data_condition_1 sc) (h_arg_1817 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q₀ Q : σ → ℕ}
    [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (a α))
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α)) :
    SquareCornerBounds (square_corner_bounds_map 1 Prod.fst (exi_108 _ (combine_residues_padic_condition (Q₀ := Q₀) (Q := Q)) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100)))
      (square_corner_bounds_map 1 Prod.fst (exi_108 Prod.snd snd_projection_condition (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
      (Fintype.card σ * (50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) := by
  intro Z int_109
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have h_loc_10516 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have integral_base_eq : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hU : siegel_uniformization_1 fun ω α => ((Z ω).1 α, (Z ω).2 α) :=
    siegel_uniformization_1.comp int_109 (PrimeLocalAnalysis.uniform_fibers_of_equiv (pi_zmod_prod_equiv Q₀ Q).symm)
  obtain ⟨hV1, h_loc_23300⟩ := joint_iff_marginals_and_independence.1 hU
  have h_le_4685 : ∀ α, siegel_uniformization_1 fun ω => (Z ω).1 α := fun α => (uniform_pair_iff.1 (hV1 α)).1
  have hbu : ∀ α, siegel_uniformization_1 fun ω => (Z ω).2 α := fun α => (uniform_pair_iff.1 (hV1 α)).2.1
  have h_le_6269 : ∀ α, Indep (fun ω => (Z ω).1 α) (fun ω => (Z ω).2 α) := fun α => (uniform_pair_iff.1 (hV1 α)).2.2
  have h_loc_20584 : ∀ α, siegel_uniformization_1 fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    siegel_uniformization_1.comp (hV1 α) (padic_condition_add_cast (Q₀ α) (Q α))
  have h_loc_969 : ∀ α, Q α ≤ Q₀ α := fun α => by
    have h1 : (Q α : ℝ) ≤ Q α * sc.T ^ 4 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans (hQ α)
  have h_loc_19636 : ∀ α, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1 α))
      ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1 α)) ≤
      50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := fun α => by
    have hcard : (Fintype.card (ZMod (Q₀ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      have h_ne_zero_368 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [← Real.exp_log h_ne_zero_368]
      refine Real.exp_le_exp.2 ((h_le_32 α).trans ?_)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_loc_6163 : 2 * (sc.T ^ 4)⁻¹ + sc.τ ≤ 1 / 2 := by
      have he := sc.ramification_index_pos
      have he1 := sc.ultrascale_error_le
      have hτ := sc.tau_eq_1
      have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : (sc.e / sc.T) ^ 4 ≤ 1 / 100 := by
        have h3 : sc.e / sc.T ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1 (by norm_num)
          _ ≤ 1 / 100 := by rw [pow_one]; exact h3
      have h4 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
        rw [inv_le_comm₀ integral_base_eq (by norm_num)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_loc_10516 4]
      linarith
    have hpr : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) o ≠
        (fun c : ZMod (Q₀ α) => (c.val : ℤ)) ((Z o).1 α) + exists_uniform_adjoint_residual_bound (fun ω => (Z ω).2 α) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
      refine (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono (B := fun o => Q₀ α - Q α ≤ ((Z o).1 α).val) fun o h => ?_).trans
        ((uniform_upper_tail_le (h_loc_969 α) (h_le_4685 α)).trans ?_)
      · by_contra hlt
        push Not at hlt
        apply h
        have hb : (((Z o).2 α).val : ℕ) < Q α := ZMod.val_lt _
        have hb' : ((((((Z o).2 α).val : ℕ) : ZMod (Q₀ α))).val) = ((Z o).2 α).val :=
          ZMod.val_cast_of_lt (lt_of_lt_of_le hb (h_loc_969 α))
        simp only [exists_uniform_adjoint_residual_bound]
        rw [ZMod.val_add_of_lt (by rw [hb']; omega), hb']
        push_cast
        ring
      · have h_ne_zero_368 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_le_iff₀ h_ne_zero_368]
        have h5 : (Q α : ℝ) ≤ (sc.T ^ 4)⁻¹   * Q₀ α := by
          rw [inv_mul_eq_div, le_div_iff₀    integral_base_eq]; exact hQ α
        nlinarith [inv_nonneg.2 integral_base_eq.le]
    exact LocalResidueMeasures.local_observable_card_bound w (J₀ α) (J α) (h_le_4685 α).1 hcard (hbu α) (h_le_6269 α).symm
      (fun c : ZMod (Q₀ α) => (c.val : ℤ)) (h_loc_20584 α) h_loc_6163 hpr
  have h_loc_17559 : joint_observable_condition fun α ω => (Z ω).1 α := characteristic_family_postcomp h_loc_23300 fun α => Prod.fst
  have h_le_891 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1 α) := by
    have h := iterate_reindex w.A.toNormalizedMeasureAction ⟨(2 : ℚ), by norm_num, by norm_num⟩ h_loc_17559 (fun α => (h_le_4685 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold com_125.exists_iterate_close_to_constant
    refine finset_sum_character_congr_1 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1 α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      bou_100 (fun ω => ((Z ω).1 α, (Z ω).2 α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1 α)) := fun α =>
    ⟨projection_action_eq_zero_of_loc _ (h_le_4685 α).1, (bounded_parameter_set_of_loc (h_le_4685 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hJ₀ : ∀ α, ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      bou_100 (fun ω => ((Z ω).1 α, (Z ω).2 α))
        ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) := fun α =>
    ⟨(J₀ α).toEquivariantApproximation.mean _ (h_loc_20584 α), ((J₀ α).toEquivariantApproximation.fix _ (h_loc_20584 α)).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]⟩
  have blo_104 : ∀ α, ((J α).Y (fun ω => (Z ω).2 α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      bou_100 (fun ω => ((Z ω).1 α, (Z ω).2 α)) ((J α).Y (fun ω => (Z ω).2 α)) := fun α =>
    ⟨(J α).toEquivariantApproximation.mean _ (hbu α), ((J α).toEquivariantApproximation.fix _ (hbu α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have tendsto_inv_pow_at_top_zero := filtration_estimate_of_indep h_loc_23300 hJ₀ hF
  have r1 := filtration_estimate_of_indep h_loc_23300 blo_104 hF
  change dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1))
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y (fun ω => (Z ω).2 α)) ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1)) ≤ _
  rw [one, h_le_891, tendsto_inv_pow_at_top_zero.1, r1.1]
  refine (dist_finset_sum_le_sum_dist _ _ _).trans ?_
  calc ∑ α ∈ Finset.univ, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1 α))
        ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (Z ω).1 α))
      ≤ ∑ _α : σ, (50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
        Finset.sum_le_sum fun α _ => h_loc_19636 α
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ExtendedRiemannHypothesis_1.ModularMeasure_11
