module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ProjectiveResidueClass_M50558
public import P.MeasureOrLe_M30309
public import P.LexProductLeInvSq_M94218
public import P.FixedPairDecompositionBound_M01824

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeMeasureProduct

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

open ExtendedRiemannHypothesis_1.PrimeResidueMeasure_3

section coprime_plane_polynomial_conditions

variable {w : com_125.FlatUltrafilterModel} {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

private theorem pair_approximation_family_bound {sc : RationalUltrascale} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) {B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q} (hB : siegel_uniformization_1 B) {K : ℝ} (hK : 0 < K)
    (hF : denominator_growth_condition K Q) {b : ℤ} (hb : |b| ≤ 2) {τ' err : ℝ}
    (hτ' : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ')
    (hP : ∀ E' : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, modular_event_bound τ' (E' α) (exists_uniform_adjoint_residual_bound fun o => exists_unique_controlled_labelling b (B o) α)) →
        dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J α.2).Y (fun o => exists_unique_controlled_labelling b (B o) α)))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.con_100 P sc.n a (E' α)) ≤ err)
    (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)) (hE : prime_power_residue_condition_1 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.map_105 P ((siegel_family_of_pair_approximations (κ := κ) J (some b)).Y B))
        ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
          optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b))) ≤ err ∧
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
          optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  classical
  have h_loc_19829 : siegel_uniformization_1 fun o α =>
      exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hE.1 (Equiv.ofBijective _ (controlled_labelling_bijective (κ := κ)
      (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b))
  have h_loc_11213 : ∀ α : NormalizedWeightCoordinates κ m, modular_event_bound τ' (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b
      (fun β => E β o) α) (exists_uniform_adjoint_residual_bound fun o => exists_unique_controlled_labelling b (B o) α) := fun α =>
    ⟨(joint_iff_marginals_and_independence.1 h_loc_19829).1 α, (bounded_shift_probability hK hF hb hB hE α.1 α.2).trans (hτ' α.2)⟩
  have hd := hP _ h_loc_11213
  obtain ⟨𝒦, h_arg_10716, hmem, hIn⟩ := exists_pairing_cone_filtration (w := w) h7 (J 0).concatenate_intervals h_loc_19829
  have local_valuation_transfer_of_variable_family := uniformization_residue_labels h7 (J 0).concatenate_intervals b E h_loc_19829 h_arg_10716 hmem
  have hcone : (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.con_100 P sc.n a
      (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) =
      (w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        sum_filtration_increments (w.sys P h7) sc.n a
          (fun o => exists_unique_controlled_labelling (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) := by
    rw [Core.map_finset_sum_2]
    refine finset_sum_character_congr_1 fun α _ => ?_
    rw [Core.map_nnreal_smul]
    simp only [FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [local_valuation_transfer_of_variable_family, ← hcone]
    exact hd
  · rw [local_valuation_transfer_of_variable_family]
    exact mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (hIn _ (h_arg_10716.finset_sum_mem_cone fun α _ => h_arg_10716.smul _ _ (hmem α)))

private theorem invariant_pair_approximation_bound_1 {sc : RationalUltrascale} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) {B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q} {τ' err : ℝ} (hτ' : sc.τ ≤ τ')
    (hP : ∀ E' : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, modular_event_bound τ' (E' α) (exists_uniform_adjoint_residual_bound fun o => bounded_residue_data (B o) α)) →
        dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J (Fin.rev α.2)).Y (fun o => bounded_residue_data (B o) α)))
          (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.con_100 P sc.n a (E' α)) ≤ err)
    (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)) (hE : prime_power_residue_condition_1 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.map_105 P ((siegel_family_of_pair_approximations (κ := κ) J none).Y B))
        ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
          optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none)) ≤ err ∧
      (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
          optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  classical
  set σ : NormalizedWeightCoordinates κ m ≃ NormalizedWeightCoordinates κ m := Equiv.prodCongr (Equiv.refl (Fin κ)) Fin.revPerm with hσ
  have h_loc_19829 : siegel_uniformization_1 fun o (α : NormalizedWeightCoordinates κ m) => E (α.1, Fin.rev α.2) o := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hE.1 (Equiv.arrowCongr σ (Equiv.refl (ZMod ((P : ℕ) ^ sc.n))))
    convert h using 1
    funext o α
    simp [hσ, Equiv.arrowCongr, Fin.revPerm]
    rfl
  have h_loc_22855 : ∀ α, siegel_uniformization_1 (E α) := fun α => (joint_iff_marginals_and_independence.1 hE.1).1 α
  have h_loc_11213 : ∀ α : NormalizedWeightCoordinates κ m, modular_event_bound τ' (E (α.1, Fin.rev α.2)) (exists_uniform_adjoint_residual_bound fun o => bounded_residue_data (B o) α) := fun α =>
    ⟨h_loc_22855 _, (hE.2 (α.1, Fin.rev α.2)).trans hτ'⟩
  have hd := hP _ h_loc_11213
  obtain ⟨𝒦, h_arg_10716, hmem, hIn⟩ := exists_pairing_cone_filtration (w := w) h7 (J 0).concatenate_intervals h_loc_19829
  have local_valuation_transfer_of_variable_family := filtration_sum_mem_cone h7 (J 0).concatenate_intervals E h_loc_22855 h_arg_10716 hmem
  have hcone : (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.con_100 P sc.n a
      (E (α.1, Fin.rev α.2))) =
      (w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        sum_filtration_increments (w.sys P h7) sc.n a (E (α.1, Fin.rev α.2))) := by
    rw [Core.map_finset_sum_2]
    refine finset_sum_character_congr_1 fun α _ => ?_
    rw [Core.map_nnreal_smul]
    simp only [FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [local_valuation_transfer_of_variable_family, ← hcone]
    exact hd
  · rw [local_valuation_transfer_of_variable_family]
    exact mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (hIn _ (h_arg_10716.finset_sum_mem_cone fun α _ => h_arg_10716.smul _ _ (hmem α)))

end coprime_plane_polynomial_conditions

private theorem one_le_ultrascale_height (sc : RationalUltrascale) : 1 ≤ sc.Y := by
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h1 := (sc.exists_computable_growth_exponent P₀ hP₀).2
  have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P₀ hP₀
  linarith


theorem denominator_growth_of_scale : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q), siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 16) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)),
        prime_power_residue_condition_1 sc.τ E (fun α o => ((B o α).val : ℤ)) → ∀ v : Fin 3,
        dist (w.A.map_105 P ((siegel_family_of_pair_approximations (κ := κ) J (faithful_killing_representation v)).Y B))
            ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
              optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (faithful_killing_representation v))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 ∧
          (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
              optional_residue_weight (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (faithful_killing_representation v)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  refine ⟨20, ?_⟩
  intro w sc g h_le_4956 Θ hΘ h_loc_18456 κ m hm1 h_loc_10017 h_loc_6687 Q _ hF _ a J B hB
  classical
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have adj_101 : 0 < sc.T := by linarith
  have he0 := sc.ramification_index_pos
  have h_le_8048 : sc.e ≤ (sc.T ^ 20)⁻¹ := h_le_4956.log_terms_le_fractional_powers.1.1
  have h_mem_1684 : g.β⁻¹ ≤ sc.τ := h_le_4956.log_terms_le_fractional_powers.1.2
  have h_le_4907 := sc.tau_pos
  have h_ne_zero_1056 := g.beta_condition
  have theta_pow_le_scale_1 : Θ ≤ sc.T := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (by norm_num : (20 : ℕ) ≠ 0)).trans h_loc_18456
  have h_le_4108 : (m : ℝ) ≤ sc.T := h_loc_10017.trans theta_pow_le_scale_1
  have h_le_4833 : (κ : ℝ) ≤ sc.T := h_loc_6687.trans theta_pow_le_scale_1
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by simp [NormalizedWeightCoordinates]
  have h_loc_8506 : (0 : ℝ) ≤ κ := by positivity
  have hN2 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ 2 * sc.T ^ 2 := by
    rw [hcard]
    have : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have := mul_le_mul h_le_4833 this (by positivity) adj_101.le
    nlinarith
  have size_le_theta_pow : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2 := by
    have : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
    nlinarith
  have h_le_6811 : (m : ℝ) ≤ sc.G := h_le_4108.trans hle_120
  have h_loc_19907 : sc.T * (sc.T ^ 20)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have h_loc_1208 : (m : ℝ) * sc.e ≤ 1 :=
    (mul_le_mul h_le_4108 h_le_8048 he0.le adj_101.le).trans h_loc_19907
  have h_le_1907 := mul_tau_le_inv_pow hT he0.le h_le_8048 h_le_4907.le sc.tau_eq_1 h_le_4108
  set τ' : ℝ := (sc.T ^ 40)⁻¹ with h_arg_1740
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hττ' : sc.τ ≤ τ' := by nlinarith
  have hτ1 : 2 * τ' ≤ 1 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    have : τ' ≤ 100⁻¹ := by rw [h_arg_1740]; exact inv_anti₀ (by norm_num) this
    linarith
  set K : ℝ := (g.β * sc.T) ^ 20 with h_loc_10744
  have hK0 : 0 < K := by positivity
  have h_le_6275 : sc.τ ≤ 1 := by linarith
  have h_loc_24555 : 1 / K ≤ sc.τ := by
    have h1 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ h_ne_zero_1056 h_le_4907).1 h_mem_1684
    have h2 : 1 ≤ sc.τ⁻¹ := (one_le_inv₀ h_le_4907).2 h_le_6275
    have h3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right h_ne_zero_1056.le (by linarith)
    have h4 : g.β * sc.T ≤ K := le_self_pow₀ (by linarith) (by norm_num)
    rw [one_div]
    exact (inv_le_comm₀ hK0 h_le_4907).2 (by linarith)
  have hY := one_le_ultrascale_height sc
  have h_mem_426 : ∀ i, 2 / (Q i : ℝ) ≤ sc.τ / 5 := by
    intro i
    have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
    have h1 := (J i).hat
    have h2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hY
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have h_loc_12090 : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ' := by
    intro i
    have a1 : 2 / K ≤ 2 * sc.τ := by
      have : 2 / K = 2 * (1 / K) := by ring
      rw [this]; linarith
    have a2 := h_mem_426 i
    nlinarith
  have hwt : ∀ α : NormalizedWeightCoordinates κ m, (((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := fun α => by
    exact_mod_cast (tsub_le_self : (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) ≤ m)
  have h_loc_8274 : ∀ b : ℤ, ∀ α : NormalizedWeightCoordinates κ m, siegel_uniformization_1 fun o => exists_unique_controlled_labelling b (B o) α := fun b α =>
    (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.siegel_uniformization_comp_equiv hB (Equiv.ofBijective _ (controlled_labelling_bijective (κ := κ) (Q := Q) b)))).1 α
  have h_loc_24704 : ∀ α : NormalizedWeightCoordinates κ m, siegel_uniformization_1 fun o => bounded_residue_data (B o) α := fun α =>
    (joint_iff_marginals_and_independence.1 (FiniteMeasureModels.siegel_uniformization_comp_equiv hB (Equiv.ofBijective _ (residue_map_bijective (κ := κ) (Q := Q))))).1 α
  have M0 := fixed_pair_decomposition_bound (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => exists_unique_controlled_labelling (-1) (B o) α)
    (h_loc_8274 (-1)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 size_le_theta_pow h_le_6811 h_loc_1208
  have FreeGradedGenerators := fixed_pair_decomposition_bound (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => exists_unique_controlled_labelling (-2) (B o) α)
    (h_loc_8274 (-2)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 size_le_theta_pow h_le_6811 h_loc_1208
  have M2 := fixed_pair_decomposition_bound (w := w) hm1 (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α o => bounded_residue_data (B o) α) h_loc_24704 (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 size_le_theta_pow h_le_6811 h_loc_1208
  have h_loc_20222 : ((Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) + 1) * sc.e ≤ 1 / 48 := by
    have h_le_5742 : (144 : ℝ) ≤ sc.T ^ 18 := by
      have : (100 : ℝ) ^ 18 ≤ sc.T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
      have : (144 : ℝ) ≤ 100 ^ 18 := by norm_num
      linarith
    calc ((Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) + 1) * sc.e ≤ (3 * sc.T ^ 2) * (sc.T ^ 20)⁻¹ :=
          mul_le_mul (by nlinarith) h_le_8048 he0.le (by positivity)
      _ = 3 / sc.T ^ 18 := by field_simp
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product (2 * τ') sc.T := Real.sqrt_nonneg _
  have hlo_101 := total_error_le_rpow_1 hT he0.le h_le_8048 hN2 hm0 h_le_4108 matrix_comparison_of_local_data (lex_product_le_inv_sq hT)
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω M0 FreeGradedGenerators) M2) (by linarith) ?_
  rintro P _ ⟨⟨h0, h1⟩, h2⟩ h7 E hE v
  fin_cases v
  · have h := pair_approximation_family_bound (w := w) h7 J hB hK0 hF (b := -1) (by norm_num) h_loc_12090 h0 E hE
    exact ⟨h.1.trans hlo_101, h.2⟩
  · have h := pair_approximation_family_bound (w := w) h7 J hB hK0 hF (b := -2) (by norm_num) h_loc_12090 h1 E hE
    exact ⟨h.1.trans hlo_101, h.2⟩
  · have h := invariant_pair_approximation_bound_1 (w := w) h7 J hττ' h2 E hE
    exact ⟨h.1.trans hlo_101, h.2⟩

end ExtendedRiemannHypothesis_1.Filter.PrimeMeasureProduct
