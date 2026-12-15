module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341
public import P.ExistsUniformPairApproximationBound_M60352
public import P.BoxResidueShift_M03469
public import P.RescaledIntervalsEqMin_M58647
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EquivariantBijectionTransfer_M27969
public import P.SumCharacterSplit_M03621
public import P.DistLeOfObservableFamilyClose_M80661
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.BoundedAndZeroSmul_M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueClasses

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

section Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem concatenate_capped_root (K : σ → RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (scale_root_certificates_1 θ K α).concatenate_intervals h η = fun m μ => min (root_window_weight h η K α m μ) θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, scale_root_certificates_1, root_window_weight]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem concatenate_eq_root_weight_sub {K P : σ → RootEnumerationCertificate} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).concatenate_intervals h η = fun m μ => root_window_weight h η K α m μ - θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, root_window_weight]
  split_ifs
  · exact (hKP α j _).symm
  · simp

omit [Fintype σ] [DecidableEq σ] in
private theorem affine_relations_scale_certificates {K : σ → RootEnumerationCertificate} {θ : ℝ≥0} {m : ℕ} {k₀ k₁ : ℤ} (hK : ∀ α, (K α).AffineRelationSystem m k₀ k₁) (α : σ) :
    (scale_root_certificates_1 θ K α).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hK α
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [scale_root_certificates_1]
    exact min_le_min_right θ (ha k hij)
  · simp only [scale_root_certificates_1]
    exact (min_le_left _ _).trans (hle j k)
  · simp [scale_root_certificates_1, hz j k hj]
  · refine hs j k fun h0 => eva_108 ?_
    simp [scale_root_certificates_1, h0]

omit [Fintype σ] [DecidableEq σ] in
private theorem modular_scale_estimate_1 {T lo U : ℝ} (hT : 10 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, NeZero (Q α)) ∧ ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧
      Real.log (Q α) ≤ U - 10 * Real.log T := by
  have adj_101 : 0 < T := by linarith
  have h_loc_4601 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_ne_zero_1243 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log adj_101]
  refine ⟨fun α => ⌈Real.exp (max lo (Real.log (q α) + 10 * Real.log T))⌉₊,
    fun α => ⟨(Nat.ceil_pos.2 (Real.exp_pos _)).ne'⟩, fun α => ?_⟩
  set L := max lo (Real.log (q α) + 10 * Real.log T) with hL
  show (q α : ℝ) * T ^ 10 ≤ (⌈Real.exp L⌉₊ : ℝ) ∧ lo ≤ Real.log (⌈Real.exp L⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ U - 10 * Real.log T
  have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hlq : 0 ≤ Real.log (q α) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have number_field_polynomial_4 : Real.exp L ≤ ⌈Real.exp L⌉₊ := Nat.le_ceil _
  have double_block_equiv_1 : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_loc_6471 : Real.log (q α) + 10 * Real.log T ≤ L := le_max_right _ _
  have h_le_7779 : lo ≤ L := le_max_left _ _
  have h_lt_325 : 0 ≤ L := le_trans (by linarith) h_loc_6471
  have h_le_5400 : 1 ≤ Real.exp L := Real.one_le_exp h_lt_325
  have hLU : L ≤ U - 10 * Real.log T - Real.log 2 := max_le (by linarith) (by linarith [h_mem_2319 α])
  refine ⟨?_, ?_, ?_⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log tan_101, h_ne_zero_1243]
      _ ≤ Real.exp L := Real.exp_le_exp.2 h_loc_6471
      _ ≤ _ := number_field_polynomial_4
  · calc lo ≤ L := h_le_7779
      _ = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) number_field_polynomial_4
  · calc Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ Real.log (2 * Real.exp L) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) number_field_polynomial_4) (by linarith)
      _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ U - 10 * Real.log T := by linarith

private theorem cast_pair_approximation_projection {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.InvariantPairApproximation sc Q a) : (hab ▸ J : w.InvariantPairApproximation sc Q b).toEquivariantApproximation.toInv_100 = J.toEquivariantApproximation.toInv_100 := by
  subst hab
  rfl

private def admissible_scale_index_equiv (Q : σ ⊕ σ → ℕ) :
    (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) ≃ ∀ s, ZMod (Q s) :=
  (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)).symm

private theorem polar_cone_family_estimate {w : com_125.FlatUltrafilterModel} {Q P : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (P s)]
    (F : ∀ s, Inv_100 w (ZMod (Q s))) (hN : ∀ s (X : characteristic_locus → ZMod (Q s)), siegel_uniformization_1 X → mem_polar_cone_1 ((F s).Y X))
    {y : Inv_100 w (∀ s, ZMod (P s))} {δ : ℝ} (h : Le combine_residue_families_1 (Inv_100.wei_100 F) y δ) :
    Le (box_residue_shift (Q := fun i => Q (Sum.inr i)) (P := P)) (Inv_100.wei_100 fun i => F (Sum.inr i)) y δ := by
  classical
  have h_bij_2 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a => box_residue_shift (Q := fun i => Q (Sum.inr i)) (P := P) a d := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inr i)).val : ZMod (Q (Sum.inr i))), ?_⟩⟩
    · funext i
      have := congrFun hab i
      simp only [box_residue_shift] at this
      exact add_right_cancel this
    · funext i
      simp [box_residue_shift]
  have h_loc_11060 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a : (∀ i, ZMod (Q (Sum.inl i))) =>
        fun i => a i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))), ?_⟩⟩
    · funext i
      exact add_right_cancel (congrFun hab i)
    · funext i
      simp
  let act' : (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) → (∀ s, ZMod (P s)) →
      (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) := fun a d =>
    (box_residue_shift (Q := fun i => Q (Sum.inr i)) (P := P) a.1 d,
      fun i => a.2 i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))))
  have h_bij_3 : ∀ d, Function.Bijective fun a => act' a d := fun d => (h_bij_2 d).prodMap (h_loc_11060 d)
  have hcomm : ∀ a d, admissible_scale_index_equiv Q (act' a d) = combine_residue_families_1 (admissible_scale_index_equiv Q a) d := by
    intro a d
    funext s
    cases s <;> rfl
  have h2 := FiniteModelMeasure.equivariant_bijection_transfer h (PrimeLocalAnalysis.uniform_fibers_of_equiv (admissible_scale_index_equiv Q)) h_bij_3 hcomm
  have h3 := invariant_product_action (h_loc_16278 := box_residue_shift (Q := fun i => Q (Sum.inr i)) (P := P)) h_bij_2 (fun _ _ => rfl) h2
  have h4 : SquareCornerBounds (push (exi_108 (admissible_scale_index_equiv Q) (PrimeLocalAnalysis.uniform_fibers_of_equiv (admissible_scale_index_equiv Q)) (Inv_100.wei_100 F)))
      (Inv_100.wei_100 fun i => F (Sum.inr i)) 0 := by
    intro A hA
    obtain ⟨U, hU, hme_110⟩ := exists_independent_subset_rank_bound (∀ i, ZMod (Q (Sum.inl i))) hA.1
    have hAU : siegel_uniformization_1 (exi_114 A U) := uniform_pair_iff.2 ⟨hA, hU, hme_110.symm⟩
    rw [push_family_apply_1 _ A U hAU]
    have int_109 : siegel_uniformization_1 fun o => admissible_scale_index_equiv Q (exi_114 A U o) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv hAU (admissible_scale_index_equiv Q)
    have hZ' := (joint_iff_marginals_and_independence (E := fun s o => admissible_scale_index_equiv Q (exi_114 A U o) s)).1 int_109
    obtain ⟨K, hK, hmem, hKN⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hZ'.2
      (x := fun s => (F s).Y fun o => admissible_scale_index_equiv Q (exi_114 A U o) s)
      (fun s => ⟨hN s _ (hZ'.1 s), (F s).fix _ (hZ'.1 s)⟩)
    have hsplit := sum_character_split hK hmem
    have hL : (Inv_100.wei_100 fun i => F (Sum.inl i)).Y U ∈ K := sum_mem_pairing_cone hK _ fun i => hmem (Sum.inl i)
    have h_loc_4656 := (Inv_100.wei_100 fun i => F (Sum.inl i)).fix U hU
    have h_loc_6994 := (Inv_100.wei_100 fun i => F (Sum.inr i)).fix A hA
    have hY : (exi_108 (admissible_scale_index_equiv Q) (PrimeLocalAnalysis.uniform_fibers_of_equiv (admissible_scale_index_equiv Q)) (Inv_100.wei_100 F)).Y (exi_114 A U) =
        (Inv_100.wei_100 fun i => F (Sum.inl i)).Y U ⊞₂ (Inv_100.wei_100 fun i => F (Sum.inr i)).Y A := hsplit
    rw [hY, filtration_add_independent hme_110 (FiniteMeasureModels.random_variable_relation_refl A) (hKN _ hL) h_loc_4656 h_loc_6994, WeightFiltrationSplitting.filtration_map_eq_self h_loc_6994,
      dist_self]
  simpa using action_bound_of_square_error h3 h4

end Helpers

theorem exists_root_comparison_threshold : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → RootEnumerationCertificate} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ BasePointFreeForms S₁ hle_112 s : ℝ} (θ : ℝ≥0) (u : Inv_100 w (∀ α, ZMod (q α))),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AffineRelationSystem m k₀ k₁) → (∀ α, (P' α).AffineRelationSystem m k₀ k₁) → (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η K α),
      SquareCornerBounds u (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (ε * Real.sqrt (Fintype.card σ))) →
    cartier_image_condition u R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η K) u lo U δ →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (q₁ α) (root_window_weight h η P' α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 u (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))) →
    dist_le_of_observable_family_close u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    SeparatedScaleBounds BasePointFreeForms S₁ hle_112 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ BasePointFreeForms / 10 ^ 9 →
    (∀ (PolynomialSubstitution_20 : σ → ℕ) [∀ i, NeZero (PolynomialSubstitution_20 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ PolynomialSubstitution_20 i) →
        (∀ i, lo ≤ Real.log (PolynomialSubstitution_20 i) ∧ Real.log (PolynomialSubstitution_20 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.InvariantPairApproximation sc (PolynomialSubstitution_20 i) (root_window_weight h η P i),
          Le box_residue_shift (Inv_100.wei_100 fun i => (J i).toEquivariantApproximation.toInv_100) (prime_power_residue_family_condition.invariant_siegel_sum θ qx u)
            ((δ + prime_power_residue_family_condition.neg_mul_error_bound sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ BasePointFreeForms S₁ hle_112 s θ u
    hT _ hSup hK _ hP h_mem_1135 h_le_5931 hKP _ hcard hUT hlo _ coordinate_height_bound_one h_mem_2319 bounded_integral_weighted_coeff h_loc_6467 _ h_arg_5885 _ h_ne_zero_406 _ _ _ _ h_loc_18341 _ _ _ _ _ _ _ _ _ _ PolynomialSubstitution_20 _ h_mem_811
    h_arg_4860 J
  have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have ten_101 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ pol_110
  have h_loc_19407 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [h_loc_6467 α]
  have hp : ∀ α m μ, root_window_weight h η K α m μ ≤ 1 := by
    intro α j μ
    simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals]
    split_ifs
    · exact (hK α).2.1 _ _
    · exact zero_le_one
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q' α) (root_window_weight h η K α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => min (root_window_weight h η K α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => root_window_weight h η K α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) ((1 / 2 : ℝ≥0) • root_window_weight h η K α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) ((1 / 2 : ℝ≥0) • (root_window_weight h η K α + fun m μ => min (root_window_weight h η K α m μ) θ))) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) ((1 / 2 : ℝ≥0) • (root_window_weight h η K α + fun m μ => root_window_weight h η K α m μ - θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hSup (K α) (hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← concatenate_capped_root K θ h η α]
      exact (hSup _ (affine_relations_scale_certificates hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← concatenate_eq_root_weight_sub hKP h η α]
      exact (hSup (P α) (hP α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [root_window_weight]
      rw [← matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_smul]
      exact (hSup _ (matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.affine_relations_scale_1 (hK α) (by norm_num))).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [root_window_weight]
      rw [← matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.concatenate_half_add_min]
      exact (hSup _ (matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.affine_relations_average (hK α) (matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
    · simp only [root_window_weight]
      rw [← matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.concatenate_half_add_sub]
      exact (hSup _ (matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.affine_relations_average (hK α) (matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates.affine_relation_system_scale (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
  have hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc (qx α) (fun m μ => root_window_weight h η K α m μ - θ), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α
    rw [← concatenate_eq_root_weight_sub hKP h η α]
    have hq3 : (0 : ℝ) < q₃ α := Nat.cast_pos.2 (NeZero.pos _)
    have h_loc_12155 : (q₃ α : ℝ) ≤ qx α :=
      calc (q₃ α : ℝ) ≤ q₃ α * sc.T ^ c := le_mul_of_one_le_right hq3.le (ten_101 c)
        _ ≤ q₁' α := h_ne_zero_406 α
        _ ≤ q₁' α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (ten_101 10)
        _ ≤ qx α := h_arg_5885 α
    have hxq : (qx α : ℝ) ≤ q α :=
      calc (qx α : ℝ) ≤ qx α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (ten_101 10)
        _ ≤ q α := h_loc_6467 α
    have l1 := Real.log_le_log hq3 h_loc_12155
    have exists_square_decomposition_of_quartic := Real.log_le_log (hq3.trans_le h_loc_12155) hxq
    exact (hSup (P α) (hP α)).2 (qx α) ((bounded_integral_weighted_coeff α).trans l1) (by linarith [h_mem_2319 α])
  have hA := prime_power_residue_family_condition.ultrascale_weight_estimate hT hσ hUT h_le_5931 h_mem_1135 hp h_loc_19407 h_mem_2319 u hex hcell h_loc_18341
  obtain ⟨QL, h_arg_14108, h_loc_23428⟩ := modular_scale_estimate_1 h_ne_zero_1243 hlo h_mem_2319
  have h_loc_16886 := hex QL (fun i => (h_loc_23428 i).1) (fun i => ⟨(h_loc_23428 i).2.1, by linarith [(h_loc_23428 i).2.2]⟩)
  have hPe : ∀ i, root_window_weight h η P i = fun m μ => root_window_weight h η K i m μ - θ := fun i => concatenate_eq_root_weight_sub hKP h η i
  let h_loc_6438 : ∀ i, w.InvariantPairApproximation sc (PolynomialSubstitution_20 i) (fun m μ => root_window_weight h η K i m μ - θ) := fun i => hPe i ▸ J i
  let J' : ∀ s, w.InvariantPairApproximation sc (Sum.elim QL PolynomialSubstitution_20 s) (Sum.elim (fun α m μ => min (root_window_weight h η K α m μ) θ)
      (fun α m μ => root_window_weight h η K α m μ - θ) s) := fun s =>
    match s with
    | Sum.inl i => (h_loc_16886 i).2.1.some
    | Sum.inr i => h_loc_6438 i
  have h1 := hA (Sum.elim QL PolynomialSubstitution_20)
    (fun s => match s with
      | Sum.inl i => (h_loc_23428 i).1
      | Sum.inr i => h_mem_811 i)
    (fun s => match s with
      | Sum.inl i => (h_loc_23428 i).2
      | Sum.inr i => h_arg_4860 i) J'
  have hN : ∀ s (X : characteristic_locus → ZMod (Sum.elim QL PolynomialSubstitution_20 s)), siegel_uniformization_1 X → mem_polar_cone_1 ((J' s).toEquivariantApproximation.toInv_100.Y X) := by
    intro s X hX
    exact mem_polar_cone_of_action_eq_zero ((J' s).toEquivariantApproximation.toInv_100.mean X hX)
  have h2 := polar_cone_family_estimate (fun s => (J' s).toEquivariantApproximation.toInv_100) hN h1
  have extended_function_family : (fun i => (J' (Sum.inr i)).toEquivariantApproximation.toInv_100) = fun i => (J i).toEquivariantApproximation.toInv_100 :=
    funext fun i => cast_pair_approximation_projection (hPe i) (J i)
  rw [extended_function_family] at h2
  refine family_le_mono h2 (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have neg_three_quarters_lt_im : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueClasses
