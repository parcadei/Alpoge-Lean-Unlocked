module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341
public import P.ExistsUniformPairApproximationBound_M60352
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.ExistsBoundAfterMatrixMap_M59365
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

section h_arg_5400

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem exists_residue_moment_bounds {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (ζ : ResidueCellEstimate w sc n a) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) : ∃ ζ' : ResidueCellEstimate w sc n b, ζ'.toInv_100 = ζ.toInv_100 ∧ prime_power_residue_family_condition.ResidueMomentBounds ζ' := by
  subst hab
  exact ⟨ζ, rfl, hζ⟩

private theorem box_product_sum_type {w : com_125.FlatUltrafilterModel} {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, Inv_100 w (ZMod (Q s))) :
    SquareCornerBounds (exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
        (Inv_100.box (Inv_100.wei_100 fun i => F (Sum.inl i)) (Inv_100.wei_100 fun i => F (Sum.inr i)))) (Inv_100.wei_100 F) 0 := by
  intro X hX
  have hZ' := (joint_iff_marginals_and_independence (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨mem_polar_cone_of_action_eq_zero ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := sum_character_split hK hmem
  have hL : (exi_108 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
        (Inv_100.box (Inv_100.wei_100 fun i => F (Sum.inl i)) (Inv_100.wei_100 fun i => F (Sum.inr i)))).Y X =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (Inv_100.wei_100 F).Y X = prime_power_fiber_scaling_finset_sum Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit, dist_self]

end h_arg_5400

section h_arg_2162

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem clipped_window_eq_min (K : σ → RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (scale_root_certificates_1 θ K α).concatenate_intervals h η = fun m μ => min (root_window_weight h η K α m μ) θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, scale_root_certificates_1, root_window_weight]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem residual_window_eq_sub {K P : σ → RootEnumerationCertificate} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).concatenate_intervals h η = fun m μ => root_window_weight h η K α m μ - θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, root_window_weight]
  split_ifs
  · exact (hKP α j _).symm
  · simp

private lemma affine_relation_comp {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (eq_zero_of_rat_mul_integral : f 0 = 0) (hf1 : ∀ x, x ≤ 1 → f x ≤ 1) : RootEnumerationCertificate.AffineRelationSystem (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hf.comp_antitone (h1 k), fun j k => hf1 _ (h2 j k), fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp [h3 j k hj, eq_zero_of_rat_mul_integral]
  · exact h4 j k fun h => eva_108 (by simp [h, eq_zero_of_rat_mul_integral])

private lemma concatenate_intervals_comp (P : RootEnumerationCertificate) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (eq_zero_of_rat_mul_integral : f 0 = 0) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => f (P j k)) h η = fun j μ => f (RootEnumerationCertificate.concatenate_intervals P h η j μ) := by
  funext j μ
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs <;> simp [eq_zero_of_rat_mul_integral]

private lemma exists_nat_exp_le_log_le_1 (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ, 0 < Q ∧ Real.exp t ≤ Q ∧ Real.log Q ≤ t + Real.log 2 := by
  refine ⟨⌈Real.exp t⌉₊, Nat.ceil_pos.mpr (Real.exp_pos t), Nat.le_ceil _, ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have h3 : (0 : ℝ) < ⌈Real.exp t⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos t)
  calc Real.log ⌈Real.exp t⌉₊ ≤ Real.log (2 * Real.exp t) := Real.log_le_log h3 h2
    _ = t + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp]; ring

private lemma mul_sqrt_le_mul_sqrt_double {x n : ℝ} (hn : 0 ≤ n) (h : 0 ≤ x * Real.sqrt n) :
    x * Real.sqrt n ≤ x * Real.sqrt (n + n) := by
  rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
  · have form_nonneg_of_mem : n = 0 := (Real.sqrt_eq_zero hn).1 h0.symm
    simp [form_nonneg_of_mem]
  · have hx : 0 ≤ x := by
      by_contra hx
      have := mul_neg_of_neg_of_pos (not_le.1 hx) h0
      linarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hx

end h_arg_2162

theorem exists_root_modulus_threshold : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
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
    (∀ α, lo ≤ Real.log (q α)) →
    cartier_image_condition u R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η K) u lo U δ →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (q₁ α) (root_window_weight h η P' α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 u (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))) →
    dist_le_of_observable_family_close u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    SeparatedScaleBounds BasePointFreeForms S₁ hle_112 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / hle_112)) + 20 ≤ S₁ → D ≤ BasePointFreeForms / 10 ^ 9 →
    ∃ st : RationalBoxApproximation w sc h η (Sum.elim (scale_root_certificates_1 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log BasePointFreeForms)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / hle_112)) + 20) (o + (20 + 4 * θ) * hle_112) (ε + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc),
      st.y = prime_power_residue_family_condition.invariant_siegel_sum θ qx u := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ BasePointFreeForms S₁ hle_112 s θ u
    hT _ hSup hK _ hP h_ne_zero_1249 h_le_5931 hKP _ hcard hUT hlo _ coordinate_height_bound_one h_mem_2319 bounded_integral_weighted_coeff h_loc_6467 _ h_arg_5885 _ h_ne_zero_406 _ _ h_loc_19040 h_le_7207 log_height_rat_cast_le_1 _ _ _ _ _
    h_loc_2028 hs1 hsS h_loc_23497 hRS hR' h_mem_2232
  have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_5194 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have pos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => Nat.cast_pos.mpr (NeZero.pos n)
  have ten_101 : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ pol_110
  have h_loc_19407 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [h_loc_6467 α]
  have hxq : ∀ α, (qx α : ℝ) ≤ q α := fun α => by nlinarith [pos (qx α), h_loc_6467 α, ten_101 10]
  have h_loc_12155 : ∀ α, (q₃ α : ℝ) ≤ qx α := fun α => by
    have a1 : (q₃ α : ℝ) ≤ q₁' α := by nlinarith [pos (q₃ α), h_ne_zero_406 α, ten_101 c]
    have a2 : (q₁' α : ℝ) ≤ qx α := by nlinarith [pos (q₁' α), h_arg_5885 α, ten_101 10]
    linarith
  have h_loc_3557 : ∀ α, zc ≤ Real.log (qx α) := fun α => (bounded_integral_weighted_coeff α).trans (Real.log_le_log (pos _) (h_loc_12155 α))
  have h_loc_21033 : ∀ α, zc ≤ Real.log (q α) := fun α => (h_loc_3557 α).trans (Real.log_le_log (pos _) (hxq α))
  have h_loc_1570 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_2319 α]
  have hUx : ∀ α, Real.log (qx α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (pos _) (hxq α)).trans (h_loc_1570 α)
  have h_loc_17165 : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_mem_2319 α]
  have h_loc_25067 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      Nonempty (w.InvariantPairApproximation sc n fun j μ => f (root_window_weight h η K α j μ)) := by
    intro f hf eq_zero_of_rat_mul_integral hf1 α n _ h1 h2
    have := (hSup _ (affine_relation_comp (hK α) f hf eq_zero_of_rat_mul_integral hf1)).1 n h1 h2
    rwa [concatenate_intervals_comp _ _ _ f eq_zero_of_rat_mul_integral] at this
  have h_loc_18695 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ResidueCellEstimate w sc n (fun j μ => f (root_window_weight h η K α j μ)), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro f hf eq_zero_of_rat_mul_integral hf1 α n _ h1 h2
    have := (hSup _ (affine_relation_comp (hK α) f hf eq_zero_of_rat_mul_integral hf1)).2 n h1 h2
    rwa [concatenate_intervals_comp _ _ _ f eq_zero_of_rat_mul_integral] at this
  have h_loc_12497 : ∀ x : ℝ, 0 < x → Real.exp (Real.log x + 10 * Real.log sc.T) = x * sc.T ^ 10 := fun x hx => by
    rw [Real.exp_add, Real.exp_log hx, show (10 : ℝ) * Real.log sc.T = ((10 : ℕ) : ℝ) * Real.log sc.T by norm_num,
      Real.exp_nat_mul, Real.exp_log adj_101]
  choose Q₀ h_lt_460 h_arg_3815 h_arg_4422 using fun α => exists_nat_exp_le_log_le_1 (max lo (Real.log (q α) + 10 * Real.log sc.T))
    (le_max_of_le_right (by have := Real.log_natCast_nonneg (q α); linarith))
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_lt_460 α).ne'⟩
  have h_loc_16925 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => by
    rw [← h_loc_12497 _ (pos _)]
    exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (h_arg_3815 α)
  have h_le_6869 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_arg_3815 α)
    rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have h_le_1904 : ∀ α, Real.log (Q₀ α) ≤ U - 20 * Real.log sc.T + Real.log 2 := fun α => by
    have h1 := h_arg_4422 α
    have h2 : max lo (Real.log (q α) + 10 * Real.log sc.T) ≤ U - 20 * Real.log sc.T :=
      max_le (by linarith) (by linarith [h_mem_2319 α])
    linarith
  choose Q₂ h_loc_4401 h_arg_10465 h_arg_11944 using fun α => exists_nat_exp_le_log_le_1 (Real.log (Q₀ α) + 10 * Real.log sc.T)
    (by have := Real.log_natCast_nonneg (Q₀ α); linarith)
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(h_loc_4401 α).ne'⟩
  have h_le_7614 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => by
    rw [← h_loc_12497 _ (pos _)]; exact h_arg_10465 α
  have h_lt_1235 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (h_arg_10465 α)
    rw [Real.log_exp] at this
    linarith [h_le_6869 α]
  have h_le_8665 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_le_1904 α]
  have h_le_68 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_arg_11944 α, h_le_1904 α]
  have h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_le_8665 α).trans hUT
  have h_le_3885 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_le_68 α).trans hUT
  have h_mono_4 : Monotone fun x : ℝ≥0 => min x θ := fun x y hxy => min_le_min_right θ hxy
  have h_mono_3 : Monotone fun x : ℝ≥0 => x - θ := fun x y hxy => tsub_le_tsub_right hxy θ
  have h_mono_12 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * x := fun x y hxy => mul_le_mul_of_nonneg_left hxy zero_le
  have kappa10_1 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x θ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (min_le_min_right θ hxy)) zero_le
  have h_mono_2 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + (x - θ)) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (tsub_le_tsub_right hxy θ)) zero_le
  have h_loc_24387 : ∀ x : ℝ≥0, x ≤ 1 → min x θ ≤ 1 := fun x hx => (min_le_left _ _).trans hx
  have relative_subobject_weight : ∀ x : ℝ≥0, x ≤ 1 → x - θ ≤ 1 := fun x hx => tsub_le_self.trans hx
  have h_loc_838 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * x ≤ 1 := fun x hx =>
    (mul_le_of_le_one_left zero_le (by norm_num)).trans hx
  have kappa6_1 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + min x θ) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + min x θ) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx ((min_le_left _ _).trans hx)) zero_le
      _ = 1 := by norm_num
  have h_loc_4616 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx (tsub_le_self.trans hx)) zero_le
      _ = 1 := by norm_num
  let J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η K α) := fun α =>
    (h_loc_25067 id monotone_id rfl (fun _ hx => hx) α (q α) (h_le_7207 α) (h_loc_1570 α)).some
  choose h_loc_21672 h_arg_9981 h_mem_989 using fun α => prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT (h_loc_17165 α) (J α)
  choose h_arg_13010 h_loc_3135 using fun α => h_loc_18695 _ h_mono_4 (by simp) h_loc_24387 α (q α) (h_loc_21033 α) (h_loc_1570 α)
  choose h_arg_11793 h_loc_11328 using fun α => h_loc_18695 _ h_mono_3 (by simp) relative_subobject_weight α (qx α) (h_loc_3557 α) (hUx α)
  choose h_arg_8863 h_arg_10171 using fun α => h_loc_18695 _ h_mono_3 (by simp) relative_subobject_weight α (q α) (h_loc_21033 α) (h_loc_1570 α)
  choose h_arg_10522 h_arg_5955 using fun α => h_loc_18695 _ h_mono_12 (by simp) h_loc_838 α (q α) (h_loc_21033 α) (h_loc_1570 α)
  choose h_arg_3883 h_arg_11413 using fun α => h_loc_18695 _ kappa10_1 (by simp) kappa6_1 α (q α) (h_loc_21033 α) (h_loc_1570 α)
  choose h_arg_11529 h_arg_12076 using fun α => h_loc_18695 _ h_mono_2 (by simp) h_loc_4616 α (q α) (h_loc_21033 α) (h_loc_1570 α)
  have h_loc_11894 := prime_power_residue_family_condition.ultrascale_profile_estimate_1 (a := root_window_weight h η K) h_ne_zero_1249 h_le_5931 hT hσ h_loc_21672 h_arg_13010 h_arg_11793 h_arg_8863 h_mem_989 h_loc_3135 h_loc_11328 h_arg_10171 h_arg_10522 h_arg_3883 h_arg_11529
    h_arg_5955 h_arg_11413 h_arg_12076 h_loc_19407 h_loc_16925 h_le_32
    (fun α => ⟨h_loc_25067 id monotone_id rfl (fun _ hx => hx) α (Q₀ α) (h_le_6869 α) (h_le_8665 α),
      h_loc_25067 _ h_mono_4 (by simp) h_loc_24387 α (Q₀ α) (h_le_6869 α) (h_le_8665 α),
      h_loc_25067 _ h_mono_3 (by simp) relative_subobject_weight α (Q₀ α) (h_le_6869 α) (h_le_8665 α)⟩)
    (fun α => ⟨h_loc_25067 _ h_mono_12 (by simp) h_loc_838 α (Q₀ α) (h_le_6869 α) (h_le_8665 α),
      h_loc_25067 _ kappa10_1 (by simp) kappa6_1 α (Q₀ α) (h_le_6869 α) (h_le_8665 α),
      h_loc_25067 _ h_mono_2 (by simp) h_loc_4616 α (Q₀ α) (h_le_6869 α) (h_le_8665 α)⟩)
    Q₂ h_le_7614 h_le_3885 (fun α => h_loc_25067 _ h_mono_4 (by simp) h_loc_24387 α (Q₂ α) (h_lt_1235 α) (h_le_68 α))
  have h_loc_22764 : SquareCornerBounds u (Inv_100.wei_100 fun α => (h_loc_21672 α).toInv_100) (ε * Real.sqrt (Fintype.card σ)) := by
    have e : (fun α => (J α).toEquivariantApproximation.toInv_100) = fun α => (h_loc_21672 α).toInv_100 := funext fun α => (h_arg_9981 α).symm
    have := h_loc_19040 J
    rwa [e] at this
  have h1 := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.SquareCornerBounds.square_corner_bounds_map_1 (q' := qx) θ h_loc_22764
  have special_linear : ∀ i, ∃ ζ' : ResidueCellEstimate w sc (q i) ((scale_root_certificates_1 θ K i).concatenate_intervals h η), ζ'.toInv_100 = (h_arg_13010 i).toInv_100 ∧ prime_power_residue_family_condition.ResidueMomentBounds ζ' :=
    fun i => exists_residue_moment_bounds (clipped_window_eq_min K θ h η i).symm (h_arg_13010 i) (h_loc_3135 i)
  have hSR : ∀ i, ∃ ζ' : ResidueCellEstimate w sc (qx i) ((P i).concatenate_intervals h η), ζ'.toInv_100 = (h_arg_11793 i).toInv_100 ∧ prime_power_residue_family_condition.ResidueMomentBounds ζ' :=
    fun i => exists_residue_moment_bounds (residual_window_eq_sub hKP h η i).symm (h_arg_11793 i) (h_loc_11328 i)
  choose h_loc_844 h_arg_8524 h_arg_14355 using special_linear
  choose h_arg_7966 h_arg_9755 h_arg_3422 using hSR
  let h_loc_11776 : ∀ s, ResidueCellEstimate w sc (Sum.elim q qx s) ((Sum.elim (scale_root_certificates_1 θ K) P s).concatenate_intervals h η) := fun s =>
    match s with
    | Sum.inl i => h_loc_844 i
    | Sum.inr i => h_arg_7966 i
  have h_mem_1539 : (θ : ℝ) ≤ S₁ := by
    have : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_5931
    linarith
  have h_loc_14826 := prime_power_residue_family_condition.residue_log_size_bound (q' := qx) h_loc_2028 θ h_mem_1539 hs1 hsS h_loc_23497 hRS hR' h_mem_2232 log_height_rat_cast_le_1
  have h3 := box_product_sum_type (Q := Sum.elim q qx) (fun s => (h_loc_11776 s).toInv_100)
  have eL : (Inv_100.wei_100 fun i => (h_loc_11776 (Sum.inl i)).toInv_100 : Inv_100 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) = (Inv_100.wei_100 fun i => (h_arg_13010 i).toInv_100 : Inv_100 w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) :=
    congrArg Inv_100.wei_100 (funext fun i => h_arg_8524 i)
  have projection_relations_vanish : (Inv_100.wei_100 fun i => (h_loc_11776 (Sum.inr i)).toInv_100 : Inv_100 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) = (Inv_100.wei_100 fun i => (h_arg_11793 i).toInv_100 : Inv_100 w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) :=
    congrArg Inv_100.wei_100 (funext fun i => h_arg_9755 i)
  refine ⟨⟨h_loc_11776, fun s => ?_, prime_power_residue_family_condition.invariant_siegel_sum θ qx u, cartier_image_reindex _ h_loc_14826, fun X hX => ?_⟩, rfl⟩
  · cases s with
    | inl i => exact h_arg_14355 i
    | inr i => exact h_arg_3422 i
  · have a1 := SquareCornerBounds.exi_108 (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h1 X hX
    have a2 := SquareCornerBounds.exi_108 (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h_loc_11894 X hX
    have a3 := h3 X hX
    rw [eL, projection_relations_vanish] at a3
    have t := (dist_triangle _ _ _).trans (add_le_add a1 ((dist_triangle _ _ _).trans (add_le_add a2 a3)))
    refine t.trans ?_
    rw [Fintype.card_sum, Nat.cast_add, add_zero, ← add_mul]
    exact mul_sqrt_le_mul_sqrt_double (Nat.cast_nonneg _) (by rw [add_mul]; linarith [dist_nonneg.trans t])

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueClasses
