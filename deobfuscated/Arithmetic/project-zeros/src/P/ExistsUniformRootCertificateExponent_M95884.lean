module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.NegMulErrorLeResidueScaleSq_M20100

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

def ultrascale_error_term (sc : RationalUltrascale) (G M ScaleDominates δ δ' e₀ Λ S : ℝ) : ℝ :=
  (Real.sqrt G + ((δ' + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc) * Real.sqrt M + e₀ + Λ * int_to_lex_product (M * (sc.T ^ 4)⁻¹) S)) ^ 2 - G +
    20 * (δ + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc) * M * ScaleDominates

theorem exists_uniform_root_certificate_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → RootEnumerationCertificate} {q q₂ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ BasePointFreeForms S₁ hle_112 ScaleDominates s : ℝ} (v : Inv_100 w (∀ α, ZMod (q α))),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ ScaleDominates → ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α) ≤ ScaleDominates ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T) →
    cartier_image_condition v R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) v lo U δ →
    (∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (q₂ α) (root_window_weight h η P α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 v (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ' * Real.sqrt (Fintype.card σ))) →
    dist_le_of_observable_family_close v S Λ e₀ →
    SeparatedScaleBounds BasePointFreeForms S₁ hle_112 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * s * (1 + Real.log (s / hle_112)) + 2 ≤ S₁ → D ≤ BasePointFreeForms / 10 ^ 9 →
    ∃ st : RationalBoxApproximation w sc h η P q'' (D + 2 * S₁ ^ 6 * Real.log BasePointFreeForms) (R + 20 * s * (1 + Real.log (s / hle_112)) + 2)
        (o + 5 * hle_112)
        (Real.sqrt (ultrascale_error_term sc (∑ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α)) (Fintype.card σ) ScaleDominates δ δ'
          e₀ Λ S / Fintype.card σ)),
      st.y = exists_algebraically_closed_lift 1 q'' v ∧
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) st.y lo (U - 10 * Real.log sc.T) (δ + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ P q q₂ q'' Q _ _ _ _ R D o δ δ' S Λ e₀ BasePointFreeForms S₁ hle_112 ScaleDominates s v hT _hc hSup h_loc_852
    hσ h_le_6909 h_le_6100 hgp hU h_mem_2319 h_loc_15970 h_loc_19725 bounded_integral_weighted_coeff hQ hQl log_height_rat_cast_le_1 h_loc_20990 h_loc_21870 hle orbit_height h_loc_4634 hs1 hsS hH hRS h_mem_2232
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have integral_base_eq : 1 ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have h_le_453 : ∀ (a b : ℕ) [NeZero a], (a : ℝ) * sc.T ^ 4 ≤ b → Real.log a ≤ Real.log b := fun a b _ hab =>
    Real.log_le_log (hpos a) (le_trans (le_mul_of_one_le_right (hpos a).le integral_base_eq) hab)
  have h_le_2456 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := h_le_453 (q₂ α) (q α) (h_loc_19725 α)
    linarith [h_mem_2319 α]
  have h_le_6617 : ∀ α, Real.log (q'' α) ≤ U + 30 * Real.log sc.T := fun α =>
    le_trans (h_le_453 (q'' α) (q₂ α) (h_loc_15970 α)) (h_le_2456 α)
  have h_le_6920 : ∀ α, zc ≤ Real.log (q₂ α) := fun α => le_trans (bounded_integral_weighted_coeff α) (h_le_453 (q'' α) (q₂ α) (h_loc_15970 α))
  have hcell : ∀ (α : σ) (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ResidueCellEstimate w sc r (root_window_weight h η P α), prime_power_residue_family_condition.ResidueMomentBounds ζ := fun α r _ h1 h2 =>
    (hSup (P α) (h_loc_852 α)).2 r h1 h2
  choose h_arg_11802 h_arg_6570 using fun α => hcell α (q₂ α) (h_le_6920 α) (h_le_2456 α)
  choose h_loc_22486 h_loc_16132 using fun α => hcell α (q'' α) (bounded_integral_weighted_coeff α) (h_le_6617 α)
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (root_window_weight h η P α)) ∧ Nonempty (w.InvariantPairApproximation sc (Q α) (root_window_weight h η P α)) :=
    fun Q _ _ h_le_3344 α =>
      ⟨(hSup (P α) (h_loc_852 α)).1 (Q α) (h_le_3344 α).1 (h_le_3344 α).2, (hSup (P α) (h_loc_852 α)).1 (Q α) (h_le_3344 α).1 (h_le_3344 α).2⟩
  obtain ⟨h_arg_10993, hdist⟩ := prime_power_residue_family_condition.residue_family_scale_comparison hT hσ h_le_6909 h_le_6100 (q := q) (D := q₂) (q' := q'') (Q := Q)
    (p := root_window_weight h η P) (p' := root_window_weight h η P) hgp hgp hU h_mem_2319 h_loc_15970 h_loc_19725 hQ hQl hex v h_loc_20990 h_loc_21870 h_arg_6570
    (hle h_arg_11802 h_arg_6570) orbit_height h_loc_16132
  have h_lt_628 : 0 < S₁ := lt_of_lt_of_le (by norm_num) h_loc_4634.power_lower_bound
  have h_lt_109 : 0 < hle_112 := lt_of_lt_of_le (one_div_pos.2 h_lt_628) h_loc_4634.inv_scale_le
  have exh_100 : 0 ≤ Real.log (s / hle_112) :=
    Real.log_nonneg ((one_le_div h_lt_109).2 (le_trans h_loc_4634.inv_le_one_1 hs1))
  have h_loc_14013 : R ≤ S₁ := by nlinarith
  have h_loc_14826 := FiniteIndexData.single_modulus_family_bound h_loc_4634 1 (by simpa using le_trans hs1 hsS) q'' hs1 hsS hH h_loc_14013
    (by simpa using hRS) h_mem_2232 log_height_rat_cast_le_1
  refine ⟨{ ζ := h_loc_22486, good := h_loc_16132, y := exists_algebraically_closed_lift 1 q'' v, rat := ?_, mab_100 := ?_ }, rfl, h_arg_10993⟩
  · convert h_loc_14826 using 2 <;> first | rfl | (push_cast; ring)
  · intro X hX
    have hd := hdist X hX
    have hcR : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
    have h_loc_1940 : 0 ≤ ultrascale_error_term sc (∑ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α)) (Fintype.card σ) ScaleDominates δ δ'
        e₀ Λ S := le_trans (sq_nonneg _) hd
    rw [← Real.sqrt_mul (div_nonneg h_loc_1940 hcR.le), div_mul_cancel₀ _ hcR.ne']
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hd)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
