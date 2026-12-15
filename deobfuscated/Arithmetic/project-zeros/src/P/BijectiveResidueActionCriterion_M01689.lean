module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SiegelUniformizationFstOfProd_M67785
public import P.CombineResidueCoordinatesBijective_M33401
public import P.ExistsUniformWeightPowerBound_M38826
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private def cast_residue_cell_modulus {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r] [NeZero r']
    (e : r = r') (ζ : ResidueCellEstimate w sc r a) : ResidueCellEstimate w sc r' a := by
  subst e
  exact ζ

private theorem residue_transport_apply {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : ResidueCellEstimate w sc r a) (X : characteristic_locus → ZMod r') :
    (cast_residue_cell_modulus e ζ).Y X = ζ.Y (fun o => ((X o).val : ZMod r)) := by
  subst e
  change ζ.Y X = _
  congr 1
  funext o
  exact (ZMod.natCast_zmod_val _).symm

private theorem residue_moment_bounds_transfer {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : ResidueCellEstimate w sc r a) (h : prime_power_residue_family_condition.ResidueMomentBounds ζ) : prime_power_residue_family_condition.ResidueMomentBounds (cast_residue_cell_modulus e ζ) := by
  subst e
  exact h

private theorem bijective_residue_action_criterion {w : com_125.FlatUltrafilterModel} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ}
    {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hb : ∀ d, Function.Bijective fun a => act' a d)
    (he : ∀ (A : characteristic_locus → Γ) (X : characteristic_locus → Δ),
      ξ.Y (fun o => act (A o) (X o)) = ξ.Y (fun o => act' (A o) (X o))) :
    Le act' ξ y δ := by
  refine ⟨hb, fun A X h_le_5470 => ?_⟩
  rw [← he A X]
  exact h.2 A X h_le_5470

private theorem scale_log_estimate {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    4 * Real.sqrt (1 / T) + 2 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hlo_156 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have pol_110 : (1 : ℝ) ≤ T := le_trans hlo_156 hT
  have hs : Real.sqrt (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow adj_101.le, Real.rpow_neg adj_101.le]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h2 : 6 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 5)) = T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) * T ^ (-((1 / 3 : ℝ) ^ 1)) := by
      rw [← Real.rpow_add adj_101]
      congr 1
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg adj_101.le _)
    calc (6 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          calc (6 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
            _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * ((1 / 3 : ℝ) - (1 / 3) ^ 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  rw [hs]
  linarith [Real.rpow_nonneg adj_101.le (-(1 / 2 : ℝ))]

private theorem rounded_modulus_bounds {T U : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (h_loc_3196 : Real.log Q + 10 * Real.log T ≤ U) (h_mem_2319 : Real.log q + 30 * Real.log T ≤ U) :
    (Q : ℝ) * T ^ 4 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧ (q : ℝ) * T ^ 10 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧
      Real.log (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ≤ U := by
  have hlo_156 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have pol_110 : (1 : ℝ) ≤ T := le_trans hlo_156 hT
  have adj_101 : 0 < T := lt_of_lt_of_le one_pos pol_110
  have h_loc_22210 : 100 ≤ T := le_trans (by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one adj_101.le
    linarith only [this, pol_110]
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) : ℝ) = Q * (⌈T⌉₊ : ℝ) ^ 4 + q * (⌈T⌉₊ : ℝ) ^ 10 := by
    push_cast; ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul h_ne_zero_368.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [h_loc_3196]
  have hB : (q : ℝ) * T ^ 30 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul tan_101.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [h_mem_2319]
  have transpose_mul_form_eq_form_mul : (0 : ℝ) ≤ T ^ 4 := by positivity
  have h_loc_2733 : (0 : ℝ) ≤ T ^ 10 := by positivity
  have polynomial_relations : T ^ 4 ≤ (⌈T⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ adj_101.le hN1 4
  have h_le_2625 : T ^ 10 ≤ (⌈T⌉₊ : ℝ) ^ 10 := pow_le_pow_left₀ adj_101.le hN1 10
  have h_le_5598 : (⌈T⌉₊ : ℝ) ^ 4 ≤ (2 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hN2 4
  have h_le_6607 : (⌈T⌉₊ : ℝ) ^ 10 ≤ (2 * T) ^ 10 := pow_le_pow_left₀ (by positivity) hN2 10
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left polynomial_relations h_ne_zero_368.le
    have a2 : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
    linarith only [a1, a2]
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left h_le_2625 tan_101.le
    have a2 : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
    linarith only [a1, a2]
  · rw [Real.log_le_iff_le_exp (by rw [hcast]; positivity), hcast]
    have e1 : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 ≤ Real.exp U / 2 := by
      have abv_100 : (2 : ℝ) ^ 5 ≤ T ^ 6 := by
        calc (2 : ℝ) ^ 5 ≤ 100 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) h_loc_22210 6
      have : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ 16 * Real.exp U := by
        calc (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ Q * (2 * T) ^ 4 * T ^ 6 := by gcongr
          _ = 16 * (Q * T ^ 10) := by ring
          _ ≤ 16 * Real.exp U := by linarith only [hA]
      have hx : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
      nlinarith only [this, abv_100, hx]
    have e2 : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 ≤ Real.exp U / 2 := by
      have h_le_6587 : (2 : ℝ) ^ 11 ≤ T ^ 20 := by
        calc (2 : ℝ) ^ 11 ≤ 100 ^ 20 := by norm_num
          _ ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) h_loc_22210 20
      have : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ 1024 * Real.exp U := by
        calc (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ q * (2 * T) ^ 10 * T ^ 20 := by gcongr
          _ = 1024 * (q * T ^ 30) := by ring
          _ ≤ 1024 * Real.exp U := by linarith only [hB]
      have hx : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
      nlinarith only [this, h_le_6587, hx]
    linarith only [e1, e2]

theorem residue_family_parameter_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (q₂ : σ → ℕ) [∀ α, NeZero (q₂ α)] [∀ α, NeZero (adjusted_moduli P q q₂ α)],
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, zc ≤ Real.log (q₂ α) ∧ Real.log (q₂ α) ≤ z) → (∀ α, Real.log (q₂ α) + 30 * Real.log sc.T ≤ U) → 1 ≤ Fintype.card σ →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η P (adjusted_moduli P q q₂) (D + S₁ ^ 6 * Real.log S) (R + hle_112) (o + 2 * hle_112) (ε + o₁ sc),
        s'.y = siegel_box_family P q₂ s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 q₂ _ _ hT h_arg_2249 hsup h_loc_852 h_arg_4794 h_arg_10191 coordinate_height_bound_one h_loc_5860
    hr hR h_arg_6402 hD h_mem_2319 h_arg_11439 h_arg_157 hUT hq₂ h_le_2456 h_arg_11656 s
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  set M : ℝ := (Fintype.card σ : ℝ) with h_arg_5284
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have h_mem_1607 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  set b : ℝ := Real.sqrt (1 / sc.T) with h_arg_12842
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := Real.sqrt_nonneg _
  have hnum := scale_log_estimate hT.1
  have h_le_335 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_nonneg adj_101.le _
  have hsq : Real.sqrt (∑ _α : σ, b ^ 2) = b * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul first_period_eq, Real.sqrt_sq analytic_polynomial_condition_of_special_linear, mul_comm]
  have h_loc_11093 : ∀ α, polynomial_system_at_point P α → (P α).concatenate_intervals h η = fun _ _ => 0 := by
    intro α hα
    funext j μ
    simp only [RootEnumerationCertificate.concatenate_intervals]
    split_ifs <;> simp [hα j]
  have h_loc_14377 : ∀ α, polynomial_system_at_point P α → profile_comparison sc.n ((P α).concatenate_intervals h η) ((P α).concatenate_intervals h η) = 0 := by
    intro α hα
    rw [h_loc_11093 α hα]
    simp [profile_comparison]
  have h_loc_18716 : ∀ (x : w.A.M.F) (g : ℝ), |isi_100 x ^ 2 - g| ≤ 1 / sc.T → g = 0 → dist x 0 ≤ b := by
    intro x g hx hg
    subst hg
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    exact (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have he : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h_le_6587 : sc.e ≤ (sc.T ^ (20 : ℕ))⁻¹ := by
      have := hT.2.2
      rwa [Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have h_loc_22210 : (100 : ℝ) ≤ sc.T := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
    have hp : 100 * sc.T ^ 2 ≤ sc.T ^ 20 := by
      have e : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans h_loc_22210 (le_self_pow₀ pol_110 (by norm_num))) (sq_nonneg _)
    have h_mem_894 : 0 < sc.T ^ 20 := by positivity
    rw [le_div_iff₀ adj_101]
    calc 100 * sc.e * sc.T * sc.T ≤ 100 * (sc.T ^ 20)⁻¹ * sc.T * sc.T := by gcongr
      _ = 100 * sc.T ^ 2 / sc.T ^ 20 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by rw [div_le_one h_mem_894]; exact hp
  have hcell : ∀ α, polynomial_system_at_point P α → ∃ ζ : ResidueCellEstimate w sc (q₂ α) ((P α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α _
    exact (hsup (P α) (h_loc_852 α)).2 (q₂ α) (hq₂ α).1 (by linarith [h_le_2456 α, h_loc_3903])
  have h_loc_14595 : ∀ α, ¬ polynomial_system_at_point P α → q α = adjusted_moduli P q q₂ α := fun α hα => by simp [adjusted_moduli, hα]
  have h_loc_4138 : ∀ α, polynomial_system_at_point P α → q₂ α = adjusted_moduli P q q₂ α := fun α hα => by simp [adjusted_moduli, hα]
  let ζ' : ∀ α, ResidueCellEstimate w sc (adjusted_moduli P q q₂ α) ((P α).concatenate_intervals h η) := fun α =>
    if hα : polynomial_system_at_point P α then cast_residue_cell_modulus (h_loc_4138 α hα) (hcell α hα).choose else cast_residue_cell_modulus (h_loc_14595 α hα) (s.ζ α)
  have hlo_168 : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ' α) := by
    intro α
    by_cases hα : polynomial_system_at_point P α
    · simp only [ζ', hα, ↓reduceDIte]
      exact residue_moment_bounds_transfer _ _ (hcell α hα).choose_spec
    · simp only [ζ', hα, ↓reduceDIte]
      exact residue_moment_bounds_transfer _ _ (s.good α)
  have : Nonempty (Box q) := ⟨fun _ => 0⟩
  have log_height_rat_cast_le_1 : cartier_image_condition (siegel_box_family P q₂ s.y) (R + hle_112) (D + S₁ ^ 6 * Real.log S) (o + 2 * hle_112) := by
    have hS₁ := hr.power_lower_bound
    have hS := hr.bound_refl
    exact cartier_image_push hr (by linarith) (by linarith) (cartier_image_reindex _ s.rat)
  let F : ∀ α, Inv_100 w (ZMod (q α)) := fun α => if polynomial_system_at_point P α then exists_bounded_local_ideal_expansion else (s.ζ α).toInv_100
  let G : ∀ α, Inv_100 w (ZMod (adjusted_moduli P q q₂ α)) := fun α => if polynomial_system_at_point P α then exists_bounded_local_ideal_expansion else (ζ' α).toInv_100
  have h_loc_12245 : SquareCornerBounds (Inv_100.wei_100 fun α => (s.ζ α).toInv_100) (Inv_100.wei_100 F) (b * Real.sqrt M) := by
    rw [← hsq]
    refine SquareCornerBounds.wei_100 fun α X hX => ?_
    by_cases hα : polynomial_system_at_point P α
    · simp only [F, hα, ↓reduceIte]
      exact h_loc_18716 _ _ ((s.good α).norm_sq_eq_step_sum X hX) (h_loc_14377 α hα)
    · simp only [F, hα, ↓reduceIte, dist_self]
      exact analytic_polynomial_condition_of_special_linear
  have h_ne_zero_496 : SquareCornerBounds (Inv_100.wei_100 fun α => (ζ' α).toInv_100) (Inv_100.wei_100 G) (b * Real.sqrt M) := by
    rw [← hsq]
    refine SquareCornerBounds.wei_100 fun α X hX => ?_
    by_cases hα : polynomial_system_at_point P α
    · simp only [G, hα, ↓reduceIte]
      exact h_loc_18716 _ _ ((hlo_168 α).norm_sq_eq_step_sum X hX) (h_loc_14377 α hα)
    · simp only [G, hα, ↓reduceIte, dist_self]
      exact analytic_polynomial_condition_of_special_linear
  have h_loc_12400 : ∀ X : characteristic_locus → Box (adjusted_moduli P q q₂), siegel_uniformization_1 X →
      (siegel_box_family P q₂ (Inv_100.wei_100 F)).Y X = (Inv_100.wei_100 G).Y X := by
    intro X hX
    obtain ⟨U', hU', hind⟩ := exists_independent_subset_rank_bound (Box q) hX.1
    have h_le_5808 : siegel_uniformization_1 (exi_114 X U') := uniform_pair_iff.mpr ⟨hX, hU', hind.symm⟩
    have com_102 : (exi_108 (second_box_projection P) (padic_condition_reduction P) (Inv_100.wei_100 F)).Y (exi_114 X U') = (Inv_100.wei_100 G).Y X := by
      show Inv_100.evaluate_siegel_family F (fun o => second_box_projection P (exi_114 X U' o)) = Inv_100.evaluate_siegel_family G X
      unfold Inv_100.evaluate_siegel_family
      congr 1
      funext α
      by_cases hα : polynomial_system_at_point P α
      · simp only [F, G, hα, ↓reduceIte]
        rfl
      · simp only [F, G, hα, ζ', ↓reduceDIte, ↓reduceIte]
        rw [residue_transport_apply]
        congr 1
        funext o
        simp [second_box_projection, hα]
    show (push _).Y X = _
    rw [push_family_apply_1 _ X U' h_le_5808, com_102]
    exact ModularMeasure_3.bounded_map_eq ((Inv_100.wei_100 G).fix X hX)
  have hn1 : SquareCornerBounds (siegel_box_family P q₂ s.y) (siegel_box_family P q₂ (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)) (ε * Real.sqrt M) :=
    SquareCornerBounds.push (SquareCornerBounds.exi_108 (padic_condition_reduction P) s.mab_100)
  have hn2 : SquareCornerBounds (siegel_box_family P q₂ (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)) (siegel_box_family P q₂ (Inv_100.wei_100 F)) (b * Real.sqrt M) :=
    SquareCornerBounds.push (SquareCornerBounds.exi_108 (padic_condition_reduction P) h_loc_12245)
  have hbo : 2 * b ≤ o₁ sc := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    linarith [hnum, h_le_335, analytic_polynomial_condition_of_special_linear]
  have h_loc_19040 : SquareCornerBounds (siegel_box_family P q₂ s.y) (Inv_100.wei_100 fun α => (ζ' α).toInv_100) ((ε + o₁ sc) * Real.sqrt M) := by
    intro X hX
    have e1 := hn1 X hX
    have e2 := hn2 X hX
    have spe_100 := h_ne_zero_496 X hX
    rw [h_loc_12400 X hX] at e2
    rw [dist_comm] at spe_100
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right hbo h_mem_1607
    calc dist _ _ ≤ dist ((siegel_box_family P q₂ s.y).Y X) ((siegel_box_family P q₂ (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X) +
          dist ((siegel_box_family P q₂ (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X) ((Inv_100.wei_100 G).Y X) +
          dist ((Inv_100.wei_100 G).Y X) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X) := dist_triangle4 _ _ _ _
      _ ≤ (ε + o₁ sc) * Real.sqrt M := by nlinarith
  refine ⟨⟨ζ', hlo_168, siegel_box_family P q₂ s.y, log_height_rat_cast_le_1, h_loc_19040⟩, rfl, ?_⟩
  intro δ h_loc_20990
  unfold prime_power_residue_family_condition.siegel_scale_bounds at h_loc_20990 ⊢
  intro Q _ hQq hQl J
  have hσ : M ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (le_mul_of_one_le_right first_period_eq coordinate_height_bound_one) h_loc_5860
  have hN : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr adj_101
  have h_lt_421 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  have h_loc_2028 := fun α => rounded_modulus_bounds hT.1 (h_lt_421 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
    (by linarith [(hQl α).2]) (h_mem_2319 α)
  let Q₀ : σ → ℕ := fun α => Q α * ⌈sc.T⌉₊ ^ 4 + q α * ⌈sc.T⌉₊ ^ 10
  have h_lt_460 : ∀ α, 0 < Q₀ α := fun α =>
    lt_of_lt_of_le (Nat.mul_pos (h_lt_421 α) (pow_pos hN 4)) (Nat.le_add_right _ _)
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_lt_460 α).ne'⟩
  have h_loc_20840 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (h_loc_2028 α).2.1
  have h_le_1920 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => (h_loc_2028 α).1
  have h_le_3217 : ∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U := fun α => by
    refine ⟨?_, (h_loc_2028 α).2.2⟩
    have hle : (Q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) (h_le_1920 α)
    exact le_trans (hQl α).1 (Real.log_le_log (by exact_mod_cast h_lt_421 α) hle)
  have J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) ((P α).concatenate_intervals h η) := fun α =>
    Classical.choice ((hsup (P α) (h_loc_852 α)).1 (Q₀ α) (h_le_3217 α).1 (by linarith [(h_le_3217 α).2, h_loc_3903]))
  have h0 : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) s.y (δ * Real.sqrt M) :=
    h_loc_20990 Q₀ h_loc_20840 h_le_3217 J₀
  let K : ∀ α, Inv_100 w (ZMod (Q₀ α)) := fun α => if polynomial_system_at_point P α then exists_bounded_local_ideal_expansion else (J₀ α).toEquivariantApproximation.toInv_100
  have hK : SquareCornerBounds (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 K) (b * Real.sqrt M) := by
    rw [← hsq]
    refine SquareCornerBounds.wei_100 fun α X hX => ?_
    by_cases hα : polynomial_system_at_point P α
    · simp only [K, hα, ↓reduceIte]
      exact h_loc_18716 _ _ (((J₀ α).abs_sq_sub_profile_le w hX).trans he) (h_loc_14377 α hα)
    · simp only [K, hα, ↓reduceIte, dist_self]
      exact analytic_polynomial_condition_of_special_linear
  have h_loc_9740 : ∀ Z Z' : characteristic_locus → (∀ α, ZMod (Q₀ α)), (∀ o α, ¬ polynomial_system_at_point P α → Z o α = Z' o α) →
      (Inv_100.wei_100 K).Y Z = (Inv_100.wei_100 K).Y Z' := by
    intro Z Z' int_109
    show Inv_100.evaluate_siegel_family K Z = Inv_100.evaluate_siegel_family K Z'
    unfold Inv_100.evaluate_siegel_family
    congr 1
    funext α
    by_cases hα : polynomial_system_at_point P α
    · simp only [K, hα, ↓reduceIte]
      rfl
    · rw [show (fun o => Z o α) = (fun o => Z' o α) from funext fun o => int_109 o α hα]
  let h_loc_6607 : (∀ α, ZMod (Q₀ α)) → Box q → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if polynomial_system_at_point P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  let siegel_transform_1 : (∀ α, ZMod (Q₀ α)) → Box (adjusted_moduli P q q₂) → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if polynomial_system_at_point P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  have hbq : ∀ d, Function.Bijective fun a => h_loc_6607 a d := by
    intro d
    have e : (fun a => h_loc_6607 a d) =
        fun a => a + (fun α => if polynomial_system_at_point P α then 0 else ((d α).val : ZMod (Q₀ α))) := by
      funext a α
      by_cases hα : polynomial_system_at_point P α <;> simp [h_loc_6607, hα]
    rw [e]
    exact (Equiv.addRight _).bijective
  have log_height_add_le_of_finrank_le : ∀ d : Box (adjusted_moduli P q q₂), Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => combine_residue_families_1 a d :=
    fun d => (Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))).bijective
  have h1 := action_bound_of_square_error h0 hK
  have h2 : Le h_loc_6607 (Inv_100.wei_100 K) s.y (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    bijective_residue_action_criterion h1 hbq (fun A X => h_loc_9740 _ _ (fun o α hα => by simp [combine_residue_families_1, h_loc_6607, hα]))
  have h3 := action_le_reindex h2 (padic_condition_reduction (q := q) (q₂ := q₂) P)
  have h4 : Le siegel_transform_1 (Inv_100.wei_100 K) (siegel_box_family P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) := by
    refine le_push_of_le (h_loc_16278 := siegel_transform_1) ?_ h3
    intro a p
    funext α
    by_cases hα : polynomial_system_at_point P α
    · simp [h_loc_6607, siegel_transform_1, hα]
    · have hlt : (p.1 α).val < q α := lt_of_lt_of_eq (ZMod.val_lt _) (h_loc_14595 α hα).symm
      have hm : second_box_projection P p α = (((p.1 α).val : ℕ) : ZMod (q α)) := by
        simp only [second_box_projection, hα, ↓reduceIte]
      simp only [h_loc_6607, siegel_transform_1, hα, ↓reduceIte]
      rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h5 : Le combine_residue_families_1 (Inv_100.wei_100 K) (siegel_box_family P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    bijective_residue_action_criterion h4 log_height_add_le_of_finrank_le (fun A X => h_loc_9740 _ _ (fun o α hα => by simp [combine_residue_families_1, siegel_transform_1, hα]))
  have hKs : SquareCornerBounds (Inv_100.wei_100 K) (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) (b * Real.sqrt M) := fun X hX => by
    rw [dist_comm]
    exact hK X hX
  have abv_100 := action_bound_of_square_error h5 hKs
  have h7 : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) (siegel_box_family P q₂ s.y) ((δ + 4 * b) * Real.sqrt M) :=
    family_le_mono abv_100 (le_of_eq (by ring))
  have h_loc_9582 := prime_power_residue_family_condition.comparison_of_bijective_action (p := root_window_weight h η P) hT hσ (siegel_box_family P q₂ s.y) (Q₀ := Q₀) (Q := Q)
    (fun α => le_trans (h_le_3217 α).2 (by linarith [hUT, h_loc_3903])) J₀ h7
    (fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _))
      (hQq α)) h_le_1920 J
  refine family_le_mono h_loc_9582 (mul_le_mul_of_nonneg_right ?_ h_mem_1607)
  unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
  linarith [hnum]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
