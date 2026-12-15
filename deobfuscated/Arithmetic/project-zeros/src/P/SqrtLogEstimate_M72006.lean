module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndexedModulusApproximationBound_M10658
public import P.CombineResidueCoordinatesBijective_M11926
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem three_le_log_of_large {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_sqrt_billion_floor_le : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem sqrt_log_estimate {x S₁ hle_112 : ℝ} (hx : 1 ≤ x) (hxS : x ≤ S₁) (hS₁ : 10 ^ 9 ≤ S₁)
    (hδ : 1 / S₁ ≤ hle_112) :
    20 * √x * (1 + Real.log (√x / hle_112)) + 2 ≤ 100 * √x * Real.log S₁ ∧
      100 * √x * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hδ
  have period_coordinates_2 : 3 ≤ Real.log S₁ := three_le_log_of_large hS₁
  set L := Real.log S₁ with hL
  set t := √x with ht
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have exc_101 : 0 < t := by linarith
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hxS
  have h_loc_6864 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log exc_101 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / hle_112 ≤ S₁ := by
    rw [div_le_iff₀ prime_bound_le]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (t / hle_112) ≤ 1 + 1.5 * L := by
    have h1 : t / hle_112 ≤ t * S₁ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv exc_101.le
    have h2 : Real.log (t / hle_112) ≤ Real.log (t * S₁) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul exc_101.ne' hS0.ne'] at h2
    linarith
  refine ⟨?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 20 * t)
    have : 0 ≤ t * (L - 3) := mul_nonneg exc_101.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_loc_4062 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_loc_5751 : Real.log u ≤ 10.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_sqrt_billion_floor_le
      linarith
    have h_lt_325 : 0 ≤ L := by linarith
    have e1 : 100 * t * L ≤ 100 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_lt_325
      nlinarith
    have e2 : 100 * u * L ≤ 200 * u * (10.4 + u / 31622) := by
      rw [h_loc_4062]; have := mul_le_mul_of_nonneg_left h_loc_5751 (by positivity : (0 : ℝ) ≤ 200 * u)
      nlinarith
    have spe_100 : 200 * u * (10.4 + u / 31622) ≤ u ^ 2 / 2 := by
      have : 0 ≤ u * (u - 31622) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [← hu]; linarith

private theorem small_degree_error_le {sc : RationalUltrascale} (hT : 1 ≤ sc.T) {k : ℕ} (hk : k ≤ 5) : prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ o₁ sc := by
  unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem exists_ultrascale_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η P q' (D + 2 * S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * hle_112) (ε + o₁ sc),
        s'.y = exists_algebraically_closed_lift 1 q' s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 q' _ hT _ hS hP bounded_integral_weighted_coeff hz coordinate_height_bound_one hcz hr hR
    h_arg_8492 hD h_mem_2319 hlo _ h_loc_369 hlo_172 h_ne_zero_473 hcard0 s
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_5071 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard0
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_height_bound_one) hcz
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_loc_17531 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_loc_3603 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_2319 α]
  have h_loc_10235 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ pol_110
    have := hlo_172 α
    nlinarith [h_loc_17531 α]
  have h_le_4804 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_loc_17531 α]) (h_loc_10235 α)).trans (h_loc_3603 α)
  choose ζ' hζ' using fun α => (hS (P α) (hP α)).2 (q' α) (h_ne_zero_473 α) (h_le_4804 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have first_period_eq : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (tangent_size_one_of_height_axioms α)) (by linarith))
  have hMU : ∀ α, M α + 1 ≤ U + 30 * Real.log sc.T := fun α => by
    have h_le_474 : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le adj_101]
      have := Real.exp_one_lt_d9
      have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have h_le_6662 : (10 : ℝ) ≤ sc.T := hlo_156.trans hT.1
      linarith
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_mem_2319 α]
    · rw [max_eq_left hle]; push_cast at hlo; linarith
  obtain ⟨ApproximateQuadraticForm, hQf⟩ : ∃ ApproximateQuadraticForm : σ → ℕ, ∀ α, ApproximateQuadraticForm α = ⌈Real.exp (M α)⌉₊ := ⟨_, fun _ => rfl⟩
  have h_lt_421 : ∀ α, 0 < ApproximateQuadraticForm α := fun α => by rw [hQf]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have : ∀ α, NeZero (ApproximateQuadraticForm α) := fun α => ⟨(h_lt_421 α).ne'⟩
  have h_le_1480 : ∀ α, Real.exp (M α) ≤ ApproximateQuadraticForm α := fun α => by rw [hQf]; exact Nat.le_ceil _
  have h_le_5829 : ∀ α, M α ≤ Real.log (ApproximateQuadraticForm α) := fun α => by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast h_lt_421 α)]; exact h_le_1480 α
  have h_le_8246 : ∀ α, Real.log (ApproximateQuadraticForm α) ≤ M α + 1 := fun α => by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast h_lt_421 α), Real.exp_add]
    have h1 : 1 ≤ Real.exp (M α) := Real.one_le_exp (first_period_eq α)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : ((ApproximateQuadraticForm α : ℕ) : ℝ) < Real.exp (M α) + 1 := by
      rw [hQf]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith
  have h_ne_zero_1243 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log adj_101]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ApproximateQuadraticForm α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [tangent_size_one_of_height_axioms α]), h_ne_zero_1243]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ ApproximateQuadraticForm α := h_le_1480 α
  have h_loc_8283 : ∀ α, lo ≤ Real.log (ApproximateQuadraticForm α) := fun α =>
    le_trans (by rw [hM]; exact le_max_left _ _) (h_le_5829 α)
  have h_le_947 : ∀ α, Real.log (ApproximateQuadraticForm α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_le_8246 α, hMU α]
  have J : ∀ α, w.InvariantPairApproximation sc (ApproximateQuadraticForm α) ((P α).concatenate_intervals h η) := fun α =>
    ((hS (P α) (hP α)).1 (ApproximateQuadraticForm α) (h_loc_8283 α) (h_le_947 α)).some
  have hcell := prime_power_residue_family_condition.indexed_modulus_approximation_bound (a := fun α => (P α).concatenate_intervals h η) (Q := ApproximateQuadraticForm) hlo_172 hQ
    (fun α => (h_le_947 α).trans h_loc_369) hT hcard J s.good hζ'
  have h_loc_20382 : 0 < S₁ := by linarith [hr.power_lower_bound]
  have h_loc_19051 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  obtain ⟨hb1, hb2⟩ := sqrt_log_estimate h_loc_19051 h_arg_8492 hr.power_lower_bound hr.inv_scale_le
  set s0 := √((Fintype.card σ : ℝ) * z) with hs0
  have h_loc_10447 : 1 ≤ s0 := by rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt h_loc_19051
  have h_le_159 : s0 ≤ S₁ := by
    rw [hs0]
    calc √((Fintype.card σ : ℝ) * z) ≤ √(S₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.power_lower_bound])
      _ = S₁ := Real.sqrt_sq h_loc_20382.le
  have hH : Real.log (∏ α, (q α : ℝ)) ≤ s0 ^ 2 := by
    rw [hs0, Real.sq_sqrt (by positivity), Real.log_prod (fun α _ => by linarith [tangent_size_one_of_height_axioms α])]
    calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      _ = (Fintype.card σ : ℝ) * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by linarith [hr.bound_refl]
  have hD' : D ≤ S / 10 ^ 9 := hD.trans (div_le_div_of_nonneg_left hS0 (by norm_num) (by norm_num))
  have log_height_rat_cast_le_1 := FiniteIndexData.single_modulus_family_bound hr 1 (by push_cast; linarith [hr.power_lower_bound]) q' h_loc_10447 h_le_159 hH
    (by linarith) (by push_cast; linarith) hD' s.rat
  refine ⟨⟨ζ', hζ', exists_algebraically_closed_lift 1 q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · refine FiniteIndexData.cartier_image_condition_mono log_height_rat_cast_le_1 (by push_cast; linarith) le_rfl (by push_cast; linarith)
  · intro X hX
    have a1 := SquareCornerBounds.exists_algebraically_closed_lift 1 q' s.mab_100 X hX
    have a2 := hcell X hX
    have he : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ o₁ sc := small_degree_error_le pol_110 (by norm_num)
    have spe_100 := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    calc dist ((exists_algebraically_closed_lift 1 q' s.y).Y X) ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X)
        ≤ dist ((exists_algebraically_closed_lift 1 q' s.y).Y X) ((exists_algebraically_closed_lift 1 q' (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X) +
          dist ((exists_algebraically_closed_lift 1 q' (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X)
            ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X) := dist_triangle _ _ _
      _ ≤ (ε + o₁ sc) * √(Fintype.card σ) := by linarith
  · intro δ hab
    have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
        (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
        ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (root_window_weight h η P α)) := fun Q _ _ h_loc_16921 α =>
      (hS (P α) (hP α)).1 (Q α) (h_loc_16921 α).1 (h_loc_16921 α).2
    have := prime_power_residue_family_condition.separated_moduli_estimate hT hcard h_loc_369 hlo_172 h_mem_2319 s.y hex hab
    exact residue_condition_mono le_rfl (by linarith [small_degree_error_le (sc := sc) pol_110 (k := 2) (by norm_num)]) this

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
