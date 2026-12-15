module
public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.SquareCornerBoundsMap_M16091
public import P.SumCharacterSplit_M03621
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularAverages

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem twenty_le_log {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 20 ≤ Real.log S₁ := by
  have he : Real.exp 20 < 10 ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 20 := by gcongr
      _ ≤ 10 ^ 9 := by norm_num
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem logarithmic_scale_estimate {S₁ δ θ u : ℝ} (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ δ) (h_ne_zero_1249 : 0 ≤ θ)
    (hδ1 : δ ≤ 1) (hθ : θ ≤ 1) (hu : 1 ≤ u) (hs : Real.sqrt 2 * u ≤ S₁) :
    200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20 ≤ 2000 * u * Real.log S₁ := by
  have hL := twenty_le_log hS₁
  have hS0 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have rea_104 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hr1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have finite_family_of_valuation_bound : 0 < Real.sqrt 2 * u := by positivity
  have hSd : 1 ≤ S₁ * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have exh_100 : Real.log (Real.sqrt 2 * u / δ) ≤ 2 * Real.log S₁ := by
    have h1 : Real.sqrt 2 * u / δ ≤ S₁ * S₁ := by
      rw [div_le_iff₀ prime_bound_le]
      nlinarith
    calc Real.log (Real.sqrt 2 * u / δ) ≤ Real.log (S₁ * S₁) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hS0.ne' hS0.ne']; ring
  have hB : 1 + Real.log (Real.sqrt 2 * u / δ) ≤ 2.05 * Real.log S₁ := by linarith
  have hA : 0 ≤ 1 + Real.log (Real.sqrt 2 * u / δ) := by
    have h1 : 1 ≤ Real.sqrt 2 * u / δ := by
      rw [le_div_iff₀ prime_bound_le]; nlinarith
    have := Real.log_nonneg h1; linarith
  have hC : 200 * (θ + 2) * (Real.sqrt 2 * u) ≤ 600 * 1.415 * u := by nlinarith
  have analytic_geometry : 0 ≤ 200 * (θ + 2) * (Real.sqrt 2 * u) := by positivity
  calc 200 * (θ + 2) * (Real.sqrt 2 * u) * (1 + Real.log (Real.sqrt 2 * u / δ)) + 20
      ≤ 600 * 1.415 * u * (2.05 * Real.log S₁) + 20 := by gcongr
    _ ≤ 2000 * u * Real.log S₁ := by nlinarith

theorem separated_scale_bound {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {S S₁ hle_112 z R D o : ℝ} {θ : ℝ≥0}
    (hr : SeparatedScaleBounds S S₁ hle_112) (hθ : θ ≤ 1) (hz : 1 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    (hq' : ∀ α, (q' α : ℝ) ≤ q α) (h_loc_5860 : (Fintype.card σ : ℝ) * z ≤ S₁)
    (hR : R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D ≤ S / 10 ^ 10)
    {y : Inv_100 w (∀ α, ZMod (q α))} (h : cartier_image_condition y R D o) :
    cartier_image_condition (prime_power_residue_family_condition.invariant_siegel_sum θ q' y) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * hle_112) := by
  have hS₁ := hr.power_lower_bound
  have hS0 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  have hM : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u := Real.sqrt (Fintype.card σ * z) with h_arg_6372
  have h_loc_18622 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hu1 : 1 ≤ u := by rw [h_arg_6372, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu2 : u ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by positivity)
  have rea_104 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 * u := by nlinarith
  have hsS : Real.sqrt 2 * u ≤ S₁ := by
    have h2 : (Real.sqrt 2 * u) ^ 2 ≤ S₁ ^ 2 := by
      rw [mul_pow, rea_104, hu2]; nlinarith
    nlinarith [h2]
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_loc_12463 : ∀ α, (0 : ℝ) < q' α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))
  have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun α _ => (h_mem_1226 α).ne')
      (Finset.prod_ne_zero_iff.2 fun α _ => (h_loc_12463 α).ne'),
      Real.log_prod (fun α _ => (h_mem_1226 α).ne'), Real.log_prod (fun α _ => (h_loc_12463 α).ne'),
      mul_pow, rea_104, hu2]
    have h1 : ∑ α, Real.log (q α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hq α
        _ = Fintype.card σ * z := by simp
    have h2 : ∑ α, Real.log (q' α) ≤ Fintype.card σ * z := by
      calc ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z :=
            Finset.sum_le_sum fun α _ => (Real.log_le_log (h_loc_12463 α) (hq' α)).trans (hq α)
        _ = Fintype.card σ * z := by simp
    linarith
  have h_le_2273 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have h_loc_1503 := logarithmic_scale_estimate hS₁ hr.inv_scale_le h_ne_zero_1249 hr.inv_le_one_1 h_le_2273 hu1 hsS
  have hL := twenty_le_log hS₁
  have hpos : 0 ≤ 2000 * u * Real.log S₁ := by positivity
  have h_loc_2220 := hr.bound_refl
  have h1 := prime_power_residue_family_condition.residue_log_size_bound (q' := q') hr θ (by linarith) hs1 hsS hH (by linarith) (by linarith)
    (by linarith) h
  unfold prime_power_residue_family_condition.invariant_siegel_sum
  refine cartier_image_condition_mono (cartier_image_reindex _ h1) (by linarith) le_rfl ?_
  nlinarith


theorem affine_relation_scale_root_1 {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).AffineRelationSystem m k₀ k₁) (α : σ) : (scale_root_certificates_1 θ P α).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k eva_108 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => eva_108 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

theorem concatenate_capped_root {σ : Type} (θ : ℝ≥0) (P : σ → RootEnumerationCertificate) (h η : ℝ) (α : σ) :
    (scale_root_certificates_1 θ P α).concatenate_intervals h η = fun j μ => min ((P α).concatenate_intervals h η j μ) θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, scale_root_certificates_1]
  split_ifs <;> simp

theorem concatenate_intervals_scale_root {σ : Type} (θ : ℝ≥0) (P : σ → RootEnumerationCertificate) (h η : ℝ) (α : σ) :
    (scale_root_certificates θ P α).concatenate_intervals h η = fun j μ => (P α).concatenate_intervals h η j μ - θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, scale_root_certificates]
  split_ifs <;> simp

theorem residue_scale_le {sc : RationalUltrascale} (hT : 1 ≤ sc.T) : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ o₁ sc := by
  unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale o₁ prime_power_residue_family_condition.neg_mul_error_bound
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)


theorem square_corner_bounds_sum {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ x : σ ⊕ σ, Inv_100 w (ZMod (Sum.elim q q' x))) :
    SquareCornerBounds (exi_108 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
        (Inv_100.box (Inv_100.wei_100 fun α => F (Sum.inl α)) (Inv_100.wei_100 fun α => F (Sum.inr α)))) (Inv_100.wei_100 F) 0 := by
  intro X hX
  obtain ⟨h_loc_20584, hI⟩ := (joint_iff_marginals_and_independence (E := fun x o => X o x)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hI
    (x := fun x => (F x).Y fun o => X o x) fun x =>
      ⟨mem_polar_cone_of_action_eq_zero ((F x).mean _ (h_loc_20584 x)), (F x).fix _ (h_loc_20584 x)⟩
  have heq : (exi_108 (Equiv.sumPiEquivProdPi fun x => ZMod (Sum.elim q q' x)) (PrimeLocalAnalysis.uniform_fibers_of_equiv _)
      (Inv_100.box (Inv_100.wei_100 fun α => F (Sum.inl α)) (Inv_100.wei_100 fun α => F (Sum.inr α)))).Y X = (Inv_100.wei_100 F).Y X := by
    show _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun x => (F x).Y fun o => X o x)
    rw [sum_character_split hK hmem]
    rfl
  rw [heq, dist_self]

theorem residue_moment_bounds_cast_2 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (ζ : ResidueCellEstimate w sc q a) (hζ : prime_power_residue_family_condition.ResidueMomentBounds ζ) : prime_power_residue_family_condition.ResidueMomentBounds (e ▸ ζ) ∧ (e ▸ ζ).toInv_100 = ζ.toInv_100 := by
  subst e; exact ⟨hζ, rfl⟩

theorem invariant_pair_approximation_congr {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (h : Nonempty (w.InvariantPairApproximation sc Q a)) : Nonempty (w.InvariantPairApproximation sc Q b) := by
  subst e; exact h

theorem affine_relations_midpoint {P P' : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (hP' : P'.AffineRelationSystem m k₀ k₁) :
    RootEnumerationCertificate.AffineRelationSystem (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_loc_21736, h2', h_loc_24669, h_loc_2751⟩ := hP'
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k eva_108 => ?_⟩
  · have := add_le_add (h1 k hab) (h_loc_21736 k hab)
    show (1 / 2 : ℝ≥0) * (P b k + P' b k) ≤ (1 / 2 : ℝ≥0) * (P a k + P' a k)
    gcongr
  · have := add_le_add (h2 i k) (h2' i k)
    calc (1 / 2 : ℝ≥0) * (P i k + P' i k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · simp [h3 i k hi, h_loc_24669 i k hi]
  · by_cases h0 : P i k = 0
    · refine h_loc_2751 i k fun h_loc_23187 => eva_108 ?_
      simp [h0, h_loc_23187]
    · exact h4 i k h0

theorem concatenate_intervals_add_min (P P' : RootEnumerationCertificate) (h η : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => (1 / 2 : ℝ≥0) * (P j k + P' j k)) h η = (1 / 2 : ℝ≥0) • (P.concatenate_intervals h η + P'.concatenate_intervals h η) := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem square_corner_bounds_mono_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (he : e ≤ e') : SquareCornerBounds y y' e' := fun X hX => (h X hX).trans he

theorem valuation_sub_mul_lt_of_close {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' y'' : Inv_100 w Γ} {e e' : ℝ}
    (h : SquareCornerBounds y y' e) (h' : SquareCornerBounds y' y'' e') : SquareCornerBounds y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))


theorem exists_nat_exp_le_log_le {x : ℝ} (hx : 0 ≤ x) :
    ∃ N : ℕ, 1 ≤ N ∧ Real.exp x ≤ N ∧ Real.log N ≤ x + 1 := by
  refine ⟨⌈Real.exp x⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  · have h1 : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h3 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]; nlinarith
    have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos x)
    calc Real.log ⌈Real.exp x⌉₊ ≤ Real.log (Real.exp (x + 1)) := Real.log_le_log hpos (by linarith)
      _ = x + 1 := Real.log_exp _

theorem exists_pair_of_moduli {σ : Type} {q : σ → ℕ} [∀ α, NeZero (q α)] {T lo U : ℝ}
    (hT : (10 : ℝ) ^ 5000 ≤ T) (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U)
    (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q Q₂ : σ → ℕ, (∀ α, 1 ≤ Q α) ∧ (∀ α, 1 ≤ Q₂ α) ∧
      (∀ α, (q α : ℝ) * T ^ 10 ≤ Q α) ∧ (∀ α, (Q α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le adj_101]
    have := Real.exp_one_lt_d9
    have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans (le_trans this.le (by norm_num)) (le_trans hlo_156 hT)
  have h_ne_zero_1243 : T ^ 10 = Real.exp (10 * Real.log T) := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have tan_101 : ∀ α, 0 ≤ Real.log (q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  set x : σ → ℝ := fun α => max lo (Real.log (q α) + 10 * Real.log T) with hx
  have hx0 : ∀ α, 0 ≤ x α := fun α => le_max_of_le_right (by linarith [tan_101 α])
  choose Q h_loc_3705 hQe hQl using fun α => exists_nat_exp_le_log_le (hx0 α)
  choose Q₂ h_loc_1114 h_loc_23159 h_arg_4254 using fun α => exists_nat_exp_le_log_le (x := x α + 1 + 10 * Real.log T) (by linarith [hx0 α])
  have h_lt_421 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_loc_3705 α
  have h_loc_4401 : ∀ α, (0 : ℝ) < Q₂ α := fun α => by exact_mod_cast h_loc_1114 α
  have hxl : ∀ α, lo ≤ x α := fun α => le_max_left _ _
  have hxu : ∀ α, x α + 2 + 10 * Real.log T ≤ U + 30 * Real.log T := fun α => by
    have h1 : x α ≤ U + 20 * Real.log T - 2 := max_le (by linarith) (by linarith [h_mem_2319 α])
    linarith
  refine ⟨Q, Q₂, h_loc_3705, h_loc_1114, fun α => ?_, fun α => ?_, fun α => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log (h_mem_1226 α), h_ne_zero_1243]
      _ ≤ Real.exp (x α) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ Q α := hQe α
  · have h1 : (Q α : ℝ) ≤ Real.exp (x α + 1) := by
      rw [← Real.exp_log (h_lt_421 α)]; exact Real.exp_le_exp.2 (hQl α)
    calc (Q α : ℝ) * T ^ 10 ≤ Real.exp (x α + 1) * Real.exp (10 * Real.log T) := by
          rw [h_ne_zero_1243]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (x α + 1 + 10 * Real.log T) := by rw [← Real.exp_add]
      _ ≤ Q₂ α := h_loc_23159 α
  · rw [Real.le_log_iff_exp_le (h_lt_421 α)]
    exact (Real.exp_le_exp.2 (hxl α)).trans (hQe α)
  · linarith [hQl α, hxu α]
  · rw [Real.le_log_iff_exp_le (h_loc_4401 α)]
    exact (Real.exp_le_exp.2 (by linarith [hxl α])).trans (h_loc_23159 α)
  · linarith [h_arg_4254 α, hxu α]

end ExtendedRiemannHypothesis_1.ModularAverages
