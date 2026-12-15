module
public import P.WeightedResiduePairSum_M94630
public import P.FinsetSumMemCone_M52545
public import P.NormalizeEqSelfOfZero_M27767
public import P.SiegelUniformizationUnitShear_M44414
public import P.UltrafilterCoordinateApproximation_M26885
public import P.FiltrationEstimateOfIndep_M23301
public import P.PairedIntegralEqWeightIntegral_M81353
public import P.SiegelUniformizationCompEquiv_M37323
public import P.RatioLeLocalLifting_M92413
public import P.ProjectionActionEqZeroOfLoc_M30268
public import P.NonnegativeFamilyBoundZero_M16394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem residue_add_val_formula {q bounded_range_condition q' P Ω : ℕ} [NeZero q] [NeZero bounded_range_condition] [NeZero q'] (x₁ : ZMod q) (e : ZMod bounded_range_condition)
    (x' : ZMod q') (hP : P ∣ bounded_range_condition) (h_mem_2487 : Ω ∣ q) (hlo_168 : ¬ Ω ≤ x₁.val % Ω + bounded_range_condition * q') :
    (((x₁ + (e.val : ZMod q) + ((bounded_range_condition * x'.val : ℕ) : ZMod q)).val : ZMod P),
        (x₁ + (e.val : ZMod q) + ((bounded_range_condition * x'.val : ℕ) : ZMod q)).val / Ω) =
      ((((x₁.val + e.val : ℕ)) : ZMod P), x₁.val / Ω) := by
  have he : e.val < bounded_range_condition := ZMod.val_lt e
  have hx' : x'.val < q' := ZMod.val_lt x'
  have hx₁ : x₁.val < q := ZMod.val_lt x₁
  have hs : e.val + bounded_range_condition * x'.val < bounded_range_condition * q' := by
    have : bounded_range_condition * x'.val + bounded_range_condition ≤ bounded_range_condition * q' := by
      calc bounded_range_condition * x'.val + bounded_range_condition = bounded_range_condition * (x'.val + 1) := by ring
        _ ≤ bounded_range_condition * q' := Nat.mul_le_mul_left _ hx'
    omega
  have h_loc_11690 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · subst h; simp at hlo_168
    · exact h
  have orbit_height := Nat.div_add_mod' x₁.val Ω
  have hr := Nat.mod_lt x₁.val h_loc_11690
  have ha : x₁.val / Ω < q / Ω := Nat.div_lt_div_of_lt_of_dvd h_mem_2487 hx₁
  have hq : q / Ω * Ω = q := Nat.div_mul_cancel h_mem_2487
  have hle : (x₁.val / Ω + 1) * Ω ≤ q := by
    calc (x₁.val / Ω + 1) * Ω ≤ q / Ω * Ω := Nat.mul_le_mul_right _ ha
      _ = q := hq
  have hsum : x₁.val + (e.val + bounded_range_condition * x'.val) < q := by
    have : (x₁.val / Ω + 1) * Ω = x₁.val / Ω * Ω + Ω := by ring
    omega
  have hcast : x₁ + (e.val : ZMod q) + ((bounded_range_condition * x'.val : ℕ) : ZMod q) =
      ((x₁.val + (e.val + bounded_range_condition * x'.val) : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have com_102 : (x₁ + (e.val : ZMod q) + ((bounded_range_condition * x'.val : ℕ) : ZMod q)).val = x₁.val + (e.val + bounded_range_condition * x'.val) := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  rw [com_102]
  refine Prod.ext ?_ ?_
  · have h0 : ((bounded_range_condition : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff bounded_range_condition P).2 hP
    simp only
    push_cast
    rw [h0]; ring
  · simp only
    have hx : x₁.val + (e.val + bounded_range_condition * x'.val) = (x₁.val % Ω + (e.val + bounded_range_condition * x'.val)) + Ω * (x₁.val / Ω) := by
      have := Nat.mod_add_div x₁.val Ω
      omega
    rw [hx, Nat.add_mul_div_left _ _ h_loc_11690, Nat.div_eq_of_lt (by omega), zero_add]

private theorem card_filtered_polynomial_pairs {q Ω L : ℕ} [NeZero q] (h_mem_2487 : Ω ∣ q) (h_loc_11690 : 0 < Ω) :
    (((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℕ) : ℝ) / (Fintype.card (ZMod q) : ℝ) ≤
      (L : ℝ) / Ω := by
  classical
  set f : Fin (q / Ω) × Fin L → ZMod q := fun p => ((p.1.val * Ω + (Ω - L) + p.2.val : ℕ) : ZMod q)
  have hsub : (Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hxq : x.val < q := ZMod.val_lt x
    have hr := Nat.mod_lt x.val h_loc_11690
    refine ⟨(⟨x.val / Ω, Nat.div_lt_div_of_lt_of_dvd h_mem_2487 hxq⟩, ⟨x.val % Ω - (Ω - L), by omega⟩), ?_⟩
    simp only [f]
    have orbit_height := Nat.div_add_mod' x.val Ω
    have : x.val / Ω * Ω + (Ω - L) + (x.val % Ω - (Ω - L)) = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ZMod.card, div_le_div_iff₀ tan_101 (by exact_mod_cast h_loc_11690)]
  have h1 : ((q / Ω : ℕ) : ℝ) * Ω = q := by exact_mod_cast Nat.div_mul_cancel h_mem_2487
  calc ((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℝ) * Ω
      ≤ ((q / Ω * L : ℕ) : ℝ) * Ω := by gcongr
    _ = L * q := by rw [← h1]; push_cast; ring_nf

private theorem local_comp {Γ Δ : Type} {V : characteristic_locus → Γ} (hV : Loc V) (f : Γ → Δ) : Loc (fun ω => f (V ω)) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun ω ω' h => congrArg f (hI h)⟩

private theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B :=
  measureReal_mono (fun ω hω => h ω hω)

private theorem residue_quotient_mismatch_bound {K : Type} [Field K] (W : NormalizedMeasureAction K) {P q Ω : ℕ} [NeZero P] [NeZero q]
    {V : characteristic_locus → ((ZMod P × ZMod q) × (ZMod P × ZMod q))} (hV : Loc V) {τ T : ℝ}
    (hpr : thi_100 (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω) ≠ ((V ω).2.1, (V ω).2.2.val / Ω)) ≤ τ)
    (hτ : τ ≤ 1 / 2) (hT : Real.log ((P : ℝ) * q) ≤ T) :
    dist (witt_lift_matrix_condition W fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) (witt_lift_matrix_condition W fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) ≤
      2 * exists_uniform_approximation_exponent τ T := by
  let g : ZMod P × ZMod q → ZMod P × Fin q := fun p =>
    (p.1, ⟨p.2.val / Ω, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt p.2)⟩)
  have e1 : witt_lift_matrix_condition W (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) = witt_lift_matrix_condition W (fun ω => g (V ω).1) :=
    ResidueIntegration_2.valuation_matrix_congr (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  have e2 : witt_lift_matrix_condition W (fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) = witt_lift_matrix_condition W (fun ω => g (V ω).2) :=
    ResidueIntegration_2.valuation_matrix_congr (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  rw [e1, e2]
  refine dist_le_of_rare_disagreement_1 W (local_comp hV (fun v => g v.1)) (local_comp hV (fun v => g v.2)) ?_ hτ ?_
  · refine le_trans (frame_matrix_mul_apply_mono_1 fun ω h => ?_) hpr
    intro h'; apply h
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h' ⊢; exact h'
  · simpa [Fintype.card_prod, ZMod.card] using hT

private theorem loc_pair {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Loc Z) (h' : Loc Z') :
    Loc (fun ω => (Z ω, Z' ω)) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨I ∪ I', fun ω ω' hh => ?_⟩
  exact Prod.ext (hI fun i hi => hh i (by simp [hi])) (hI' fun i hi => hh i (by simp [hi]))

private theorem coordinate_event_relation {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' bounded_range_condition : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (bounded_range_condition α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
    (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)) (hU : siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    siegel_uniformization_1 (fun ω k => residue_family_transform ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (bounded_range_condition k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((bounded_range_condition k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := Ari_102.number_field_zeta_condition.ResidueDistributions.siegel_uniformization_comp_equiv hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (residue_family_transform ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, residue_family_transform]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact siegel_uniformization_fst_of_prod h1

private theorem scale_ratio_le_fourth_power {T β Ω L Q : ℝ} {c' : ℕ} (hc : 40 ≤ c') (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_mem_2487 : 0 < Ω)
    (hL : 0 ≤ L) (h1 : L * (β * T) ^ (2 * c') ≤ Q) (h2 : Q ≤ 2 * T ^ c' * Ω) :
    L / Ω ≤ ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have hme_102 : (0 : ℝ) < T ^ c' := by positivity
  have hA : T ^ (2 * c') ≤ (β * T) ^ (2 * c') :=
    pow_le_pow_left₀ adj_101.le (by nlinarith) _
  have h_ne_zero_522 : L * (T ^ c' * T ^ c') ≤ 2 * T ^ c' * Ω := by
    calc L * (T ^ c' * T ^ c') = L * T ^ (2 * c') := by rw [two_mul, pow_add]
      _ ≤ L * (β * T) ^ (2 * c') := mul_le_mul_of_nonneg_left hA hL
      _ ≤ Q := h1
      _ ≤ 2 * T ^ c' * Ω := h2
  have h_le_8460 : L * T ^ c' ≤ 2 * Ω := by
    have : T ^ c' * (L * T ^ c') ≤ T ^ c' * (2 * Ω) := by nlinarith
    exact le_of_mul_le_mul_left this hme_102
  have h_loc_19667 : (2 : ℝ) ^ 17 ≤ T ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
  have h_loc_15676 : 2 * (2 * T) ^ 16 ≤ T ^ c' := by
    calc 2 * (2 * T) ^ 16 = 2 ^ 17 * T ^ 16 := by ring
      _ ≤ T ^ 24 * T ^ 16 := by gcongr
      _ = T ^ 40 := by ring
      _ ≤ T ^ c' := pow_le_pow_right₀ pol_110 hc
  rw [div_le_iff₀ h_mem_2487, show ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 * Ω = Ω / (2 * T) ^ 16 by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_loc_15676 hL]

private theorem local_model_size_bound {T S z β M : ℝ} (hT : 100 ≤ T) (hS : 1 ≤ S) (hz : 0 ≤ z) (h_mem_158 : z ≤ S)
    (integral_polynomial_data_1 : S ^ 4 ≤ T) (hβ : 0 < β) (first_period_eq : 0 ≤ M) (hM : M ≤ S * T) :
    2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) ≤ M * β / (2 * S ^ 2) := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have hsq : √T ≤ T := by
    rw [Real.sqrt_le_left adj_101.le]; nlinarith
  have h_le_4414 : 0 ≤ √T := Real.sqrt_nonneg T
  have hlo_102 : √T * M * z * (2 * S ^ 2) ≤ T ^ 4 := by
    calc √T * M * z * (2 * S ^ 2) ≤ T * (S * T) * S * (2 * S ^ 2) := by gcongr
      _ = 2 * S ^ 4 * T ^ 2 := by ring
      _ ≤ 2 * T * T ^ 2 := by gcongr
      _ ≤ T ^ 4 := by nlinarith [pow_pos adj_101 2, pow_pos adj_101 3]
  have hL : 2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) =
      M * β * (√T * M * z / T ^ 4) := by
    field_simp
  have h1 : √T * M * z / T ^ 4 ≤ 1 / (2 * S ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hL]
  calc M * β * (√T * M * z / T ^ 4) ≤ M * β * (1 / (2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * β / (2 * S ^ 2) := by ring

theorem prime_weight_family_bound (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (ch : Finset σ) (q' bounded_range_condition : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (bounded_range_condition α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α) →
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
      (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)), siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.prime_pairing (Q j) (w.invariant_pair_value N J (residue_family_transform ch X₁ E X'))
        (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω (Q j) (A j) (residue_family_transform ch X₁ E X')) ≤
      w.prime_pairing (Q j) (w.invariant_pair_value N J (residue_family_transform ch X₁ E X')) (w.weighted_residue_pair_sum (ultrascale_ball_weight sc g) Ω (Q j) (A j) X₁ E) +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
  refine ⟨40, fun c' hc' w _ sc g S z hM σ _ _ N a q Ω _ hF J ch q' bounded_range_condition _ _ m Q A _ h_loc_21966 h_subset_22 h_le_7275 hq'
    X₁ E X' hU j => ?_⟩
  have : NeZero ((Q j : ℕ)) := ⟨(Q j).2.ne_zero⟩
  set X := residue_family_transform ch X₁ E X' with h_loc_21112
  set W := w.A.toNormalizedMeasureAction with hW
  set t := ultrascale_ball_weight sc g with ht
  set s := Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A j with hs
  set adjoint_translation_formula : ℝ := 2 * sc.T with polynomial_relation_iff
  set e0 : ℝ := 1 / adjoint_translation_formula ^ 3 with he0
  set τ₀ : ℝ := (e0 / adjoint_translation_formula) ^ 4 with h_loc_6163
  have h_le_5808 : siegel_uniformization_1 (fun ω k => X k ω) := coordinate_event_relation ch X₁ E X' hU
  have h_loc_327 : ∀ k, siegel_uniformization_1 (X₁ k) := fun k => siegel_uniformization_coordinate_3 (siegel_uniformization_fst_of_prod hU) k
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c' := by omega
  have h_mem_2083 : sc.T ^ c' ≤ g.β := hM.log_terms_le_fractional_powers.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h_mem_2083
  have hS1 : 1 ≤ S := by linarith [hM.one_le_z, hM.valuation_bound_of_transcendental_ratio]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by omega)) hM.pow_le_scale_1
  have integral_polynomial_data_1 : S ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.pow_le_scale_1
  have h_loc_11690 : ∀ α, 0 < Ω α := by
    intro α
    rcases Nat.eq_zero_or_pos (Ω α) with h | h
    · have := hF.omega_dvd_modulus α
      rw [h, zero_dvd_iff] at this
      exact absurd this (NeZero.ne (q α))
    · exact h
  have hτ : ∀ α ∈ ch, (bounded_range_condition α * q' α : ℝ) / Ω α ≤ τ₀ := by
    intro α hα
    exact scale_ratio_le_fourth_power (Q := (q α : ℝ)) hc' hT h_le_1699 (by exact_mod_cast h_loc_11690 α) (by positivity) (hq' α hα)
      (hF.omega_mul_upsilon_le_exp α)
  have h_le_7683 : τ₀ ≤ 1 / 2 := by
    have hu0 : 0 ≤ e0 / adjoint_translation_formula := by positivity
    have hu : e0 / adjoint_translation_formula ≤ 1 / 2 := by
      rw [he0, polynomial_relation_iff, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ 2 * sc.T by linarith) 3]
    calc τ₀ = (e0 / adjoint_translation_formula) ^ 4 := rfl
      _ ≤ e0 / adjoint_translation_formula := pow_le_of_le_one hu0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := hu
  have exh_100 : ∀ α, Real.log (((Q j : ℕ) : ℝ) * q α) ≤ adjoint_translation_formula := by
    intro α
    have hP0 : (0 : ℝ) < ((Q j : ℕ) : ℝ) := by exact_mod_cast (Q j).2.pos
    have tan_101 : (0 : ℝ) < (q α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [Real.log_mul hP0.ne' tan_101.ne']
    have h1 : Real.log ((Q j : ℕ) : ℝ) ≤ sc.T :=
      (Real.log_le_log hP0 (h_loc_21966 j).2).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : Real.log (q α) ≤ sc.T := (hF.measure_eq_1 α).trans (hM.valuation_bound_of_transcendental_ratio.trans hST)
    rw [polynomial_relation_iff]; linarith
  have hk : ∀ k ∈ s, dist (witt_lift_matrix_condition W fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1))
      (witt_lift_matrix_condition W fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) ≤
      2 * exists_uniform_approximation_exponent τ₀ adjoint_translation_formula := by
    intro k hk
    have h_loc_24641 : k.1 ∈ A j := (Finset.mem_filter.1 hk).2
    have h_mem_1137 : k.1 ∈ ch := h_subset_22 j h_loc_24641
    have hdvd : (Q j : ℕ) ∣ bounded_range_condition k.1 := by
      rw [h_le_7275 _ h_mem_1137, prime_incidence_weight]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_loc_24641⟩)
    refine residue_quotient_mismatch_bound (V := fun ω => ((((X k ω).val : ZMod (Q j : ℕ)), X k ω),
      ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), X₁ k ω))) W ?_ ?_ h_le_7683 (exh_100 k.1)
    · exact local_comp (loc_pair h_le_5808.1 hU.1) (fun p => ((((p.1 k).val : ZMod (Q j : ℕ)), p.1 k),
        ((((p.2 k).1.val + (p.2 k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (p.2 k).1)))
    · refine le_trans (frame_matrix_mul_apply_mono_1 (B := fun ω => X₁ k ω ∈
        (Finset.univ.filter fun x : ZMod (q k.1) => Ω k.1 ≤ x.val % Ω k.1 + bounded_range_condition k.1 * q' k.1)) fun ω eva_108 => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlo_168
        apply eva_108
        have := residue_add_val_formula (X₁ k ω) (E k ω) (X' k ω) hdvd (hF.omega_dvd_modulus k.1) hlo_168
        simp only [X, residue_family_transform, h_mem_1137, ↓reduceIte]
        exact this
      · refine (Ari_102.number_field_zeta_condition.ResidueDistributions.event_probability_le_card_ratio (h_loc_327 k) _).trans ?_
        refine (card_filtered_polynomial_pairs (hF.omega_dvd_modulus k.1) (h_loc_11690 k.1)).trans ?_
        have := hτ k.1 h_mem_1137
        push_cast at this ⊢
        exact this
  have h_loc_14216 : ∀ k, Loc (fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1)) := fun k =>
    local_comp h_le_5808.1 (fun v => (((v k).val : ZMod (Q j : ℕ)), (v k).val / Ω k.1))
  have h_loc_6108 : ∀ k, Loc (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) :=
    fun k => local_comp hU.1 (fun v => ((((v k).1.val + (v k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (v k).1.val / Ω k.1))
  have hx0 : (w.line_estimate_of_local_max N t Ω (Q j) (A j) X).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    w.projection_weighted_sum_eq_zero s (fun _ => t.toNNReal) _ (fun k _ => projection_action_eq_zero_of_loc W (h_loc_14216 k))
  have h_le_2045 : (w.weighted_residue_pair_sum t Ω (Q j) (A j) X₁ E).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    w.projection_weighted_sum_eq_zero s (fun _ => t.toNNReal) _ (fun k _ => projection_action_eq_zero_of_loc W (h_loc_6108 k))
  have hy0 : (w.invariant_pair_value N J X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    have : w.invariant_pair_value N J X = w.weighted_approximation_family (fun k : σ × Fin N => J k.1) (fun _ => 1) X := by
      simp only [FlatUltrafilterModel.invariant_pair_value, FlatUltrafilterModel.weighted_approximation_family, FlatUltrafilterModel.invariant_approximation_element, one_smul]
    rw [this]
    exact w.invariant_approximation_mem_polar_cone _ _ h_le_5808
  have h_le_4671 : isi_100 (w.invariant_pair_value N J X) ≤ 2 * √sc.T * (Fintype.card (σ × Fin N) : ℝ) :=
    ultrafilter_coordinate_approximation w sc (fun k : σ × Fin N => J k.1) X h_le_5808
  have h_le_114 : 0 ≤ exists_uniform_approximation_exponent τ₀ adjoint_translation_formula := Real.sqrt_nonneg _
  have hdist : dist (w.line_estimate_of_local_max N t Ω (Q j) (A j) X) (w.weighted_residue_pair_sum t Ω (Q j) (A j) X₁ E) ≤
      (Fintype.card (σ × Fin N) : ℝ) * ((t.toNNReal : ℝ) * (2 * exists_uniform_approximation_exponent τ₀ adjoint_translation_formula)) := by
    unfold FlatUltrafilterModel.line_estimate_of_local_max FlatUltrafilterModel.weighted_residue_pair_sum
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ((Finset.sum_le_sum (g := fun _ => (t.toNNReal : ℝ) * (2 * exists_uniform_approximation_exponent τ₀ adjoint_translation_formula)) fun k galois_compatibility_of_surjective_hom => ?_).trans ?_)
    · exact (MetricCone.dist_smul_smul _ _ _).le.trans (mul_le_mul_of_nonneg_left (hk k galois_compatibility_of_surjective_hom) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_univ _
  have h_loc_11946 : exists_uniform_approximation_exponent τ₀ adjoint_translation_formula ≤ 2 * e0 / adjoint_translation_formula :=
    approximation_exponent_le_2 (by rw [polynomial_relation_iff]; linarith) (by positivity)
      (by rw [he0]; exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by rw [polynomial_relation_iff]; linarith) (by norm_num))) (by positivity) le_rfl
  have hl := abs_pairing_sub_le (w.A.pl (Q j)) hy0 hy0 hx0 h_le_2045
  rw [dist_self, zero_mul, add_zero] at hl
  have hlt := (abs_le.1 hl).2
  have exc_101 : 0 ≤ t := by rw [ht, ultrascale_ball_weight]; have := g.beta_condition; positivity
  have h_le_5982 : (t.toNNReal : ℝ) ≤ 2 * z * g.β := by
    rw [Real.coe_toNNReal _ exc_101, ht, ultrascale_ball_weight]
    have hn : (sc.n : ℝ) ≤ z := hM.scale_error_le_fourth_pow
    have := g.beta_condition
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn this.le) hM.exp_le_pow_mul_exp (Real.exp_pos _).le
            (mul_nonneg (by linarith [hM.one_le_z]) this.le)
      _ = 2 * z * g.β := by ring
  have first_period_eq : (Fintype.card (σ × Fin N) : ℝ) = ((Fintype.card σ * N : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_le_5587 : ((Fintype.card σ * N : ℕ) : ℝ) ≤ S * sc.T := by
    push_cast
    have hN : (N : ℝ) ≤ sc.T := hF.period_index_le_exp.trans (by
      calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    exact mul_le_mul hF.card_le hN (by positivity) (by linarith)
  have height_bound_prod : isi_100 (w.invariant_pair_value N J X) * dist (w.line_estimate_of_local_max N t Ω (Q j) (A j) X) (w.weighted_residue_pair_sum t Ω (Q j) (A j) X₁ E) ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
    rw [first_period_eq] at h_le_4671 hdist
    refine (mul_le_mul h_le_4671 hdist dist_nonneg (by positivity)).trans ?_
    refine le_trans ?_ (local_model_size_bound hT hS1 (by linarith [hM.one_le_z]) hM.valuation_bound_of_transcendental_ratio integral_polynomial_data_1 g.beta_condition (by positivity) h_le_5587)
    have hf2 : 2 * exists_uniform_approximation_exponent τ₀ adjoint_translation_formula ≤ 2 * (2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T)) := by
      have : 2 * e0 / adjoint_translation_formula = 2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T) := by rw [he0, polynomial_relation_iff]
      linarith
    gcongr
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM.one_le_z])) g.beta_condition.le
  unfold FlatUltrafilterModel.prime_pairing at hlt ⊢
  linarith

end ExtendedRiemannHypothesis_1
