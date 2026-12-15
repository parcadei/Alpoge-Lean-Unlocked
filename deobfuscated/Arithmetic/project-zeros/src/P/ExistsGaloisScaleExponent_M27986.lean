module

public import P.GaloisApproximationFamily_M41934
public import P.PadicValuationUniformEstimate_M45706
public import P.SiegelUniformizationCoordinate_M48199
public import P.SumCharacterSplit_M03621
public import P.IndepConstOfLoc_M06101
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

theorem exists_galois_scale_exponent (hS : galois_field_bound) : ∃ cS : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → ValuativeRankOneBounds g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals) (P : Nat.Primes) (s : σ → ℝ)
    (ST : GaloisApproximationFamily w sc g S hi q J P s cS),
    (∀ α, (S α).rooted_direction_relation (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → (P : ℝ) ≤ sc.T → (Fintype.card σ : ℝ) ≤ sc.T →
    (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (U : ∀ α, characteristic_locus → ZMod (ST.exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → ZMod (ST.D α * ST.h ^ 2)),
      siegel_uniformization_1 (fun ω α => (U α ω, upper_half_plane_quadruple α ω)) →
      dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple))
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (upper_half_plane_quadruple α ω).val : ℕ) : ZMod (ST.exponents α))) ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := padic_valuation_uniform_estimate hS
  refine ⟨c, ?_⟩
  intro w sc g σ _ _ S hi q _ J P s ST h_arg_7052 hf h_le_7061 hcard hs U upper_half_plane_quadruple hU
  obtain ⟨h_loc_10146, hn', h_loc_22453, hY', hT'⟩ := ST.cubed_scale_parameters
  have h_loc_2028 : FiniteMeasureScaleBounds c ST.sc' g := ST.galois_measure_condition_3
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_10516 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg adj_101.le (by linarith)) (by linarith)
    nlinarith [h3]
  have h_le_6995 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_loc_22088, -⟩ := h_loc_2028.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_loc_22088
  have h_ne_zero_861 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_loc_4302 : (P : ℝ) ≤ ST.sc'.T := by rw [hT']; exact h_le_7061.trans h_loc_10516
  have h_loc_16641 : (2 * Fintype.card σ + 1 : ℝ) ≤ ST.sc'.T := by
    rw [hT']
    have h_le_4992 : (10000 : ℝ) ≤ sc.T * sc.T := by nlinarith
    have : sc.T * 10000 ≤ sc.T ^ 3 := by
      rw [show sc.T ^ 3 = sc.T * (sc.T * sc.T) by ring]
      exact mul_le_mul_of_nonneg_left h_le_4992 adj_101.le
    linarith
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le adj_101 h_loc_10516) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_loc_10516 hβ.le)⟩
  obtain ⟨root_span_mod, hme_110⟩ : ∃ root_span_mod : Finset σ → ∀ α, characteristic_locus → ZMod (ST.exponents α), root_span_mod = fun A α =>
      if α ∈ A then (fun ω => U α ω - ((P * (upper_half_plane_quadruple α ω).val : ℕ) : ZMod (ST.exponents α))) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → characteristic_locus → ℤ,
      V = fun A k => k.elim (fun α => exists_uniform_adjoint_residual_bound (root_span_mod A α)) (fun α => exists_uniform_adjoint_residual_bound (upper_half_plane_quadruple α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.A.M.F, x = fun A => prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixParameterBounds α).Y (root_span_mod A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.local_section_transform α).Y (upper_half_plane_quadruple α)) := ⟨_, rfl⟩
  have h_loc_8230 : ∀ A : Finset σ, siegel_uniformization_1 (fun ω α => (root_span_mod A α ω, upper_half_plane_quadruple α ω)) := by
    intro A
    let e : (∀ α, ZMod (ST.exponents α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.exponents α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then (t α).1 - ((P * (t α).2.val : ℕ) : ZMod (ST.exponents α)) else (t α).1,
          (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 + ((P * (t α).2.val : ℕ) : ZMod (ST.exponents α)) else (t α).1,
          (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h] }
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [hme_110, e, hα]
  have h_loc_7251 : ∀ A α, siegel_uniformization_1 (root_span_mod A α) ∧ siegel_uniformization_1 (upper_half_plane_quadruple α) ∧ Indep (root_span_mod A α) (upper_half_plane_quadruple α) := fun A α =>
    uniform_pair_iff.1 ((joint_iff_marginals_and_independence.1 (h_loc_8230 A)).1 α)
  have trace_bound_of_entry_bounds : ∀ A, w.galois_approximation_condition ST.sc' (fun k : σ ⊕ σ => k.elim
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 0)
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.parameter_estimate (root_span_mod A) upper_half_plane_quadruple (fun α => (h_loc_7251 A α).1) (fun α => (h_loc_7251 A α).2.1)
  have h_loc_11213 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : σ ⊕ σ → characteristic_locus → ZMod ((P' : ℕ) ^ ST.sc'.n),
      siegel_uniformization_1 (fun ω k => E k ω) ∧ ∀ k, thi_100 (fun ω => E k ω ≠ derivation_residue_set _ (V A k) ω) ≤ ST.sc'.τ / 4 := by
    intro A P' hP'
    let quadratic_form_eq_neg_trace : σ ⊕ σ → ℕ := fun k => k.elim ST.exponents (fun α => ST.D α * ST.h ^ 2)
    haveI h_ne_zero_1187 : ∀ k, NeZero (quadratic_form_eq_neg_trace k) := fun k => by
      cases k with
      | inl α => exact ST.value_ne_zero α
      | inr α => exact ST.mul_sq_ne_zero α
    let X : (k : σ ⊕ σ) → characteristic_locus → ZMod (quadratic_form_eq_neg_trace k) := fun k => match k with
      | .inl α => root_span_mod A α
      | .inr α => upper_half_plane_quadruple α
    let e : (∀ α, ZMod (ST.exponents α) × ZMod (ST.D α * ST.h ^ 2)) ≃ (∀ k, ZMod (quadratic_form_eq_neg_trace k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : siegel_uniformization_1 fun ω k => X k ω := by
      have h := FiniteMeasureModels.siegel_uniformization_comp_equiv (h_loc_8230 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_loc_19448 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.exists_computable_growth_exponent P' hP').2
    have hP0 : (0 : ℝ) ≤ (P' : ℝ) := Nat.cast_nonneg _
    have h_loc_22842 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_loc_19448 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
    have h_le_4907 : 0 < ST.sc'.τ := ST.sc'.tau_pos
    have h_loc_15676 : ∀ k, 4 * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (quadratic_form_eq_neg_trace k : ℝ) ∧ ST.sc'.Y ^ ST.sc'.n ≤ (quadratic_form_eq_neg_trace k : ℝ) := by
      intro k
      have h_mem_1528 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg (hP0.trans h_loc_19448) _
      cases k with
      | inl α =>
        have h1 := ST.card_mul_pow_le_1 α
        have h2 := ST.weighted_degree_le α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.exponents α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h_le_6995)) h2
        have h4 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * (ST.exponents α : ℝ) :=
          mul_le_mul_of_nonneg_left h3 h_le_4907.le
        have h5 : ST.sc'.τ * (ST.exponents α : ℝ) ≤ (ST.exponents α : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.exponents α)]
        exact ⟨h1.trans h4, by simp only [quadratic_form_eq_neg_trace, Sum.elim_inl]; linarith⟩
      | inr α =>
        have h1 := ST.card_mul_pow_le_1 α
        have h5 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.D α * ST.h ^ 2)]
        exact ⟨h1, by simp only [quadratic_form_eq_neg_trace, Sum.elim_inr]; linarith⟩
    have hm : ∀ k, (P' : ℕ) ^ ST.sc'.n ≤ quadratic_form_eq_neg_trace k := fun k => by
      have := h_loc_22842.trans (h_loc_15676 k).2
      exact_mod_cast this
    haveI : NeZero ((P' : ℕ) ^ ST.sc'.n) := ⟨pow_ne_zero _ P'.2.ne_zero⟩
    obtain ⟨E, hE, hlo_101⟩ := uniform_coordinates_at_good_prime hX hm
    refine ⟨E, hE, fun k => ?_⟩
    have tan_101 : (0 : ℝ) < (quadratic_form_eq_neg_trace k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (h_ne_zero_1187 k).out
    have hb : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) / (quadratic_form_eq_neg_trace k : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ tan_101]
      linarith [(h_loc_15676 k).1]
    refine le_trans (le_of_eq ?_) ((hlo_101 k).trans hb)
    rw [hV]
    cases k <;> rfl
  have key := hc w ST.sc' g h_loc_2028 P h_loc_4302 σ h_loc_16641 S hi h_arg_7052 hf' s hs' ST.exponents (fun α => ST.D α * ST.h ^ 2)
    ST.scale_product_le_degree_mul_sq ST.weighted_degree_le ST.scaled_degree_le_tau_mul ST.weighted_log_sum U upper_half_plane_quadruple hU V
    (fun A α => by
      rw [hV, hme_110]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) h_loc_11213 x trace_bound_of_entry_bounds
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (root_span_mod A) ⊞₂ w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple := by
    intro A
    have hI := joint_observable_of_independent_sum (Z := root_span_mod A) (Z' := upper_half_plane_quadruple) (joint_iff_marginals_and_independence.1 (h_loc_8230 A)).2 fun α => (h_loc_7251 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixParameterBounds α).Y (root_span_mod A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.local_section_transform α).Y (upper_half_plane_quadruple α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_loc_7251 A α).1
        refine ⟨mem_polar_cone_of_action_eq_zero ?_, (box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) (root_span_mod A α)).1.smul _ _ ((ST.MatrixParameterBounds α).fix _ hu)⟩
        simp only [Sum.elim_inl]
        rw [Mri_100.residue_weight_eq_succ, (ST.MatrixParameterBounds α).mean _ hu, mul_zero]
      | inr α =>
        have hu := (h_loc_7251 A α).2.1
        refine ⟨mem_polar_cone_of_action_eq_zero ?_, (box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) (upper_half_plane_quadruple α)).1.smul _ _ ((ST.local_section_transform α).fix _ hu)⟩
        simp only [Sum.elim_inr]
        rw [Mri_100.residue_weight_eq_succ, (ST.local_section_transform α).mean _ hu, mul_zero]
    have h_loc_16179 : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_ne_zero_861.le, mul_div_cancel₀ _ h_ne_zero_861.ne']
    rw [hx]
    simp only []
    rw [sum_character_split hK hmem, smul_metric_cone_box, smul_finset_sum_character, smul_finset_sum_character]
    simp only [FlatUltrafilterModel.weighted_approximation_family, Sum.elim_inl, Sum.elim_inr, smul_smul, h_loc_16179]
  have e0 : root_span_mod ∅ = U := by
    funext α
    simp [hme_110]
  have e1 : root_span_mod Finset.univ = fun α ω => U α ω - ((P * (upper_half_plane_quadruple α ω).val : ℕ) : ZMod (ST.exponents α)) := by
    funext α
    simp [hme_110]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end com_125
