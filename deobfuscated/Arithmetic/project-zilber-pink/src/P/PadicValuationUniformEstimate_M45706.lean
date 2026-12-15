module

public import P.PeriodUniformization_M53389
public import P.IntervalIndexUnique_M72478
public import P.SevenLeScale_M02033
public import P.BallCoefficientFormula_M77977
public import P.TendstoOfFlatValuationTransfer_M08107

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem filtered_lift_scale_estimate (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : ValuativeRankOneBounds g) (hi : ℝ) (hS : S.rooted_direction_relation hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((rank_one_scale_bound g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rank_one_scale_bound g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((rank_one_scale_bound g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rank_one_scale_bound g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((rank_one_scale_bound g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rank_one_scale_bound g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_measurable_7 : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := by
    rcases hs with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have key : ∀ m μ, ((rank_one_scale_bound g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
      rank_one_scale_bound g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
      max g.β (3 * hi / (P : ℕ)) < μ ∧ μ ≤ min hi (g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((rank_one_scale_bound g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rank_one_scale_bound g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((rank_one_scale_bound g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          rank_one_scale_bound g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, h_loc_21171, h_loc_12518⟩ := hμ
      rw [GaloisReduction.ball_coefficient_formula g S hi s P _ 0 h_loc_21171 h_loc_12518, GaloisReduction.ball_coefficient_formula g S hi s P _ 1 h_loc_21171 h_loc_12518]
        at hd ⊢
      unfold ball_scale_weight at hd ⊢
      by_cases hc : S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / ((P : ℕ) : ℝ) ≤ g.β * Real.exp (i * g.η)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hd ⊢
        set st := min (g.β * Real.exp (i * g.η)) (s / S.f i) with hst
        have he : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le))
        have h_loc_1410 : 0 ≤ st := le_min (by positivity) (div_nonneg hs0 (Nat.cast_nonneg _))
        have hmf : m < S.f i := by
          by_contra hm
          have h0 : S.f i - (m + 0) = 0 := by omega
          have h1 : S.f i - (m + 1) = 0 := by omega
          rw [h0, h1] at hd
          simp at hd
        have hcast : ((S.f i - (m + 0) : ℕ) : ℝ) = ((S.f i - (m + 1) : ℕ) : ℝ) + 1 := by
          have : S.f i - (m + 0) = S.f i - (m + 1) + 1 := by omega
          rw [this]; push_cast; ring
        have hd' : g.β * sc.T * (((((S.f i - (m + 0) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ) -
            ((((S.f i - (m + 1) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ)) = st := by
          rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hcast]
          field_simp
          ring
        rw [hd']
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_loc_12518.1
        have h_le_8774 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_loc_12518.2
        have h_ne_zero_171 : st ≠ 0 := by
          intro h0
          apply hd
          rcases mul_eq_zero.1 (hd'.trans h0) with h3 | h3
          · exact absurd h3 h_measurable_7.ne'
          · exact h3
        have height_linear_forms_le : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T := by
          have e1 := GaloisReduction.scale_endpoint_mono g (show i + 1 ≤ g.K by omega)
          rw [Nat.cast_succ] at e1
          have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
          linarith
        refine ⟨max_lt (by linarith) (by linarith [hc.2.2]), le_min (h_le_8774.trans (hS i h_loc_21171 hc.1 hc.2.1))
          (h_le_8774.trans height_linear_forms_le), ?_, (min_le_left _ _).trans hμ1.le⟩
        rcases hs with h | h
        · exfalso
          apply h_ne_zero_171
          rw [hst, h, zero_div]
          exact min_eq_right (by positivity)
        · have hf1 : (1 : ℝ) ≤ S.f i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.2.1
          have h_loc_21738 : (S.f i : ℝ) ≤ sc.T := (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n).trans hn
          refine le_min ?_ ?_
          · calc g.β / sc.T ^ 2 ≤ g.β := div_le_self hβ.le (by nlinarith)
              _ ≤ _ := he
          · calc g.β / sc.T ^ 2 = g.β / sc.T / sc.T := by ring
              _ ≤ s / sc.T := div_le_div_of_nonneg_right h.1 adj_101.le
              _ ≤ s / S.f i := div_le_div_of_nonneg_left hs0 (by linarith) h_loc_21738
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hd
        simp at hd
    · push Not at hμ
      simp [GaloisReduction.rank_one_scale_off_cell g S hi s P _ _ hμ] at hd
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  · refine ⟨max g.β (3 * hi / (P : ℕ)), min hi (g.β * sc.T), le_max_left _ _, hc, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
    · have hhi : 0 < hi := by
        have := (le_max_left g.β (3 * hi / (P : ℕ))).trans (hc.trans (min_le_left _ _))
        linarith
      have h3 : 0 < 3 * hi / ((P : ℕ) : ℝ) := by positivity
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      calc min hi (g.β * sc.T) / max g.β (3 * hi / (P : ℕ)) ≤ hi / (3 * hi / (P : ℕ)) :=
            div_le_div₀ hhi.le (min_le_left _ _) h3 (le_max_right _ _)
        _ = ((P : ℕ) : ℝ) / 3 := by field_simp
        _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, h3, h4⟩ := key m μ hd
      exact ⟨⟨h1.le, h2⟩, h3, h4⟩
  · refine ⟨g.β, g.β, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right hβ.le (by nlinarith)
    · rw [div_self hβ.ne']
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, -, -⟩ := key m μ hd
      exact absurd (h1.le.trans h2) hc

section

attribute [-instance] Ari_102.number_field_zeta_condition.instNeZeroNatHPowValPrime_p

theorem padic_valuation_uniform_estimate (hS : galois_field_bound) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (2 * Fintype.card σ + 1 : ℝ) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g) (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (exponents specialize_first_variable : σ → ℕ) [∀ α, NeZero (exponents α)] [∀ α, NeZero (specialize_first_variable α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ specialize_first_variable α) → (∀ α, (specialize_first_variable α : ℝ) * sc.T ^ c ≤ exponents α) →
      (∀ α, 4 * (P : ℝ) * specialize_first_variable α ≤ sc.τ * exponents α) → ∑ α, (Real.log (exponents α) + Real.log (specialize_first_variable α)) ≤ sc.T →
    ∀ (U : ∀ α, characteristic_locus → ZMod (exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → ZMod (specialize_first_variable α)), siegel_uniformization_1 (fun ω α => (U α ω, upper_half_plane_quadruple α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → characteristic_locus → ℤ),
      (∀ A α, V A (.inl α) = if α ∈ A then exists_uniform_adjoint_residual_bound (fun ω => U α ω - ((P * (upper_half_plane_quadruple α ω).val : ℕ) : ZMod (exponents α)))
        else exists_uniform_adjoint_residual_bound (U α)) → (∀ A α, V A (.inr α) = exists_uniform_adjoint_residual_bound (upper_half_plane_quadruple α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : σ ⊕ σ → characteristic_locus → ZMod ((P' : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω k => E k ω) ∧
        ∀ k, thi_100 (fun ω => E k ω ≠ derivation_residue_set _ (V A k) ω) ≤ sc.τ / 4) →
    ∀ x : Finset σ → w.A.M.F,
      (∀ A, w.galois_approximation_condition sc (fun k : σ ⊕ σ => k.elim
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x ∅))
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR P hP σ _ _ hσ S hi h_le_6888 hf s hs exponents specialize_first_variable _ _ h_le_6392 h_mem_2319 h_loc_14150 exh_100 U upper_half_plane_quadruple hUY V hVl hVr hE x hx
  have hβ := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_1167 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.scale_index_le
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_le_3198 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  have hb : ∀ k : σ ⊕ σ, nonnegative_function_family_bound sc.n ((fun k : σ ⊕ σ => k.elim
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      g.is_ball_bound ((fun k : σ ⊕ σ => k.elim
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      ∀ m μ, (fun k : σ ⊕ σ => k.elim
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k m μ ≤ 1 := by
    rintro (β | β)
    · exact exists_compatible_ball_bound sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_le_3198 β) 0
    · exact exists_compatible_ball_bound sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_le_3198 β) 1
  have one_sub_commutes_ad : ∀ k : σ ⊕ σ, NeZero (GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k) := by
    rintro (β | β) <;> simp only [GaloisReduction.sum_index_degree_1, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h_loc_12726 : ∀ k : σ ⊕ σ, Real.log (GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k) ≤ sc.T := by
    have hnn : ∀ β, 0 ≤ Real.log (exponents β) + Real.log (specialize_first_variable β) := fun β =>
      add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rintro (β | β)
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [GaloisReduction.sum_index_degree_1, Sum.elim_inl]
      linarith [Real.log_natCast_nonneg (specialize_first_variable β)]
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [GaloisReduction.sum_index_degree_1, Sum.elim_inr]
      linarith [Real.log_natCast_nonneg (exponents β)]
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k : ℝ) ∧
      (GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k : ℝ) ≤ Real.exp sc.T := by
    intro k
    have hpos : (0 : ℝ) < GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k := by
      have := (one_sub_commutes_ad k).out
      exact_mod_cast Nat.pos_of_ne_zero this
    refine ⟨?_, ?_⟩
    · rcases k with β | β
      · have h1 := h_le_6392 β
        have h2 := h_mem_2319 β
        have h3 : (specialize_first_variable β : ℝ) ≤ specialize_first_variable β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)
        simp only [GaloisReduction.sum_index_degree_1, Sum.elim_inl]
        linarith
      · simpa only [GaloisReduction.sum_index_degree_1, Sum.elim_inr] using h_le_6392 β
    · calc (GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k : ℝ) = Real.exp (Real.log (GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (h_loc_12726 k)
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ), V A k = exists_uniform_adjoint_residual_bound (GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases h_le_3501 : β ∈ A
      · simp only [GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]; rfl
      · simp only [GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]; rfl
    · rw [hVr]; rfl
  have h_loc_3642 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have eva_108 : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, eva_108]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x A))
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α h_le_835
    have h_loc_5002 : siegel_uniformization_1 (exi_114 (U α) (upper_half_plane_quadruple α)) := (joint_iff_marginals_and_independence.1 hUY).1 α
    have h_loc_1831 : siegel_uniformization_1 (U α) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_5002
    obtain ⟨lo, hi', hlo, h_loc_12016, hhi, h_loc_12721, hdiff⟩ :=
      filtered_lift_scale_estimate sc g hK hn P (S α) (hi α) (h_le_6888 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) : ℝ) ≤ sc.T := by
      rw [Fintype.card_congr (GaloisReduction.split_distinguished_pair α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      linarith
    have h_mem_588 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, upper_half_plane_quadruple j ω)) = (fun j : {β // β ≠ α} => (U j ω', upper_half_plane_quadruple j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ upper_half_plane_quadruple j ω = upper_half_plane_quadruple j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_loc_22292 : (Fintype.card (ZMod (specialize_first_variable α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact (hQb (.inr α)).2
    have h_mem_2028 : (Fintype.card (∀ j : {β // β ≠ α}, ZMod (exponents j) × ZMod (specialize_first_variable j)) : ℝ) ≤ Real.exp sc.T := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card]
      push_cast
      have hpos : ∀ j : {β // β ≠ α}, (0 : ℝ) < (exponents j : ℝ) * specialize_first_variable j := fun j => by
        have h1 : (0 : ℝ) < exponents j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h2 : (0 : ℝ) < specialize_first_variable j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        positivity
      have heq : ∏ j : {β // β ≠ α}, ((exponents j : ℝ) * specialize_first_variable j) =
          Real.exp (∑ j : {β // β ≠ α}, (Real.log (exponents j) + Real.log (specialize_first_variable j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (exponents j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        have h2 : (specialize_first_variable j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        rw [← Real.log_mul h1 h2, Real.exp_log (hpos j)]
      rw [heq]
      refine Real.exp_le_exp.2 (le_trans ?_ exh_100)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => Real.log (exponents β) + Real.log (specialize_first_variable β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have h_loc_369 : siegel_uniformization_1 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, upper_half_plane_quadruple j ω)), upper_half_plane_quadruple α ω)) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv hUY ((Equiv.piSplitAt α fun β => ZMod (exponents β) × ZMod (specialize_first_variable β)).trans
        { toFun := fun p => (p.1.1, p.2, p.1.2), invFun := fun q => ((q.1, q.2.2), q.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, siegel_uniformization_1 (GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple k) := by
      rintro (β | β)
      · have hp : siegel_uniformization_1 (exi_114 (U β) (upper_half_plane_quadruple β)) := (joint_iff_marginals_and_independence.1 hUY).1 β
        by_cases h_le_3501 : β ∈ A
        · simp only [GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.1 hp
          exact (Indep.finite_polynomial_system_estimate hX hXY fun y => Equiv.subRight ((P * y.val : ℕ) : ZMod (exponents β))).1
        · simp only [GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]
          exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hp
      · exact FiniteMeasureModels.uniformization_right ((joint_iff_marginals_and_independence.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        observable_relation (GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple (GaloisReduction.split_distinguished_pair α (some (.inl b)))) (fun ω j => (U j ω, upper_half_plane_quadruple j ω) : characteristic_locus → ∀ j : {β // β ≠ α}, _) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have eva_108 : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_mem_588 ω ω' h ⟨β, eva_108⟩
        show GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple (.inl β) ω = GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple (.inl β) ω'
        by_cases h_le_3501 : β ∈ A
        · simp only [GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]; rw [e1, e2]
        · simp only [GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]; exact e1
      · have eva_108 : β ≠ α := fun e => h2 (by rw [e])
        exact (h_mem_588 ω ω' h ⟨β, eva_108⟩).2
    have h_loc_3752 : ∀ P' ∈ sc.ω.S, ∃ E : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit → characteristic_locus → ZMod ((P' : ℕ) ^ sc.n),
        siegel_uniformization_1 (fun ω β => E β ω) ∧
        ∀ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple (GaloisReduction.split_distinguished_pair α (some β)))) ω) ≤ sc.τ / 4 := by
      intro P' hP'
      obtain ⟨E, h_loc_22855, h_loc_16582⟩ := hE A P' hP'
      refine ⟨fun β => E (GaloisReduction.split_distinguished_pair α (some β)), siegel_uniformization_1.exists_integral_reindexing h_loc_22855 ?_, fun β => ?_⟩
      · intro β β' h
        exact Option.some_injective _ ((GaloisReduction.split_distinguished_pair α).injective h)
      · rw [← hVc]; exact h_loc_16582 _
    have hx0 := GaloisReduction.galois_approximation_reindex w sc (GaloisReduction.split_distinguished_pair α) (fun k => (hb k).1) (hx A)
    have hx1 := GaloisReduction.galois_approximation_reindex w sc (GaloisReduction.split_distinguished_pair α) (fun k => (hb k).1) (hx (insert α A))
    have hV0 : V A (.inl α) = exists_uniform_adjoint_residual_bound (U α) := by rw [hVl]; simp only [h_le_835, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) =
        exists_uniform_adjoint_residual_bound (fun ω => U α ω - ((P * (upper_half_plane_quadruple α ω).val : ℕ) : ZMod (exponents α))) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_loc_2827 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp h_loc_1831.1 (fun z : ZMod (exponents α) => ((z.val : ℕ) : ℤ))
    have h_loc_6666 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp h_loc_5002.1
        (fun z : ZMod (exponents α) × ZMod (specialize_first_variable α) => (((z.1 - ((P * z.2.val : ℕ) : ZMod (exponents α))).val : ℕ) : ℤ))
    have hp0 : thi_100 (fun ω => V A (.inl α) ω ≠ exists_uniform_adjoint_residual_bound (U α) ω + (0 : ℤ) * exists_uniform_adjoint_residual_bound (upper_half_plane_quadruple α) ω) ≤ sc.τ / 4 := by
      have : thi_100 (fun ω => V A (.inl α) ω ≠ exists_uniform_adjoint_residual_bound (U α) ω + (0 : ℤ) * exists_uniform_adjoint_residual_bound (upper_half_plane_quadruple α) ω) = 0 := by
        simp [hV0, thi_100]
      rw [this]; linarith [sc.tau_pos]
    have hp1 : thi_100 (fun ω => V (insert α A) (.inl α) ω ≠ exists_uniform_adjoint_residual_bound (U α) ω + (-((P : ℕ) : ℤ)) * exists_uniform_adjoint_residual_bound (upper_half_plane_quadruple α) ω) ≤
        sc.τ / 4 := by
      rw [hV1]; exact GaloisReduction.galois_uniform_pair_bound h_loc_5002 P (h_loc_14150 α)
    have orbit_height : (0 : ℤ) ≡ -((P : ℕ) : ℤ) [ZMOD ((P : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.2 (by simp))
    have hu0 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
    have hu1 : Real.log (1 + ((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) ≤ sc.T := by
      have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) = ((P : ℕ) : ℝ) := by
        rw [abs_neg, Nat.abs_cast]; push_cast; rfl
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((P : ℕ) : ℝ) by linarith)
      linarith
    have h_loc_10142 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V A (GaloisReduction.split_distinguished_pair α o)) =
        fun o => o.elim (V A (.inl α)) fun β => exists_uniform_adjoint_residual_bound (GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple (GaloisReduction.split_distinguished_pair α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_loc_15777 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V (insert α A) (GaloisReduction.split_distinguished_pair α o)) =
        fun o => o.elim (V (insert α A) (.inl α)) fun β => exists_uniform_adjoint_residual_bound (GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple (GaloisReduction.split_distinguished_pair α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, h_loc_3642 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [GaloisReduction.split_distinguished_pair]
    rw [h_loc_10142] at hx0
    rw [h_loc_15777] at hx1
    have : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit, NeZero (GaloisReduction.sum_index_degree_1 exponents specialize_first_variable (GaloisReduction.split_distinguished_pair α (some β))) :=
      fun β => one_sub_commutes_ad _
    exact hc w sc g hR P hP {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit () hcard
      (fun o => (fun k : σ ⊕ σ => k.elim
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (GaloisReduction.split_distinguished_pair α o))
      (fun o => (hb _).1) (fun o => (hb _).2.1) (fun o => (hb _).2.2) (g.β * sc.T) lo hi'
      (le_mul_of_one_le_right hβ.le pol_110) (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) hlo h_loc_12016 hhi h_loc_12721
      (fun m μ => GaloisReduction.rank_one_scale_adjacent_bounds g (S α) (hi α) (s α) P (hs0 α) h_lt_1167 m μ) hdiff
      (exponents α) (∀ j : {β // β ≠ α}, ZMod (exponents j) × ZMod (specialize_first_variable j)) (ZMod (specialize_first_variable α)) (U α)
      (fun ω j => (U j ω, upper_half_plane_quadruple j ω)) (upper_half_plane_quadruple α) h_mem_2028 h_loc_22292 h_loc_369
      (fun β => GaloisReduction.sum_index_degree_1 exponents specialize_first_variable (GaloisReduction.split_distinguished_pair α (some β))) (fun β => GaloisReduction.galois_coordinate_family P A U upper_half_plane_quadruple (GaloisReduction.split_distinguished_pair α (some β)))
      (fun β => hUc _) hF₀ (fun _ => FiniteMeasureModels.random_variable_relation_refl _)
      (fun β => hQb _) h_loc_3752 (h_mem_2319 α) (hQb (.inl α)).2 0 (-((P : ℕ) : ℤ)) orbit_height hu0 hu1
      (V A (.inl α)) (V (insert α A) (.inl α)) h_loc_2827 h_loc_6666 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x ∅))
      ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x ∅)) ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x A))
              ((w.A.pl P).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end

end com_125
