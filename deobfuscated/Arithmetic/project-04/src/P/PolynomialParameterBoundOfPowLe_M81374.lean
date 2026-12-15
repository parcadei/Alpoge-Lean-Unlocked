module
public import P.FiniteSetLogBound_M32997
public import P.LogProductFormulaFiniteSupport_M49548
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101
open NumberField Module Matrix w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound.Moc_101 w_arith.V.weighted_order_bound.Moc_101.absolute_value_growth_of_local_condition

namespace has_bounded_coefficients

theorem pol_103 {G G' : ℕ → ℕ} (hG : Lift G G') (n N M : ℕ) (hN : 0 < N) :
    Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N ≤ G' (n + N + M) := by
  have h := hG.1
  set b := n + N + M
  have h0 : ∀ x, x ≤ b → x ≤ G^[0] b := fun x hx => by simpa using hx
  have hn := h0 n (by omega)
  have hN' := h0 N (by omega)
  have hM := h0 M (by omega)
  have h1 := h0 1 (by omega)
  have hfac : n.factorial ≤ G^[3] b := h.up (h.factorial_mul_exp_pow_le hn) (by norm_num)
  have hMN : (M + 1) * N ≤ G^[2] b := h.mat_101 (h.lev_100 hM h1) (h.up hN' (by norm_num))
  have h_le_5010 : n * ((M + 1) * N) ≤ G^[3] b := h.mat_101 (h.up hn (by norm_num)) hMN
  have hnN : n * N ≤ G^[3] b := h.up (h.mat_101 hn hN') (by norm_num)
  have h4 : n.factorial + n * ((M + 1) * N) ≤ G^[4] b := h.lev_100 hfac h_le_5010
  have h5 : n.factorial + n * ((M + 1) * N) + n * N ≤ G^[5] b := h.lev_100 h4 (h.up hnN (by norm_num))
  have hsum : n.factorial + n * ((M + 1) * N) + n * N ≤ G' b := hG.le h5 (by norm_num)
  have l1 : Real.log n.factorial ≤ n.factorial := Real.log_le_self (Nat.cast_nonneg _)
  have exists_square_decomposition_of_quartic : Real.log ((M + 1) * N : ℕ) ≤ ((M + 1) * N : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  have exi_119 : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg _)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : (n.factorial : ℝ) + n * (((M + 1) * N : ℕ) : ℝ) + n * N ≤ G' b := by exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic form_nonneg_of_mem, mul_le_mul_of_nonneg_left exi_119 form_nonneg_of_mem]

open absolute_value_growth_of_local_condition Classical in
theorem number_field_family_bound (exists_finsupp_finite_place_exponents : tower_local_absolute_value_condition) (rankOne : det_rank_one_update_bound) (n N : ℕ) {F B Φ : Type} [Field F] [NumberField F]
    [Fintype B] [Fintype Φ] (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ)
    (m : Φ → Fin n → ℚ) (E : Finset Nat.Primes) (Λ : ℝ) (hN : 0 < N) (hc : c ≠ 0)
    (h_arg_2610 : ∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) (hf : ∀ φ, f φ ≠ 0)
    (h_loc_13491 : ∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) (h_loc_23654 : rational_prime_weight_bound E Λ f m)
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ β k, weighted_moment_condition N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F))
    (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    w_arith.V.adelic_height j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ +
      (Real.log n.factorial + n * Real.log ((Fintype.card Φ + 1) * N : ℕ) + n * Real.log N)) := by
  set M := Fintype.card Φ
  have hΦ : Fintype.card Φ ≤ M := le_rfl
  obtain ⟨h_le_4971, weighted_idempotent_presentation, hw, hD⟩ := exists_finsupp_finite_place_exponents F
  obtain ⟨h_mem_286, h_mem_573⟩ := h_loc_23654
  simp only [weighted_moment_condition] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  have dif_105 : ∀ β, (ℓ β).det = c * j β := fun β => ((h_arg_2610 β).2.2).symm
  have h_loc_2247 : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [dif_105]
    exact mul_ne_zero hc (h_arg_2610 β).1
  have lie_103 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport lie_103)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (h_arg_2610 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((h_arg_2610 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold w_arith.V.adelic_height
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra h_loc_23872
    obtain ⟨_, _, hj⟩ := hout w h_loc_23872
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := local_valuation_transfer_estimate n N M hΦ v (ℓ (a v)) m Λ h_mem_286 fun k => (parabolic_lie_automorphism_exp_of_nilpotent_ad (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (h_loc_2247 _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if h_le_4971 w ∉ E then weighted_idempotent_presentation w * Real.log (h_le_4971 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have wed_100 : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [dif_105, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (h_arg_2610 _).1).ne']
      ring
    rw [wed_100]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨h_lt_18, com_102, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, h_loc_12641, hρ, hm⟩ := h_mem_573 (h_le_4971 w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [dif_105, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (h_arg_2610 _).1).ne']
      ring
    have h_le_1960 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu h_loc_22238 h_loc_22238
    · have key := finite_place_norm_comparison rankOne n N hN w (h_le_4971 w) (weighted_idempotent_presentation w) h_lt_18 com_102 hnorm hlt E (h_loc_13491 _) f hf m ρ h_loc_12641 hρ hm
        (ℓ (b w)) (u (b w)) (h_loc_2247 _) (fun k => (parabolic_lie_automorphism_exp_of_nilpotent_ad (b w) k).2 w) _ h_le_1960 fun _ => rfl
      linarith [key.1 h_loc_22238]
    · have key := finite_place_norm_comparison rankOne n N hN w (h_le_4971 w) (weighted_idempotent_presentation w) h_lt_18 com_102 hnorm hlt E (h_loc_13491 _) f hf m ρ h_loc_12641 hρ hm
        (ℓ (b w)) (u (b w)) (h_loc_2247 _) (fun k => (parabolic_lie_automorphism_exp_of_nilpotent_ad (b w) k).2 w) _ h_le_1960 fun _ => rfl
      linarith [key.2 h_loc_22238]
    · have key := finite_place_norm_comparison rankOne n N hN w (h_le_4971 w) (weighted_idempotent_presentation w) h_lt_18 com_102 hnorm hlt E (h_loc_13491 _) f hf m ρ h_loc_12641 hρ hm
        (ℓ (b w)) (u (b w)) (h_loc_2247 _) (fun k => (parabolic_lie_automorphism_exp_of_nilpotent_ad (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 h_loc_22238]
    · have key := finite_place_norm_comparison rankOne n N hN w (h_le_4971 w) (weighted_idempotent_presentation w) h_lt_18 com_102 hnorm hlt E (h_loc_13491 _) f hf m ρ h_loc_12641 hρ hm
        (ℓ (b w)) (u (b w)) (h_loc_2247 _) (fun k => (parabolic_lie_automorphism_exp_of_nilpotent_ad (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 h_loc_22238]
  · set S := hfin.toFinset
    have hpc := log_product_formula_finite_support c hc S fun w hw => (hout w hw).1
    have h_loc_6042 := log_product_formula_finite_support (N : F) lie_103 S fun w hw => (hout w hw).2.1
    have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at h_loc_6042
    rw [← Finset.sum_mul, h_loc_2456] at h_loc_6042
    have hD' := hD (S.filter fun w => h_le_4971 w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if h_le_4971 w ∉ E then weighted_idempotent_presentation w * Real.log (h_le_4971 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if h_le_4971 w ∉ E then weighted_idempotent_presentation w * Real.log (h_le_4971 w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end has_bounded_coefficients

open has_bounded_coefficients in
theorem ideal_polynomial_estimate : arithmetic_degree_condition_4 := by
  intro exists_finsupp_finite_place_exponents rankOne G G' hG n N F B Φ _ _ _ _ j u ℓ c f m E Λ hN hc h_arg_2610 hf h_loc_13491 h_loc_23654 parabolic_lie_automorphism_exp_of_nilpotent_ad a b
  refine (number_field_family_bound exists_finsupp_finite_place_exponents rankOne n N j u ℓ c f m E Λ hN hc h_arg_2610 hf h_loc_13491 h_loc_23654 parabolic_lie_automorphism_exp_of_nilpotent_ad a b).trans ?_
  have hC := pol_103 hG n N (Fintype.card Φ) hN
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  gcongr

end w_arith.V.EffectiveHeightBounds.Moc_101
