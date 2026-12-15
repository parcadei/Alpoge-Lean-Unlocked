module
public import P.AdjointInvariantProjector_M93831
import P.ExistsAuxiliaryMaskedCoefficientThresh_M76596
import P.LeSumLogPrimes_M52725
import P.FinitePolynomialSystemEstimate_M26091
import P.PrimePowerLiftConditionReindex_M74183
import P.BoundedParameterSetOfLoc_M68071
import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace PrimeAverages_2

theorem le_sum_log_primes_interval {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ ∑ P ∈ primes_in_interval x (4 * x), Real.log P := by
  classical
  have hmem : ∀ P : Nat.Primes, P ∈ primes_in_interval x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primes_in_range (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primes_in_range (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : ∑ P ∈ primes_in_interval x (4 * x), Real.log P =
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  rw [heq]
  exact com_125.ChebyshevIntervals.le_sum_log_primes hx

theorem mul_vec_coordinate_norm_le {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (hP : P ∈ primes_in_interval x y) : (P : ℝ) ≤ y := by
  have h1 : P ∈ primes_in_range y := (Finset.mem_filter.mp hP).1
  have h2 : (P : ℕ) < ⌊y⌋₊ + 1 :=
    Finset.mem_range.mp ((Finset.mem_subtype (p := Nat.Prime) (a := P)).mp h1)
  have h3 : (P : ℕ) ≤ ⌊y⌋₊ := by omega
  have h4 : ((P : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h3
  exact h4.trans (Nat.floor_le hy)

theorem exists_prime_ge_weighted_average {Ps : Finset Nat.Primes} (f : Nat.Primes → ℝ) (X Y : ℝ)
    (hL : 0 < ∑ P ∈ Ps, Real.log P)
    (h : -X - (∑ P ∈ Ps, Real.log P) * Y ≤ ∑ P ∈ Ps, Real.log P * f P) :
    ∃ P ∈ Ps, -X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y ≤ f P := by
  by_contra eva_108
  push_neg at eva_108
  have hne' : Ps.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
    · rw [h0, Finset.sum_empty] at hL
      exact absurd hL (lt_irrefl 0)
    · exact h0
  have hlt : ∑ P ∈ Ps, Real.log P * f P <
      ∑ P ∈ Ps, Real.log P * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) :=
    Finset.sum_lt_sum_of_nonempty hne' fun P hP =>
      mul_lt_mul_of_pos_left (eva_108 P hP) (Real.log_pos (by exact_mod_cast P.2.one_lt))
  rw [← Finset.sum_mul] at hlt
  have hinv := mul_inv_cancel₀ hL.ne'
  have e : (∑ P ∈ Ps, Real.log P) * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) =
      -X - (∑ P ∈ Ps, Real.log P) * Y := by
    linear_combination (-X) * hinv
  linarith

theorem prime_subset_coefficient_estimate (w : FlatUltrafilterModel) {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (N : ℕ) (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1))
    (hX : siegel_uniformization_1 fun ω k => X k ω) (g : residue_coordinate_space) :
    w.prime_pairing P (w.invariant_pair_value N J fun k => prime_power_lift_condition_reindex g (X k)) (w.line_estimate_of_local_max N t Ω P A fun k => prime_power_lift_condition_reindex g (X k)) =
      w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N t Ω P A X) := by
  have hU : ∀ k, siegel_uniformization_1 (X k) := ((joint_iff_marginals_and_independence (E := X)).mp hX).1
  have h_loc_9239 : w.invariant_pair_value N J (fun k => prime_power_lift_condition_reindex g (X k)) = g • w.invariant_pair_value N J X := by
    unfold FlatUltrafilterModel.invariant_pair_value FlatUltrafilterModel.invariant_approximation_element
    rw [smul_finset_sum_character_1]
    refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun k => ?_)
    exact ((J k.1).eqv g (X k) (hU k)).symm
  have h_loc_3318 : w.line_estimate_of_local_max N t Ω P A (fun k => prime_power_lift_condition_reindex g (X k)) = g • w.line_estimate_of_local_max N t Ω P A X := by
    unfold FlatUltrafilterModel.line_estimate_of_local_max
    rw [smul_finset_sum_character_1]
    refine congrArg (prime_power_fiber_scaling_finset_sum _) (funext fun k => ?_)
    have hl : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) :=
      Loc.comp (hU k).1 (fun v : ZMod (q k.1) => ((v.val : ZMod (P : ℕ)), v.val / Ω k.1))
    rw [smul_comm g t.toNNReal, smul_local_observable g hl]
    rfl
  have e1 := w.A.action_equivariant_and_weight_invariant P g (w.line_estimate_of_local_max N t Ω P A X) (w.invariant_pair_value N J X) ((w.A.pl P).exists_fixed_tripotent_of_idempotent (w.line_estimate_of_local_max N t Ω P A X))
  unfold FlatUltrafilterModel.prime_pairing
  rw [h_loc_9239, h_loc_3318, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, e1.1, e1.2]

end PrimeAverages_2

theorem sum_log_primes_sdiff_lower_bound {T : ℝ} (hT : 4 * 10 ^ 6 ≤ T) (E : Finset Nat.Primes)
    (hE : (E.card : ℝ) * Real.log T ≤ T / 8) :
    T / 8 ≤ ∑ P ∈ primes_in_interval (T / 4) T \ E, Real.log P := by
  classical
  have hx : (10 : ℝ) ^ 6 ≤ T / 4 := by linarith
  have h_loc_18941 := PrimeAverages_2.le_sum_log_primes_interval hx
  rw [show 4 * (T / 4) = T by ring] at h_loc_18941
  have adj_101 : 0 ≤ T := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (primes_in_interval (T / 4) T) (fun P => P ∈ E)
    fun P : Nat.Primes => Real.log P
  have combine_arithmetic_bounds : ∑ P ∈ (primes_in_interval (T / 4) T).filter (fun P => P ∈ E), Real.log P ≤ (E.card : ℝ) * Real.log T := by
    calc ∑ P ∈ (primes_in_interval (T / 4) T).filter (fun P => P ∈ E), Real.log P
        ≤ ∑ P ∈ (primes_in_interval (T / 4) T).filter (fun P => P ∈ E), Real.log T :=
          Finset.sum_le_sum fun P hP => Real.log_le_log (by exact_mod_cast P.2.pos)
            (PrimeAverages_2.mul_vec_coordinate_norm_le adj_101 (Finset.mem_filter.mp hP).1)
      _ = (((primes_in_interval (T / 4) T).filter (fun P => P ∈ E)).card : ℝ) * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          exact_mod_cast Finset.card_le_card fun P hP => (Finset.mem_filter.mp hP).2
  rw [Finset.sdiff_eq_filter]
  linarith

theorem exists_masked_coefficient_threshold (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      Ps ⊆ primes_in_interval (sc.T / 4) sc.T → sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P →
    ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
      N * ∑ α ∈ A, family_mass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
        w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) := by
  obtain ⟨c₂, c₀, h_loc_9611⟩ := exists_auxiliary_masked_coefficient_threshold hH
  refine ⟨max c₀ (c₂ + 3), ?_⟩
  intro c' hc' w hI sc g S z hM σ hσ h_loc_6959 N a q Ω hq hF J A Ps hPs h_loc_18941
  have hc0 : c₀ ≤ c' := le_trans (le_max_left _ _) hc'
  have nor_101 : c₂ + 3 ≤ c' := le_trans (le_max_right _ _) hc'
  have hz : (100 : ℝ) ≤ z := hM.one_le_z
  have hS : (100 : ℝ) ≤ S := hz.trans hM.valuation_bound_of_transcendental_ratio
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hβ : 0 < g.β := g.beta_condition
  have h_le_1443 : S ^ c₂ * S ^ 3 ≤ sc.T := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hS1 nor_101).trans hM.pow_le_scale_1
  have matrix_submodule_eq : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h3 : S ^ 3 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    have h_loc_18083 : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS 3
    have e : (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
    linarith [hM.pow_le_scale_1]
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_lt_325 : 0 < ∑ P ∈ Ps, Real.log P := by linarith
  by_cases hex : ∃ X₀ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 fun ω k => X₀ k ω
  swap
  · push_neg at hex
    obtain ⟨P, hP⟩ : Ps.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
      · rw [h0, Finset.sum_empty] at h_lt_325
        exact absurd h_lt_325 (lt_irrefl 0)
      · exact h0
    exact ⟨P, hP, fun X hX => absurd hX (hex X)⟩
  obtain ⟨X₀, h_le_5730⟩ := hex
  have hrange : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T := by
    intro P hP
    have hmem := hPs hP
    have h1 : sc.T / 4 ≤ (P : ℝ) := (Finset.mem_filter.mp hmem).2
    have h2 := PrimeAverages_2.mul_vec_coordinate_norm_le h_loc_18580.le hmem
    have h3 := hM.exp_le_pow_mul_exp
    constructor <;> linarith
  have hl := h_loc_9611 c' hc0 w hI sc g S z hM σ N a q Ω hF J A Ps hrange X₀ h_le_5730
  obtain ⟨analytic_polynomial_indices, hMr⟩ : ∃ analytic_polynomial_indices : ℝ, analytic_polynomial_indices = ((Fintype.card σ * N : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMr] at hl ⊢
  obtain ⟨P, hP, h_loc_542⟩ := PrimeAverages_2.exists_prime_ge_weighted_average (Ps := Ps)
    (fun P => w.prime_pairing P (w.invariant_pair_value N J X₀) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X₀) -
      N * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2))
    (2 * analytic_polynomial_indices * g.β * S ^ c₂) (analytic_polynomial_indices * g.β / S ^ 3) h_lt_325 (by refine le_trans (le_of_eq ?_) hl; ring)
  refine ⟨P, hP, fun X hX => ?_⟩
  obtain ⟨gg, hgg⟩ := siegel_uniformization_1.conj h_le_5730 hX
  have h_loc_13280 : X = fun k => prime_power_lift_condition_reindex gg (X₀ k) := by
    funext k ω
    exact (congrFun (congrFun hgg ω) k).symm
  subst h_loc_13280
  rw [PrimeAverages_2.prime_subset_coefficient_estimate w N J (ultrascale_ball_weight sc g) Ω P A X₀ h_le_5730 gg]
  have hu : 0 ≤ analytic_polynomial_indices * g.β := mul_nonneg (by rw [hMr]; positivity) hβ.le
  have hA : S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ ≤ 8 / S ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_lt_325 (by positivity)]
    linarith
  have h_loc_7572 : 17 / S ^ 3 ≤ 1 / z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h_mem_158 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hM.valuation_bound_of_transcendental_ratio 2
    have hS2 : 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
    have e : S * S ^ 2 = S ^ 3 := by ring
    nlinarith [sq_nonneg z]
  have e1 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
  have e2 := mul_le_mul_of_nonneg_left h_loc_7572 hu
  have hneg : 2 * analytic_polynomial_indices * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ + analytic_polynomial_indices * g.β / S ^ 3 ≤ analytic_polynomial_indices * g.β / z ^ 2 := by
    have r1 : 2 * analytic_polynomial_indices * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ =
        2 * (analytic_polynomial_indices * g.β) * (S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹) := by ring
    have r2 : 2 * (analytic_polynomial_indices * g.β) * (8 / S ^ 3) + analytic_polynomial_indices * g.β / S ^ 3 = analytic_polynomial_indices * g.β * (17 / S ^ 3) := by ring
    have add_le_mul_add_div : analytic_polynomial_indices * g.β / z ^ 2 = analytic_polynomial_indices * g.β * (1 / z ^ 2) := by ring
    rw [r1, add_le_mul_add_div]
    linarith
  have hsum : (N : ℝ) * ∑ α ∈ A, (family_mass sc.n (a α) - g.β / z ^ 2) =
      N * ∑ α ∈ A, family_mass sc.n (a α) - N * ((A.card : ℝ) * (g.β / z ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ analytic_polynomial_indices * g.β / z ^ 2 := by
    have hc : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    have hqz : 0 ≤ g.β / z ^ 2 := div_nonneg hβ.le (sq_nonneg z)
    calc (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ N * ((Fintype.card σ : ℝ) * (g.β / z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hqz) (Nat.cast_nonneg N)
      _ = analytic_polynomial_indices * g.β / z ^ 2 := by
          rw [hMr]
          push_cast
          ring
  have spe_100 : 2 * analytic_polynomial_indices * g.β / z ^ 2 = 2 * (analytic_polynomial_indices * g.β / z ^ 2) := by ring
  rw [spe_100]
  linarith

end ExtendedRiemannHypothesis_1
