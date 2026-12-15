module
public import P.RelativeDifferentialPointData_M26888
public import P.NumberFieldCoordinateConditions_M21008
public import P.FiniteBallBoundMono_M25350
public import P.ExtendCoordinateFamily_M91243
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsEvalEncoding_M47615

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticDensity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem finite_ball_bound_mono (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (h : i ≤ j) : ball_scale g i ≤ ball_scale g j := by
  unfold ball_scale
  apply mul_le_mul_of_nonneg_left _ g.beta_condition.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.inv_sq_pos.le

theorem ball_scale_add (g : FiniteSetWithZeroAndFinset) (i k : ℕ) : ball_scale g (i + k) = ball_scale g i * Real.exp (k * g.η) := by
  unfold ball_scale
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

def interval_index_map (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem concatenate_rank_one_intervals (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (rank_one_bounds g (interval_index_map i₀ i₁)).concatenate_intervals = g.ball_pair_weight i₀ i₁ := by
  funext m μ
  simp only [ValuativeRankOneBounds.concatenate_intervals, rank_one_bounds, FiniteSetWithZeroAndFinset.ball_pair_weight, one_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    have hsub : Finset.Ico i₀ i₁ ⊆ Finset.range g.K := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [interval_index_map, hi]
    · intro i _ hi
      simp [interval_index_map, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < interval_index_map i₀ i₁ i := by
      unfold interval_index_map
      split_ifs <;> omega
    simp [this]

theorem chain_initial_interval_zero (g : FiniteSetWithZeroAndFinset) : (rank_one_bounds g fun _ => 0).concatenate_intervals = 0 := by
  funext m μ
  simp [ValuativeRankOneBounds.concatenate_intervals, rank_one_bounds]

theorem exists_prime_rich_interval (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      galois_interval_comparison (g := g) (FlatUltrafilterModel.galois_reindex_weights (Sum.inl : κ → κ ⊕ Unit) σ fun α => scaled_ball_weight g (K.iA α) (padic_place_weight p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have h_le_3447 : g.η ≤ 1 := le_trans g.scale_eq_4 (by norm_num)
  have h_loc_13560 := K.hundred_le_parameter
  have hT := sc.hundred_le_thirtieth_power
  have hP2 : (2 : ℝ) ≤ (place_index p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := prime_ideal_residue_card (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (prime_mem_ker p.1.ι)
  have hfd : polynomial_size_2 p ≤ Fintype.card w.D := by
    rw [w.card_eq_finrank_1]
    exact (abs_norm_eq_pow_and_degree_bounds p).2.2
  have hf' : 0 < polynomial_size_2 p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (place_index p : ℝ) * padic_place_weight p := by
    rw [hcard]
    unfold padic_place_weight
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have h_loc_3705 : 1 ≤ padic_place_weight p := one_le_pow₀ (by linarith)
  have h_loc_21966 : padic_place_weight p ≤ measure_eq_2 :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.sum_compl_coordinates_pow_nonneg
  have h_le_6710 : Real.exp (K.iA α₀ * g.η) ≤ measure_eq_2 := by
    have := K.weighted_exp_le α₀
    exact le_of_mul_le_mul_left this hβ
  have h_le_4759 : Real.exp g.η ≤ measure_eq_2 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr h_le_3447
    have h2 := Real.exp_one_lt_d9
    linarith
  have h_loc_15676 : g.β * measure_eq_2 * measure_eq_2 ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := padic_place_weight p with hQ
  set iU := finite_ball_cutoff g a Q with hiU
  have h_le_1224 : iU ≤ g.K := K.log_place_bound α₀
  have h_loc_23876 : ball_scale g (a + 1) = ball_scale g a * Real.exp g.η := by
    rw [ball_scale_add]; simp
  have h_le_3176 : ball_scale g a ≤ ball_scale g (a + 1) := finite_ball_bound_mono g (Nat.le_succ a)
  have h_ne_zero_861 : 0 < ball_scale g a := by unfold ball_scale; positivity
  have hle_130 : 0 < ball_scale g (a + 1) := by unfold ball_scale; positivity
  have htop : ball_scale g iU ≤ ball_scale g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold finite_ball_cutoff; omega
    refine le_trans (finite_ball_bound_mono g h1) ?_
    rw [ball_scale_add]
    apply mul_le_mul_of_nonneg_left _ h_ne_zero_861.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg h_loc_3705) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨ball_scale g (a + 1), max (ball_scale g (a + 1)) (ball_scale g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold ball_scale
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [h_loc_23876]
      calc ball_scale g a * Real.exp g.η ≤ g.β * measure_eq_2 * measure_eq_2 := by
            apply mul_le_mul (K.weighted_exp_le α₀) h_le_4759 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := h_loc_15676
    · calc ball_scale g a * Q ≤ g.β * measure_eq_2 * measure_eq_2 := by
            apply mul_le_mul (K.weighted_exp_le α₀) h_loc_21966 (by linarith) (by positivity)
        _ ≤ _ := h_loc_15676
  · rw [div_le_iff₀ hle_130, hq]
    have pol_110 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (place_index p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (place_index p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc ball_scale g a * Q ≤ ball_scale g (a + 1) * Q := mul_le_mul_of_nonneg_right h_le_3176 (by linarith)
        _ ≤ ball_scale g (a + 1) * ((place_index p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ hle_130.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then rank_one_bounds g (interval_index_map (a + 1) iU) else rank_one_bounds g fun _ => 0,
      fun _ => rank_one_bounds g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [FlatUltrafilterModel.galois_reindex_weights, if_true]
        rw [Sum.inl_injective.extend_apply, concatenate_rank_one_intervals g h_le_1224]
        rfl
      · simp only [FlatUltrafilterModel.galois_reindex_weights, h, if_false, chain_initial_interval_zero]
    · intro τ'
      simp only [FlatUltrafilterModel.galois_reindex_weights, chain_initial_interval_zero]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [rank_one_bounds]
    · intro i
      simp only [if_true, rank_one_bounds]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold interval_index_map; split_ifs <;> omega
      · intro eva_108
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact eva_108 (by simp [interval_index_map, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨finite_ball_bound_mono g hi.1, ?_⟩
        exact le_trans (finite_ball_bound_mono g hi.2) (le_trans htop (le_max_right _ _))

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticDensity
