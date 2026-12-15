module
public import P.FiniteUnionLeSum_M19182
public import P.InvariantPairApproximation_M30483
public import P.ConcatenateIntervalsBound_M60849
public import P.NonnegativeFamilyBoundZero_M16394
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.NumberFieldMeasure_22
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125 com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem fold_two_supported {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b : ι}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj => hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, hab, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, box_zero_eq_top, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact binary_sum_comm _ _
        · simp only [ha', hab, or_false, if_false]
          exact binary_sum_comm _ _
      · rw [hz i List.mem_cons_self hia hib, zero_box_add_1]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

theorem character_sum_two_supported {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b : ι} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : prime_power_fiber_scaling_finset_sum Finset.univ u = u a ⊞₂ u b := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [fold_two_supported u hab _ (Finset.nodup_toList _) fun i _ => hz i]
  simp [Finset.mem_toList]

theorem vanishing_on_scaled_closure (W : com_125.FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    W.con_100 P n 0 E = 0 := by
  have h0 : (0 : ℕ → ℝ → ℝ≥0) = fun m μ =>
      ∑ i ∈ (∅ : Finset Unit), (fun _ => (1 : ℝ≥0)) i * (fun _ => (0 : ℕ → ℝ → ℝ≥0)) i m μ := by
    funext m μ
    simp
  rw [h0, W.cone_finset_sum P ∅ _ _ (by simp) hE]
  simp [prime_power_fiber_scaling_finset_sum]

theorem conjugate_interval_eq_zero {g : FiniteSetWithZeroAndFinset} (σ : L ≃ₐ[ℚ] L) (A B : ValuativeRankOneBounds g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (conjugate_bound_family σ A B τ).concatenate_intervals = 0 := by
  funext m μ
  simp [ValuativeRankOneBounds.concatenate_intervals, conjugate_bound_family, h1, hσ]

theorem rank_one_interval_bound (g : FiniteSetWithZeroAndFinset) {Lp : ℕ} (exists_common_period_mod_ideal : Tow_100 g Lp) (iA is_term_binary_apply : ℕ) :
    (conjugate_bound_family (1 : L ≃ₐ[ℚ] L) (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) 1).concatenate_intervals =
      (g.rank_one_bounds_of_indices iA is_term_binary_apply).concatenate_intervals + (exists_common_period_mod_ideal.rank_one_bounds_1 iA).concatenate_intervals := by
  funext m μ
  simp only [ValuativeRankOneBounds.concatenate_intervals, conjugate_bound_family, FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, Tow_100.rank_one_bounds_1, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < is_term_binary_apply) := fun h' => absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

theorem period_family_comparison (P : Nat.Primes) (n : ℕ) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (exists_common_period_mod_ideal : Tow_100 g Lp)
    (iA is_term_binary_apply : ℕ) (h_loc_1265 : iA ≤ is_term_binary_apply) (htA : is_term_binary_apply ≤ g.K) (hA : nonnegative_function_family_bound n (g.ball_pair_weight iA is_term_binary_apply))
    (hB : nonnegative_function_family_bound n (exists_common_period_mod_ideal.measure_profile iA)) (E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, siegel_uniformization_1 (E i)) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) =>
        w.exists_derivation_over_algebraic_extension.con_100 P n (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) i.2).concatenate_intervals (E i)) =
      w.exists_derivation_over_algebraic_extension.con_100 P n (g.ball_pair_weight iA is_term_binary_apply) (E ((), 1)) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P n (exists_common_period_mod_ideal.measure_profile iA) (E ((), σ)) := by
  classical
  have h_loc_21171 : iA ≤ g.K := h_loc_1265.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [PrimeIndexedMeasures.sum_character_eq_single (a := ((), 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · show w.exists_derivation_over_algebraic_extension.con_100 P n (conjugate_bound_family 1 (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) 1).concatenate_intervals (E ((), 1)) = _
      rw [rank_one_interval_bound, FiniteSetWithZeroAndFinset.concatenate_eq_ball_pair_weight g htA, Tow_100.concatenate_eq_measure_profile exists_common_period_mod_ideal h_loc_21171]
      have hsum : g.ball_pair_weight iA is_term_binary_apply + exists_common_period_mod_ideal.measure_profile iA = fun m μ =>
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => (1 : ℝ≥0)) i *
            (![g.ball_pair_weight iA is_term_binary_apply, exists_common_period_mod_ideal.measure_profile iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.exists_derivation_over_algebraic_extension.cone_finset_sum P Finset.univ _ _ (fun i _ => by fin_cases i <;> simpa) (hE _),
        PrimeIndexedMeasures.sum_eq_pair_add_sum_erase]
      simp
    · have h1 : i.2 ≠ 1 := fun h => hi (Prod.ext rfl h)
      show w.exists_derivation_over_algebraic_extension.con_100 P n (conjugate_bound_family 1 (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) i.2).concatenate_intervals (E i) = 0
      rw [conjugate_interval_eq_zero _ _ _ h1 h1]
      exact vanishing_on_scaled_closure _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h => hσ (congrArg Prod.snd h).symm
    rw [character_sum_two_supported _ hab fun i h1 h2 => ?_]
    · have e1 : (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) 1).concatenate_intervals = (g.rank_one_bounds_of_indices iA is_term_binary_apply).concatenate_intervals := by
        funext m μ
        simp [ValuativeRankOneBounds.concatenate_intervals, conjugate_bound_family, FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices, Ne.symm hσ]
      have e2 : (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) σ).concatenate_intervals = (exists_common_period_mod_ideal.rank_one_bounds_1 iA).concatenate_intervals := by
        funext m μ
        simp [ValuativeRankOneBounds.concatenate_intervals, conjugate_bound_family, Tow_100.rank_one_bounds_1, hσ]
      show w.exists_derivation_over_algebraic_extension.con_100 P n (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) 1).concatenate_intervals (E ((), 1)) ⊞₂
          w.exists_derivation_over_algebraic_extension.con_100 P n (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) σ).concatenate_intervals (E ((), σ)) = _
      rw [e1, e2, FiniteSetWithZeroAndFinset.concatenate_eq_ball_pair_weight g htA, Tow_100.concatenate_eq_measure_profile exists_common_period_mod_ideal h_loc_21171]
    · have ha : i.2 ≠ 1 := fun h => h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h => h2 (Prod.ext rfl h)
      show w.exists_derivation_over_algebraic_extension.con_100 P n (conjugate_bound_family σ (g.rank_one_bounds_of_indices iA is_term_binary_apply) (exists_common_period_mod_ideal.rank_one_bounds_1 iA) i.2).concatenate_intervals (E i) = 0
      rw [conjugate_interval_eq_zero _ _ _ ha hb]
      exact vanishing_on_scaled_closure _ P n (hE i)

end com_125.Field.Quantitative_1.NumberFieldMeasure_22
