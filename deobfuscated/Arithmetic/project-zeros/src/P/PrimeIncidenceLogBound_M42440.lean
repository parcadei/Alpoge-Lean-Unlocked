module
public import P.OppositeUnipotentFactorization_M25431
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.PrimeSubsetBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

theorem prime_incidence_log_bound {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) (ch : Finset σ) (q bounded_range_condition : σ → ℕ)
    [∀ α, NeZero (q α)] [∀ α, NeZero (bounded_range_condition α)] {z : ℝ} (hz : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (h_le_7275 : ∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α)
    (hL : ∑ j, Real.log (Q j) ≤ 2 * z) (C : characteristic_locus → OppositeUnipotentFactorization N ch q bounded_range_condition) (hC : siegel_uniformization_1 C) :
    Ari_102.PrimeLocalAnalysis.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
  have h_loc_5629 : ∀ k : {k : σ × Fin N // k.1 ∈ ch},
      Real.log (((q k.1.1 : ℕ) : ℝ) * ((bounded_range_condition k.1.1 : ℕ) : ℝ)) ≤ 3 * z := by
    intro k
    have tan_101 : ((q k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    have lie_103 : ((bounded_range_condition k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    rw [Real.log_mul tan_101 lie_103]
    have h_le_5243 : Real.log ((bounded_range_condition k.1.1 : ℕ) : ℝ) ≤ 2 * z := by
      rw [h_le_7275 _ k.2, prime_incidence_weight, Nat.cast_prod, Real.log_prod]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hL
        intro j _ _
        exact Real.log_nonneg (by exact_mod_cast (Q j).2.one_lt.le)
      · intro j _
        exact_mod_cast (Q j).2.ne_zero
    linarith [hq k.1.1]
  rw [Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.H hC, Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_prod (fun k _ => mul_ne_zero (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _))]
  have hcard : (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) ≤ (Fintype.card σ : ℝ) * N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  calc ∑ k : {k : σ × Fin N // k.1 ∈ ch}, Real.log (((q k.1.1 : ℕ) : ℝ) * ((bounded_range_condition k.1.1 : ℕ) : ℝ))
        ≤ ∑ _k : {k : σ × Fin N // k.1 ∈ ch}, 3 * z := Finset.sum_le_sum fun k _ => h_loc_5629 k
    _ = (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) * (3 * z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ : ℝ) * N * (3 * z) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 3 * z * ((Fintype.card σ : ℝ) * N) := by ring

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.PrimeSubsetBounds
