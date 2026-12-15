module
public import P.ConfigurationMapNormalization_M98452
public import P.FinsetSumMemCone_M52545
public import P.UniformizationCoord_M01095
public import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldMeasure_23
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

open Classical in
theorem character_sum_of_uniform_family (P : Nat.Primes) {n : ℕ} {a a' : galois_weight_type L} (ha : ∀ τ, nonnegative_function_family_bound n (a τ))
    (ha' : ∀ τ, nonnegative_function_family_bound n (a' τ)) (E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun o i => E i o) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P n ((a + a') p.2) (E p)) =
      (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P n (a p.2) (E p)) ⊞₂
        (prime_power_fiber_scaling_finset_sum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.exists_derivation_over_algebraic_extension.con_100 P n (a' p.2) (E p)) := by
  have hu : ∀ p, siegel_uniformization_1 (E p) := ((joint_iff_marginals_and_independence (E := E)).1 hE).1
  simp only [Pi.add_apply]
  unfold com_125.FlatUltrafilterModel.con_100
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.exists_derivation_over_algebraic_extension.sys P h7).exists_additive_pairing_cone_2 (n := n) (E := E) hE
    have hx : ∀ p : Unit × (L ≃ₐ[ℚ] L), sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (com_125.Cone.cone_of_nonnegative_family _ (ha p.2))
    have hx' : ∀ p : Unit × (L ≃ₐ[ℚ] L), sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a' p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (com_125.Cone.cone_of_nonnegative_family _ (ha' p.2))
    have log_height_add_le_of_finrank_le : ∀ p : Unit × (L ≃ₐ[ℚ] L), sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a p.2 + a' p.2) (E p) =
        sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a p.2) (E p) ⊞₂ sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a' p.2) (E p) :=
      fun p => com_125.Cone.add_head_shift _ (ha p.2) (ha' p.2) (hu p)
    have e1 := com_125.Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a p.2 + a' p.2) (E p)
    have e2 := com_125.Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a p.2) (E p)
    have spe_100 := com_125.Core.map_finset_sum_2 (w.exists_derivation_over_algebraic_extension.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => sum_filtration_increments (w.exists_derivation_over_algebraic_extension.sys P h7) n (a' p.2) (E p)
    rw [← e1, ← e2, ← spe_100, ← (w.exists_derivation_over_algebraic_extension.core P).map_pair_add, com_125.sum_character_add_reindex hfl _ hx hx']
    simp only [log_height_add_le_of_finrank_le]
  · simp only [dif_neg h7, com_125.finset_sum_character_zero_1, MetricCone.box_zero_eq_top]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.NumberFieldMeasure_23
