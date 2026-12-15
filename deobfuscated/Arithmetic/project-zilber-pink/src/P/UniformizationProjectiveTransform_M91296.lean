module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.BaseChangeCompatibility_M95510
public import P.ReprLiftApply_M58307
public import P.UniformizationProjectiveTransform_M83414

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace PrimeDistribution_10
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem different_bound_eq_prime_power_reduction {w : FlatUltrafilterModel L} {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) (a : 𝓞 L) :
    w.pow_100 P n a = w.prime_power_reduction P hP n a := by
  unfold FlatUltrafilterModel.pow_100
  rw [dif_pos hP]
  rfl

theorem galois_weight_congr {σ : Type} [Fintype σ] [DecidableEq σ] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {B B' e e' : ℝ} (hB : B ≤ B') (he : e ≤ e') (h : w.BaseChangeCompatibility ω S n a β q B e) :
    w.BaseChangeCompatibility ω S n b β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h X hX
  refine ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, eq_zero_of_rat_mul_integral, hfe.trans he, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem exists_uniform_local_pair (w : FlatUltrafilterModel L) (q₁ specialize_first_variable : ℕ) [NeZero q₁] [NeZero specialize_first_variable] :
    ∃ (X : characteristic_locus → mem_of_coordinate_extension w.D q₁) (Y : characteristic_locus → mem_of_coordinate_extension w.D specialize_first_variable), siegel_uniformization_1 (exi_114 X Y) ∧ Loc (exi_114 X Y) := by
  exact exists_local_uniform_joint_extension (D := w.D) q₁ specialize_first_variable

theorem uniformization_projective_transform {w : FlatUltrafilterModel L} {β : L ≃ₐ[ℚ] L} {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → mem_of_coordinate_extension w.D q₁}
    {Y : characteristic_locus → mem_of_coordinate_extension w.D specialize_first_variable} (h : siegel_uniformization_1 (exi_114 X Y)) (k : ℤ) :
    siegel_uniformization_1 (w.galois_translate β X fun o => (k : 𝓞 L) * w.conjugate_integer_family β Y o) := by
  exact uniform_translate_coordinates_mul (w.is_transcendence_basis_sum_elim β) h (k : 𝓞 L)

theorem galois_translate_compatibility {w : FlatUltrafilterModel L} {β : L ≃ₐ[ℚ] L} {q₁ specialize_first_variable : ℕ} {X : characteristic_locus → mem_of_coordinate_extension w.D q₁} {Y : characteristic_locus → mem_of_coordinate_extension w.D specialize_first_variable}
    (h : Loc (exi_114 X Y)) (k : ℤ) : Loc (w.conjugate_integer_family β (w.galois_translate β X fun o => (k : 𝓞 L) * w.conjugate_integer_family β Y o)) := by
  exact translated_coordinates_residue_bound (w.is_transcendence_basis_sum_elim β) h (k : 𝓞 L)

theorem uniformized_pair_estimate {w : FlatUltrafilterModel L} {β : L ≃ₐ[ℚ] L} {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → mem_of_coordinate_extension w.D q₁}
    {Y : characteristic_locus → mem_of_coordinate_extension w.D specialize_first_variable} (hXY : siegel_uniformization_1 (exi_114 X Y)) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 (exi_114 E₆ E')) {τ : ℝ}
    (hτ : thi_100 (fun ω => E₆ ω ≠ w.pow_100 P n (w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o) ω)) +
      thi_100 (fun ω => E' ω ≠ w.pow_100 P n (w.conjugate_integer_family β Y ω)) + 12 * Fintype.card w.D * (specialize_first_variable : ℝ) / q₁ ≤ τ)
    (v : ℕ) (wed_100 : v ≤ 6) :
    w.prime_power_residue_condition_1 P n τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ => w.conjugate_integer_family β (w.galois_translate β X fun o => ((v : ℤ) : 𝓞 L) * w.conjugate_integer_family β Y o)) := by
  have hrd := different_bound_eq_prime_power_reduction hP n
  have h := trace_residue_comparison (w.is_transcendence_basis_sum_elim β) hXY (w.prime_power_reduction P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v wed_100
  unfold FlatUltrafilterModel.prime_power_residue_condition_1
  simp only [hrd]
  exact h

theorem uniform_residue_pair_of_large_prime {w : FlatUltrafilterModel L} {β : L ≃ₐ[ℚ] L} {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → mem_of_coordinate_extension w.D q₁}
    {Y : characteristic_locus → mem_of_coordinate_extension w.D specialize_first_variable} (hXY : siegel_uniformization_1 (exi_114 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.GermExpressionBound)
    {E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ 1)} (hE : siegel_uniformization_1 (exi_114 E₆ E'))
    (hind : Indep E' (exi_114 (w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o)) E₆)) {τ : ℝ}
    (hτ : thi_100 (fun ω => E₆ ω ≠ w.pow_100 P 1 (w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o) ω)) +
      thi_100 (fun ω => E' ω ≠ w.pow_100 P 1 (w.conjugate_integer_family β Y ω)) + 12 * Fintype.card w.D * (specialize_first_variable : ℝ) / q₁ ≤ τ) :
    w.prime_power_residue_condition_1 P 1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o))
          (fun (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => (((2 : ℕ) : ℤ) : 𝓞 L) * w.conjugate_integer_family β Y o))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (exi_114 (fun o (_ : Unit) => w.conjugate_integer_family β (w.galois_translate β X fun o => 6 * w.conjugate_integer_family β Y o) o)
          (fun o (_ : Unit) => E₆ o)) := by
  have hrd := different_bound_eq_prime_power_reduction hSp 1
  have h := uniform_prime_power_residue (w.is_transcendence_basis_sum_elim β) hXY hP (w.prime_power_reduction P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold FlatUltrafilterModel.prime_power_residue_condition_1
  simp only [hrd]
  exact h.1

theorem prime_coordinate_family_comparison {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : FlatUltrafilterModel L}
    {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ} {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    {E' : σ' → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : σ → characteristic_locus → 𝓞 L} {V' : σ' → characteristic_locus → 𝓞 L}
    (h : w.prime_power_residue_condition_1 P n τ (Sum.elim E E') (Sum.elim V V')) : w.prime_power_residue_condition_1 P n τ E V := by
  exact residue_family_congruence (f := fun a => w.pow_100 P n a) h

theorem local_prime_residue_estimate {σ : Type} [Fintype σ] [DecidableEq σ] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : prime_family_estimate ω S n a) {V : σ → characteristic_locus → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_residue_condition_1 P n (local_component_lifting S) E V) : w.SublatticeShiftAndTailConditions ω S n a V := by
  exact ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end PrimeDistribution_10

end com_125.Field.Quantitative_1
