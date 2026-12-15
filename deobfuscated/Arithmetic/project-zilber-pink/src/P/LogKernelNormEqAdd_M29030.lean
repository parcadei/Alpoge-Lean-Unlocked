module
public import P.RelativeDifferentialPointData_M26888

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PlaceDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)}
  {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)}

open Classical in
theorem log_kernel_norm_eq_add (p : PadicComplexValuation L) :
    1 ≤ padic_place_weight p ∧ Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) = Real.log (padic_place_weight p) + Real.log (place_index p : ℝ) := by
  have hPp : (place_index p).Prime := p.1.P.2
  have hP1 : 1 < place_index p := hPp.one_lt
  have h_lt_117 : (0 : ℝ) < (place_index p : ℝ) := by exact_mod_cast hPp.pos
  have hle : Ideal.span {((place_index p : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact prime_mem_ker p.1.ι
  have hnorm : Ideal.absNorm (Ideal.span {((place_index p : ℕ) : 𝓞 L)}) =
      place_index p ^ Module.finrank ℤ (𝓞 L) := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap]
    simp
  have hdvd : Ideal.absNorm (RingHom.ker p.1.ι) ∣ place_index p ^ Module.finrank ℤ (𝓞 L) :=
    hnorm ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hPp).1 hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact RingHom.ker_ne_top p.1.ι (Ideal.absNorm_eq_one_iff.1 (by simpa using hm))
  have hf : polynomial_size_2 p = m := by
    change Nat.log (place_index p) (Ideal.absNorm (RingHom.ker p.1.ι)) = m
    rw [hm]
    exact Nat.log_pow hP1 m
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = place_index p ^ m := by
    rw [← hm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hQ : padic_place_weight p = (place_index p : ℝ) ^ (m - 1) := by
    rw [padic_place_weight, hf]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact one_le_pow₀ (by exact_mod_cast hP1.le)
  · rw [hcard, hQ, ← Real.log_mul (pow_pos h_lt_117 _).ne' h_lt_117.ne', ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
    push_cast
    rfl

end com_125.Field.Quantitative_1.subspace_bound_condition.PlaceDistribution
