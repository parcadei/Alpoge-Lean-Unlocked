module
public import P.FiniteSystemHypotheses_M70976

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.period_derivation_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]

variable {c₂ cF : ℕ} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {fin_100 : ℝ}
  {integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem exists_coordinate_extension (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (hK : K.galois_profile_condition Alg_100 a) (hX : siegel_uniformization_1 fun o γ => X γ o)
    (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) {o : ℝ} (Λ : w.Inv_100 sc ν Alg_100 a o) (X' : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 x)) (hX' : siegel_uniformization_1 X') :
    w.galois_approximation_condition sc integer_index_set.a (fun α => α.elim (w.conjugate_integer_family 1 X') fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ))
      (Λ.field_range_le_of_ratios_generate (Function.update X x X')) := by
  have hω : w.GeneratedFunctionAlgebra sc.ω := K.log_terms_le_fractional_powers.2.2.1.generated_algebra_of_ideal_bounds
  obtain ⟨-, -, -, -, -, h_loc_3192, hle_119, h_lt_1192⟩ := h_loc_22387
  have hXm : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.mp hX).1
  have hU : ∀ γ, siegel_uniformization_1 (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition.exists_integral_reindexing w hω (split_two_indices x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.conjugate_family_bound hU)
  simp only [Equiv.symm_symm] at h2
  have ha : integer_index_set.a = fun i => a (split_two_indices x y hxy i.1, i.2) := funext h_lt_1192
  have hV : (fun α : Option (FiniteSystemHypotheses x y ⊕ Unit) => α.elim (w.conjugate_integer_family 1 X') fun γ => w.conjugate_integer_family 1 (integer_index_set.U γ)) =
      fun β => w.conjugate_integer_family 1 (Function.update X x X' (split_two_indices x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [split_two_indices]
    · simp [split_two_indices, hle_119, Function.update_of_ne γ.2.1]
    · cases u; simp [split_two_indices, h_loc_3192, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem ultrascale_weight_swap (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (hK : K.galois_profile_condition Alg_100 a) (hX : siegel_uniformization_1 fun o γ => X γ o)
    (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.Inv_100 sc ν Alg_100 a' o') :
    w.galois_approximation_condition sc (integer_index_set.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) integer_index_set.V (Λ'.field_range_le_of_ratios_generate X) := by
  have hω : w.GeneratedFunctionAlgebra sc.ω := K.log_terms_le_fractional_powers.2.2.1.generated_algebra_of_ideal_bounds
  obtain ⟨-, -, h_loc_17227, -, -, h_loc_3192, hle_119, h_lt_1192⟩ := h_loc_22387
  have hXm : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.mp hX).1
  have hs : ∀ i, nonnegative_function_family_bound sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition.exists_integral_reindexing w hω (split_two_indices x y hxy).symm hs (Λ'.conjugate_family_bound hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : integer_index_set.V = fun β => w.conjugate_integer_family 1 (X (split_two_indices x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [NumberFieldScaleData.V, split_two_indices, h_loc_17227]
    · simp [NumberFieldScaleData.V, split_two_indices, hle_119]
    · cases u; simp [NumberFieldScaleData.V, split_two_indices, h_loc_3192]
  have hinj : Function.Injective
      (fun j : Option (FiniteSystemHypotheses x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (split_two_indices x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((split_two_indices x y hxy).injective h.1) h.2
  have ha : integer_index_set.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (split_two_indices x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have hlo_119 := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at hlo_119
    simp only [Function.comp_apply, h_lt_1192]
    rw [hlo_119]
    rfl
  rw [ha, hV]
  exact h2

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.period_derivation_condition
