module
public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteSetMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis

theorem uniform_domain_map_estimate {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    {valuation_range : ℝ} (h1 : 1 ≤ valuation_range) (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (hX : siegel_uniformization_1 X) :
    H X ≤ κ * (m + 1) * Real.log (3 * valuation_range) := by
  classical
  rw [hX.H]
  set F : ℤ := ⌊valuation_range⌋ with hF
  have hF0 : (0 : ℤ) ≤ F := Int.floor_nonneg.mpr (by linarith)
  have hne_107 : (F : ℝ) ≤ valuation_range := Int.floor_le valuation_range
  have hmem : ∀ x α, domain_weight_vector 𝓔 N x α ∈ Finset.Icc (-F) F := by
    intro x α
    have h := hR x α
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-domain_weight_vector 𝓔 N x α : ℤ) : ℝ) ≤ valuation_range := by push_cast; linarith
      have := Int.le_floor.mpr h'
      linarith
    · exact Int.le_floor.mpr h.2
  let f : EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ↥(Finset.Icc (-F) F)) := fun x α => ⟨domain_weight_vector 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrArg Subtype.val (congrFun hxy α)
    simpa [f] using this
  have hc1 := Fintype.card_le_of_injective f hf
  have h_loc_14752 : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
    ring
  have nor_101 : Fintype.card (NormalizedWeightCoordinates κ m → ↥(Finset.Icc (-F) F)) = (Finset.Icc (-F) F).card ^ (κ * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have h_loc_4328 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by
    exact_mod_cast h_loc_14752
  have h_loc_14222 : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (3 * valuation_range) ^ (κ * (m + 1)) := by
    have h1 : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (((Finset.Icc (-F) F).card : ℕ) : ℝ) ^ (κ * (m + 1)) := by
      exact_mod_cast hc1.trans (le_of_eq nor_101)
    refine h1.trans ?_
    rw [h_loc_4328]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hpos : (0 : ℝ) < 3 * valuation_range := by linarith
  have hle_124 : 0 ≤ Real.log (3 * valuation_range) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (Fintype.card (EquivariantDomainMap 𝓔 N)) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (by exact_mod_cast h0) h_loc_14222
    rw [Real.log_pow] at this
    push_cast at this
    linarith

end ExtendedRiemannHypothesis_1.Filter.FiniteSetMeasure_2
