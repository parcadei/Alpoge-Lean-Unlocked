module
public import P.PrimePowerSumEqSumComponents_M87564

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_injective_negative_avoiding (k : ℕ) (F : Finset (𝓞 L)) (hF : F.card ≤ 2) :
    ∃ cN : Fin k → ℤ, Function.Injective cN ∧
      ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1 ∧ ((cN v : ℤ) : 𝓞 L) ∉ F := by
  classical
  set I : Finset ℤ := Finset.Icc (-((k : ℤ) + 2)) (-1) with hI
  have hIc : I.card = k + 2 := by
    rw [hI, Int.card_Icc]; omega
  have hinj : Function.Injective (fun x : ℤ => ((x : ℤ) : 𝓞 L)) := by
    intro x y hxy
    have h : (((x : 𝓞 L) : L)) = (((y : 𝓞 L) : L)) := congrArg (fun z : 𝓞 L => (z : L)) hxy
    push_cast at h
    exact_mod_cast h
  have h_loc_9509 : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun x => ((x : ℤ) : 𝓞 L)) ?_ ?_) hF
    · intro x hx
      exact (Finset.mem_filter.1 hx).2
    · intro x _ y _ hxy
      exact hinj hxy
  have hsplit : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card +
      (I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F).card = I.card := by
    convert Finset.card_filter_add_card_filter_not (s := I) (fun x => ((x : ℤ) : 𝓞 L) ∈ F)
  set S : Finset ℤ := I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F with hS
  have h_mem_2526 : k ≤ S.card := by
    omega
  obtain ⟨t, polynomial_criterion_of_level_bounds, htc⟩ := Finset.exists_subset_card_eq h_mem_2526
  refine ⟨fun i => t.orderEmbOfFin htc i, (t.orderEmbOfFin htc).injective, fun v => ?_⟩
  have h := polynomial_criterion_of_level_bounds (Finset.orderEmbOfFin_mem t htc v)
  rw [hS, Finset.mem_filter, hI, Finset.mem_Icc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem place_bound_outside_small_exception (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} (hω : w.GeneratedFunctionAlgebra ω) {a : 𝓞 L} (ha : a ≠ 0) {T' : ℝ} (hT' : 0 ≤ T')
    (hH : Real.log (1 + NumberField.house (a : L)) ≤ T') :
    ω.hol_101 (2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ) fun P => w.pow_100 P 1 a ≠ 0 := by
  have log_height_linear_family : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + NumberField.house (a : L) := by linarith
  have hM := w.eventually_residue_ne_zero hω ha (Hn := 1 + NumberField.house (a : L)) (by linarith) h1
  have hd : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have hε : (Fintype.card w.D : ℝ) * Real.log (1 + NumberField.house (a : L)) / ω.Λ ≤
      2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ := by
    refine (div_le_div_iff_of_pos_right ω.lambda_pos).2 ?_
    have : Real.log (1 + NumberField.house (a : L)) ≤ 2 * (T' + 1) := by linarith
    nlinarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM hε fun P h_loc_14536 hP => ?_
  have hPs : P ∈ w.GermExpressionBound := hω h_loc_14536
  intro h0
  exact hP hPs ((w.iota_eq_zero_iff_power_basis_different_bound hPs a).2 h0)

end com_125.Field.Quantitative_1
