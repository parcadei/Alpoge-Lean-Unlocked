module
public import P.UniformizationOfEncodingBounds_M73993
public import P.SiegelUniformizationCoordinate_M48199

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem uniform_coordinates_at_good_prime (w : FlatUltrafilterModel L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → characteristic_locus → mem_of_coordinate_extension w.D (q α)} (hX : siegel_uniformization_1 fun o α => X α o) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (fun o α => E α o) ∧
      ∀ α, thi_100 (fun o => E α o ≠ w.pow_100 P n (w.conjugate_integer_family β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have int_109 : Loc (fun _ : characteristic_locus => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : characteristic_locus => ()) := by
    refine ⟨hX.1, int_109, fun c z => ?_⟩
    cases z
    simp [thi_100]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_mem_1416, h_le_784, -, hpr⟩ := uniformization_of_indep_local w (β := β) hX int_109 hind hP hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_loc_19390 : padic_coefficient_condition (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α => (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_le_784.comp h_loc_19390
  · refine le_trans ?_ (hpr α)
    unfold thi_100
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.pow_100 P n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X α o))
    rw [heq, h_mem_1416]

theorem FlatUltrafilterModel.uniform_residue_distance_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α))
    {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    dist (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A E) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n B E) ^ 2 = ∑ α, Cone.subspace_comparison (P : ℕ) n (A α) (B α) := by
  exact w.exists_derivation_over_algebraic_extension.uniform_residue_distance_bound hP hA hB hE

end com_125.Field.Quantitative_1
