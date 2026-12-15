module
public import P.PeriodUniformization_M74610
public import P.PrimePowerSumEqSumComponents_M87564
public import P.RowTransvectionPreservesSpan_M26343
public import P.PrimeFiltrationConstantBound_M68164
public import P.SiegelUniformizationRowAdd_M09271

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.ArithmeticCharacteristicLocus
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def gal_200 {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁) (c : (L ≃ₐ[ℚ] L) → ZMod m)
    (separating_coordinates_smul : List (L ≃ₐ[ℚ] L)) (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod m :=
  separating_coordinates_smul.foldr (fun t F => row_transvection F (none, t) (some (.inr j), t) (c t)) E

omit [IsGalois ℚ L] in
open Classical in
theorem galois_coordinate_update_apply {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁)
    (c : (L ≃ₐ[ℚ] L) → ZMod m) (separating_coordinates_smul : List (L ≃ₐ[ℚ] L)) (hls : separating_coordinates_smul.Nodup)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod m) (α : Option (σ₀ ⊕ σ₁)) (t : L ≃ₐ[ℚ] L) (o : characteristic_locus) :
    gal_200 j c separating_coordinates_smul E (α, t) o =
      if α = none ∧ t ∈ separating_coordinates_smul then E (none, t) o + c t * E (some (.inr j), t) o else E (α, t) o := by
  induction separating_coordinates_smul generalizing α t with
  | nil => simp [gal_200]
  | cons s separating_coordinates_smul ih =>
    rw [List.nodup_cons] at hls
    obtain ⟨hs, hls⟩ := hls
    show row_transvection (gal_200 j c separating_coordinates_smul E) (none, s) (some (.inr j), s) (c s) (α, t) o = _
    simp only [row_transvection]
    by_cases hx : (α, t) = (none, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      rw [hx, Function.update_self, ih hls, ih hls]
      simp [hs]
    · rw [Function.update_of_ne hx, ih hls]
      by_cases hα : α = none
      · subst hα
        have polynomial_criterion_of_level_bounds : t ≠ s := fun h => hx (by rw [h])
        simp [polynomial_criterion_of_level_bounds]
      · simp [hα]

open Classical in
theorem prime_galois_coordinate_update (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (scaled_pair_sum : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, nonnegative_function_family_bound n (b i))
    (heq : ∀ τ', τ' ≠ scaled_pair_sum → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : w.prime_power_approximation_1 P n τ E V)
    (u : 𝓞 L) {V₀ : characteristic_locus → 𝓞 L} (h_arg_528 : thi_100 (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E' =
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (w.pow_100 P n (scaled_pair_sum • u))) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hU, hpr⟩ := hE
  have h_loc_6163 : 0 ≤ τ₀ := le_trans (FiniteMeasureModels.frame_weight_nonneg _) h_arg_528
  let c : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) := fun t => w.pow_100 P n (t • u)
  let com_108 : List (L ≃ₐ[ℚ] L) := (Finset.univ.filter (· ≠ scaled_pair_sum)).toList
  have h_mem_588 : com_108.Nodup := Finset.nodup_toList _
  have hmem : ∀ t, t ∈ com_108 ↔ t ≠ scaled_pair_sum := by intro t; simp [com_108]
  let E₁ := row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (c scaled_pair_sum)
  have hsplit : gal_200 j c (com_108 ++ [scaled_pair_sum]) E = gal_200 j c com_108 E₁ := by
    simp only [gal_200, List.foldr_append]
    rfl
  have szp_100 : (com_108 ++ [scaled_pair_sum]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h_mem_588, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmem x).1 hx
  have hle_121 : ∀ α t o, gal_200 j c com_108 E₁ (α, t) o =
      if α = none then E (none, t) o + w.pow_100 P n (t • u) * E (some (.inr j), t) o else E (α, t) o := by
    intro α t o
    rw [← hsplit, galois_coordinate_update_apply j c _ szp_100]
    by_cases hα : α = none
    · have ht : t ∈ com_108 ++ [scaled_pair_sum] := by
        by_cases h : t = scaled_pair_sum
        · simp [h]
        · exact List.mem_append_left _ ((hmem t).2 h)
      simp [hα, ht, c]
    · simp [hα]
  let qs : List ((Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) × (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ×
      ZMod ((P : ℕ) ^ n)) := com_108.map fun t => ((none, t), (some (.inr j), t), c t)
  have hq : qs.foldr (fun q F => row_transvection F q.1 q.2.1 q.2.2) E₁ = gal_200 j c com_108 E₁ := by
    simp only [qs, List.foldr_map]
    rfl
  have hoff : ∀ q ∈ qs, q.1 ≠ (none, scaled_pair_sum) ∧ q.1 ≠ (some (.inr j), scaled_pair_sum) ∧ q.2.1 ≠ (none, scaled_pair_sum) ∧
      q.2.1 ≠ (some (.inr j), scaled_pair_sum) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h := (hmem t).1 ht
    simp [h]
  have h_ne_zero_1195 : ∀ q ∈ qs, b q.1 = b q.2.1 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    exact heq t ((hmem t).1 ht)
  have hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
      simp
    · rw [List.pairwise_map]
      refine h_mem_588.imp fun {t t'} htt' => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hU' : siegel_uniformization_1 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hU
  have hU₁ : siegel_uniformization_1 fun o i => E₁ i o := com_125.siegel_uniformization_row_add (by simp) hU' (c scaled_pair_sum)
  have hR := disjoint_transvections_invariance (w.exists_derivation_over_algebraic_extension.sys P h7) b hb (i := (none, scaled_pair_sum)) (j := (some (.inr j), scaled_pair_sum)) (by simp) qs
    hoff h_ne_zero_1195 hdisj E₁ hU₁
  dsimp only at hR
  rw [hq] at hR
  obtain ⟨h_loc_21213, h_le_8075, -⟩ := hR
  refine ⟨gal_200 j c com_108 E₁, ⟨?_, fun α t => ?_⟩, ?_⟩
  · convert h_loc_21213
  · cases α with
    | none =>
      have hsub : {o | gal_200 j c com_108 E₁ (none, t) o ≠ w.pow_100 P n (t • V₀ o)} ⊆
          ({o | E (none, t) o ≠ w.pow_100 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.pow_100 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
        intro o ho
        simp only [Set.mem_ofPred_eq, Set.mem_union] at ho ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply ho
        rw [hle_121 none t o, if_pos rfl, h1, h2, h3, smul_add, smul_mul', map_add, w.reduce_matrix_mul_1 hP]
      calc thi_100 (fun o => gal_200 j c com_108 E₁ (none, t) o ≠ w.pow_100 P n (t • (Option.elim none V₀ fun γ => V (some γ)) o))
          = thi_100 (fun o => gal_200 j c com_108 E₁ (none, t) o ≠ w.pow_100 P n (t • V₀ o)) := rfl
        _ ≤ IntegralFieldRealization.real (({o | E (none, t) o ≠ w.pow_100 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.pow_100 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o}) := MeasureTheory.measureReal_mono hsub
        _ ≤ IntegralFieldRealization.real ({o | E (none, t) o ≠ w.pow_100 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.pow_100 P n (t • V (some (.inr j)) o)}) +
            IntegralFieldRealization.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (IntegralFieldRealization.real {o | E (none, t) o ≠ w.pow_100 P n (t • V none o)} +
            IntegralFieldRealization.real {o | E (some (.inr j), t) o ≠ w.pow_100 P n (t • V (some (.inr j)) o)}) +
            IntegralFieldRealization.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
          gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
          gcongr
          · exact hpr none t
          · exact hpr (some (.inr j)) t
          · exact h_arg_528
        _ ≤ τ' := by linarith
    | some γ =>
      have h1 : gal_200 j c com_108 E₁ (some γ, t) = E (some γ, t) := by
        funext o
        rw [hle_121 (some γ) t o]
        simp
      show thi_100 (fun o => gal_200 j c com_108 E₁ (some γ, t) o ≠ w.pow_100 P n (t • V (some γ) o)) ≤ τ'
      rw [h1]
      exact (hpr (some γ) t).trans (by linarith)
  · rw [com_125.FlatUltrafilterModel.prime_filtration_constant_bound w.exists_derivation_over_algebraic_extension P h7 n b, com_125.FlatUltrafilterModel.prime_filtration_constant_bound w.exists_derivation_over_algebraic_extension P h7 n b, h_le_8075]

end com_125.Field.Quantitative_1.ArithmeticCharacteristicLocus
