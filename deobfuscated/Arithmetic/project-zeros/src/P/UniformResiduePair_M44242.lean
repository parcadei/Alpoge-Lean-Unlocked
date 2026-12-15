module

public import P.MonotoneCoordinateErrorBound_M79979
public import P.FiniteUnionLeSum_M19182
public import P.PrimePowerSumEqSumComponents_M87564

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticOrbitMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L)

theorem uniform_residue_pair {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) {q q' : ℕ} [NeZero q] [NeZero q'] (Q : ℕ)
    (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : Q ≤ q) (hQ' : Q ≤ q') {X : characteristic_locus → mem_of_coordinate_extension w.D q} {Y : characteristic_locus → mem_of_coordinate_extension w.D q'}
    (hXY : siegel_uniformization_1 (exi_114 X Y)) :
    ∃ E : Fin 2 × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E ![w.conjugate_integer_family 1 X, w.conjugate_integer_family 1 Y] := by
  classical
  let finite_type_of_open_fiber_point : Fin 2 → ℕ := ![q, q']
  haveI : ∀ α, NeZero (finite_type_of_open_fiber_point α) := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact ‹NeZero q›
    · exact ‹NeZero q'›
  let e := (piFinTwoEquiv fun α => mem_of_coordinate_extension w.D (finite_type_of_open_fiber_point α)).symm
  let prepend_coordinate_pair : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (finite_type_of_open_fiber_point α) := fun α o => e (X o, Y o) α
  have h_loc_16121 : siegel_uniformization_1 fun o α => prepend_coordinate_pair α o := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hXY e
  have hQf : ∀ α, Q ≤ finite_type_of_open_fiber_point α := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact hQ
    · exact hQ'
  obtain ⟨E, hE⟩ := w.large_modulus_coordinate_estimate hP n (ν := Fin 2) (q := finite_type_of_open_fiber_point) Q hPQ hQf prepend_coordinate_pair h_loc_16121
  refine ⟨E, ?_⟩
  have hV : (fun α => w.conjugate_integer_family 1 (prepend_coordinate_pair α)) = ![w.conjugate_integer_family 1 X, w.conjugate_integer_family 1 Y] := by
    funext α
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · rfl
    · rfl
  rw [← hV]
  exact hE

theorem signed_witt_relation {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n : ℕ} {ε δ : ℝ}
    {E : Fin 2 × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V W V' : characteristic_locus → 𝓞 L}
    (hE : w.prime_power_approximation_1 P n ε E ![V, W]) (s : 𝓞 L) (hs : s = 1 ∨ s = -1)
    (h : thi_100 (fun o => V' o ≠ V o + s * W o) ≤ δ) :
    w.prime_power_approximation_1 P n (δ + 2 * ε) (galois_binary_residue_family (w.pow_100 P n s) E) ![V', W] := by
  classical
  unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.prime_power_approximation_1 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  have hε : 0 ≤ ε := le_trans measureReal_nonneg (hpr 0 1)
  have hδ : 0 ≤ δ := le_trans measureReal_nonneg h
  refine ⟨?_, fun α τ' => ?_⟩
  · let F : ZMod ((P : ℕ) ^ n) → (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      fun σ e i => if i.1 = 0 then e i + σ * e (1, i.2) else e i
    have hF : ∀ σ e, F (-σ) (F σ e) = e := by
      intro σ e
      funext i
      by_cases hi : i.1 = 0
      · simp only [F, hi, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
        ring
      · simp only [F, hi, if_false]
    let eqv : (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := F (w.pow_100 P n s)
        invFun := F (-w.pow_100 P n s)
        left_inv := hF _
        right_inv := fun e => by simpa using hF (-w.pow_100 P n s) e }
    have hU' : siegel_uniformization_1 (fun o i => E i o) := by convert hU
    convert Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hU' eqv
    rfl
  · have h_mem_2368 : τ' • s = s := by
      rcases hs with rfl | rfl
      · exact smul_one τ'
      · rw [smul_neg, smul_one]
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · have h0 := hpr 0 τ'
      have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 ⊢
      have hsub : {o | galois_binary_residue_family (w.pow_100 P n s) E (0, τ') o ≠ w.pow_100 P n (τ' • V' o)} ⊆
          ({o | E (0, τ') o ≠ w.pow_100 P n (τ' • V o)} ∪ {o | E (1, τ') o ≠ w.pow_100 P n (τ' • W o)}) ∪
            {o | V' o ≠ V o + s * W o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, polynomial_eval_at_point⟩ := hn
        simp only [galois_binary_residue_family, if_true]
        rw [e0, e1, polynomial_eval_at_point, smul_add, smul_mul', h_mem_2368, map_add, w.reduce_matrix_mul_1 hP]
      calc thi_100 (fun o => galois_binary_residue_family (w.pow_100 P n s) E (0, τ') o ≠ w.pow_100 P n (τ' • V' o))
          ≤ IntegralFieldRealization.real (({o | E (0, τ') o ≠ w.pow_100 P n (τ' • V o)} ∪
              {o | E (1, τ') o ≠ w.pow_100 P n (τ' • W o)}) ∪ {o | V' o ≠ V o + s * W o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ h)
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢
      have h_loc_20222 : ∀ o, galois_binary_residue_family (w.pow_100 P n s) E (1, τ') o = E (1, τ') o := fun o => by
        simp only [galois_binary_residue_family, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      simp only [h_loc_20222]
      linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticOrbitMeasure
