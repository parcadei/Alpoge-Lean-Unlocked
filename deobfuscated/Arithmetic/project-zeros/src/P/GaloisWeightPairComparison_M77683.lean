module

public import P.SmallRangeSequence_M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FiniteFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem galois_weight_pair_comparison {m q q' : ℕ} [NeZero q] [NeZero q'] {a a' : galois_weight_type L} (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (ha' : SublatticeShiftAndTailConditions w sc c B m a') (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m q') {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {Y : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X) (hY : siegel_uniformization_1 Y) :
    w.galois_approximation_condition (RationalUltrascale.depth sc m) (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2)
      ![w.conjugate_integer_family 1 X, w.conjugate_integer_family 1 Y] (R.pow_100 a q X ⊞₂ R.pow_100 a' q' Y) := by
  haveI rat_norm_inv_two_le_one : ∀ i : Fin 2, NeZero (![q, q'] i) := by
    intro i
    fin_cases i
    · simpa using (inferInstance : NeZero q)
    · simpa using (inferInstance : NeZero q')
  let prepend_coordinate_pair : ∀ i : Fin 2, characteristic_locus → mem_of_coordinate_extension w.D (![q, q'] i) :=
    Fin.cases (motive := fun i => characteristic_locus → mem_of_coordinate_extension w.D (![q, q'] i)) X
      (Fin.cases (motive := fun i => characteristic_locus → mem_of_coordinate_extension w.D (![q, q'] i.succ)) Y fun j => j.elim0)
  have hT : (Fintype.card (Fin 2) : ℝ) ≤ sc.T := by
    have := sc.hundred_le_thirtieth_power
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have h := R.parameter_estimate (ν := Fin 2) m ![a, a'] ![q, q'] prepend_coordinate_pair (fun _ => 1) hT
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) (fun _ => le_rfl)
  have h_loc_1352 : (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => (fun _ : Fin 2 => (1 : ℝ≥0)) p.1 • ![a, a'] p.1 p.2) =
      fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_loc_8305 : (fun i => w.conjugate_integer_family 1 (prepend_coordinate_pair i)) = ![w.conjugate_integer_family 1 X, w.conjugate_integer_family 1 Y] := by
    funext i
    fin_cases i <;> rfl
  have height_bound_scaled_monomial : prime_power_fiber_scaling_finset_sum Finset.univ (fun i : Fin 2 => (fun _ : Fin 2 => (1 : ℝ≥0)) i • R.pow_100 (![a, a'] i) (![q, q'] i) (prepend_coordinate_pair i)) =
      R.pow_100 a q X ⊞₂ R.pow_100 a' q' Y := by
    rw [PrimeIndexedMeasures.sum_eq_pair_add_sum_erase]
    simp only [one_smul]
    rfl
  rw [h_loc_1352, h_loc_8305, height_bound_scaled_monomial] at h
  exact h

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.FiniteFieldMeasures
