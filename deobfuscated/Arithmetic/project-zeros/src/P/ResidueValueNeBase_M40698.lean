module

public import P.SmallRangeSequence_M22798
public import P.SiegelPrimePowerUniformization_M41434
public import P.SiegelUniformizationSwap_M73360
public import P.GaloisCoordinatesOfDvd_M77822
public import P.PrimeCoordinateUniformization_M01601

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_value_ne_base (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n q q' : ℕ} [NeZero q] [NeZero q']
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] (height_ratio_le : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (h_loc_3991 : (P : ℕ) ^ n ≤ q')
    (X : characteristic_locus → mem_of_coordinate_extension w.D q') (h_loc_24608 : κ → characteristic_locus → mem_of_coordinate_extension w.D q) (hU : siegel_uniformization_1 (exi_114 X fun o k => h_loc_24608 k o)) :
    ∃ E' : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q') E' (fun _ => w.conjugate_integer_family 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) ∧
      siegel_uniformization_1 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (h_loc_24608 i.1) (fun o' => -w.conjugate_integer_family 1 X o') o))) ∧
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q)
        (fun i o => E' ((), i.2) o + w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (h_loc_24608 i.1) (fun o' => -w.conjugate_integer_family 1 X o') o)))
        (fun k => w.conjugate_integer_family 1 (h_loc_24608 k)) := by
  classical
  have hD := PrimeIndependence.siegel_uniformization_swap_1 w X h_loc_24608 hU
  obtain ⟨hX, h_loc_504, h_loc_12507⟩ := uniform_pair_iff.1 hD
  obtain ⟨E', hle_121, hind⟩ := PrimeIndependence.siegel_prime_power_uniformization w hP n h_loc_3991 hX h_loc_12507
  have h_loc_129 := hle_121
  unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.prime_power_approximation_1 at h_loc_129
  have h_loc_2605 := PrimeIndependence.galois_coordinates_of_dvd w hP height_ratio_le
    (fun k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o')) h_loc_504 E' (by convert h_loc_129.1) hind
  refine ⟨E', hle_121, hind, by convert h_loc_2605, ?_⟩
  unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.prime_power_approximation_1
  refine ⟨by convert h_loc_2605, fun k τ' => ?_⟩
  dsimp only
  have h1 := h_loc_129.2 () τ'
  have h2 := PrimeIndependence.prime_coordinate_uniformization w hP n X h_loc_24608 hU k τ'
  refine le_trans (ResidueSums.measure_le_add_of_cover (B := fun o => E' ((), τ') o ≠ w.pow_100 P n (τ' • w.conjugate_integer_family 1 X o))
    (C := fun o => w.pow_100 P n (τ' • w.conjugate_integer_family 1 (h_loc_24608 k) o) ≠
      w.pow_100 P n (τ' • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o)) +
        w.pow_100 P n (τ' • w.conjugate_integer_family 1 X o)) ?_) (add_le_add h1 h2)
  intro o hB hC hA
  apply hA
  push_neg at hB hC
  rw [hC, hB, add_comm]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantFieldMeasure
