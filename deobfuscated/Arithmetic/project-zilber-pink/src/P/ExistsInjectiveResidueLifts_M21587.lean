module
public import P.RelativeDifferentialPointData_M26888
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.BoundOfGaloisAction_M48304

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LocalVolume_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem exists_injective_residue_lifts (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := EquivariantRadialContraction.bound_of_galois_action w.radial_contraction 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, h_loc_2879, hneg⟩ := subspace_bound_condition.exists_injective_residue_lifts _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := abs_norm_eq_pow_and_degree_bounds p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have h_loc_25060 : (1 : ℝ) ≤ measure_eq_2 := le_trans (by norm_num) K.hundred_le_parameter
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_loc_13041 : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ measure_eq_2 := K.sum_compl_coordinates_pow_nonneg
  have h_loc_14222 : (Fintype.card C : ℝ) ≤ measure_eq_2 := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ prime_ideal_index L p.1.P p.1.pol_102 := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ prime_ideal_index L p.1.P p.1.pol_102 ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ measure_eq_2 := h_loc_13041
  have h_le_3913 : measure_eq_2 ≤ sc.T := by
    rw [K.T_eq]
    calc measure_eq_2 = measure_eq_2 ^ 1 := (pow_one _).symm
      _ ≤ measure_eq_2 ^ 30 := pow_le_pow_right₀ h_loc_25060 (by norm_num)
  have h_loc_9470 : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have hle_118 : ((p.1.P : ℕ) : ℝ) ≤ measure_eq_2 := by
    calc ((p.1.P : ℕ) : ℝ) = ((p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 h_loc_9470
      _ ≤ measure_eq_2 := h_loc_13041
  have hc1 : 1 ≤ w.extension_set_of_finset := hb.one_le
  have h_loc_9592 : w.extension_set_of_finset ^ 5 ≤ measure_eq_2 :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.extension_set_le
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans h_loc_14222 h_le_3913, injective_galois_smul p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have h_loc_5199 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have wed_100 : ul v = (n : 𝓞 L) := by
      rw [← h_loc_5199] at h
      exact MulAction.injective σ h
    have := hneg v n wed_100
    omega
  · intro v
    have adj_101 : (0 : ℝ) ≤ measure_eq_2 := le_trans zero_le_one h_loc_25060
    calc NumberField.house (ul v : L) ≤ w.extension_set_of_finset ^ 5 * ((p.1.P : ℕ) : ℝ) := h_loc_2879 v
      _ ≤ measure_eq_2 * measure_eq_2 := mul_le_mul h_loc_9592 hle_118 (by positivity) adj_101
      _ = measure_eq_2 ^ 2 := by ring
      _ ≤ measure_eq_2 ^ (30 * 62) := pow_le_pow_right₀ h_loc_25060 (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end com_125.Field.Quantitative_1.subspace_bound_condition.LocalVolume_3
