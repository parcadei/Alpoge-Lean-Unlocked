module
public import P.FiniteUnionLeSum_M19182
public import P.FiniteImagePairComparison_M59559
public import P.ExistsUniformWeightPowerBound_M89921
public import P.FinsetSumMemCone_M52545
public import P.CardCoordinateExtension_M32419
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisExtension_5

theorem valuation_matrix_le_sqrt (w : FlatUltrafilterModel L) {q : ℕ} [NeZero q] {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Γ : Type} [Fintype Γ]
    (f : mem_of_coordinate_extension w.D q → Γ) {T : ℝ} (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ T) :
    isi_100 (witt_lift_matrix_condition w.W (f ∘ X)) ≤ √T := by
  have h1 : H (f ∘ X) ≤ H X := entropy_le_of_observable hX.1 (fun ω ω' h => by simp [Function.comp, h])
  rw [hX.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h1
  rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq (hX.1.comp f)]
  exact Real.sqrt_le_sqrt (h1.trans hq)

theorem card_galois_eq_card_index (w : FlatUltrafilterModel L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]

theorem tau_le_one_1 (sc : RationalUltrascale) : sc.τ ≤ 1 := by
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have hTi : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith [sc.linear_count_le_log_cube]
  exact sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg he.le (by linarith)) h1)

end GaloisExtension_5

open GaloisExtension_5

theorem galois_coordinate_comparison_1 (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {M M₀ : ℕ} [NeZero M] [NeZero M₀]
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.scaled_measure_family sc M a) (J' : w.scaled_measure_family sc M₀ a) (hc : w.extension_set_of_finset ≤ sc.T) (hM : M₀ ≤ M)
    {X : characteristic_locus → mem_of_coordinate_extension w.D M} {X' : characteristic_locus → mem_of_coordinate_extension w.D M₀} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') {ρ : ℝ}
    (hρ : thi_100 (fun o => w.conjugate_integer_family 1 X o ≠ w.conjugate_integer_family 1 X' o) ≤ ρ) (h_loc_23429 : ρ ≤ sc.τ / 4) {Γ : Type} [Fintype Γ]
    (f : 𝓞 L → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    matrix_family_bilinear_form (w.coordinate_measure J X) (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X)) ≤
      matrix_family_bilinear_form (w.coordinate_measure J' X') (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X')) + 40 * (Fintype.card w.D : ℝ) * sc.e * √sc.T +
        2 * exists_uniform_approximation_exponent ρ sc.T * (isi_100 (w.coordinate_measure J X) + isi_100 (w.coordinate_measure J' X')) := by
  have hτ1 := tau_le_one_1 sc
  have outside_exceptional_primes : ∀ τ : L ≃ₐ[ℚ] L, thi_100 (fun o => w.conjugate_integer_family τ X o ≠ w.conjugate_integer_family τ X' o) ≤ sc.τ / 2 := fun τ => by
    refine le_trans (ResidueSums.event_functional_mono fun o h => ?_) (hρ.trans (by linarith [sc.tau_pos]))
    intro h'
    exact h (by rw [FlatUltrafilterModel.conjugate_integer_family_eq_smul w τ X o, FlatUltrafilterModel.conjugate_integer_family_eq_smul w τ X' o, h'])
  have hdist : dist (w.coordinate_measure J X) (w.coordinate_measure J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e) := by
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    calc ∑ τ ∈ Finset.univ, dist ((J τ).Y X) ((J' τ).Y X') ≤ ∑ h_arg_5252 ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 20 * sc.e :=
          Finset.sum_le_sum fun τ _ => com_125.Field.Quantitative_1.FlatUltrafilterModel.InvariantPairApproximation.pair_approximation_comparison w (J τ) hc (J' τ) hX hX' (outside_exceptional_primes τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : Loc (f ∘ w.conjugate_integer_family 1 X) := (w.conjugate_local 1 hX.1).comp f
  have hL' : Loc (f ∘ w.conjugate_integer_family 1 X') := (w.conjugate_local 1 hX'.1).comp f
  have hF : dist (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X)) (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X')) ≤ 2 * exists_uniform_approximation_exponent ρ sc.T :=
    com_125.dist_le_of_rare_disagreement_1 w.W hL hL'
      (le_trans (ResidueSums.event_functional_mono fun o h => by intro h'; apply h; simp only [Function.comp_apply, h']) hρ) (by linarith) hf
  have h_le_8256 : isi_100 (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq hL']
    exact Real.sqrt_le_sqrt ((com_125.entropy_le_log_card_of_loc hL').trans hf)
  have hA := pairing_sub_profile_bound (w.coordinate_measure J X) (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X)) (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X'))
  have hB := pairing_sub_profile_bound (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X')) (w.coordinate_measure J X) (w.coordinate_measure J' X')
  rw [matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (w.coordinate_measure J X), matrix_family_pairing_comm (witt_lift_matrix_condition _ _) (w.coordinate_measure J' X')] at hB
  have he : 0 ≤ sc.e := sc.ramification_index_pos.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have period_pairing_add_left_1 : 0 ≤ exists_uniform_approximation_exponent ρ sc.T := Real.sqrt_nonneg _
  have h_mem_2162 : isi_100 (w.coordinate_measure J X) * dist (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X)) (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X')) ≤
      isi_100 (w.coordinate_measure J X) * (2 * exists_uniform_approximation_exponent ρ sc.T) := mul_le_mul_of_nonneg_left hF (matrix_norm_nonneg _)
  have h_monic_25 : isi_100 (witt_lift_matrix_condition w.W (f ∘ w.conjugate_integer_family 1 X')) * dist (w.coordinate_measure J X) (w.coordinate_measure J' X') ≤
      √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) :=
    mul_le_mul h_le_8256 hdist dist_nonneg hs
  have hA' := (le_abs_self _).trans hA
  have hB' := (le_abs_self _).trans hB
  have h3 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T := mul_nonneg (mul_nonneg hd he) hs
  have h4 : √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) =
      20 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T) := by ring
  have h5 : 0 ≤ exists_uniform_approximation_exponent ρ sc.T * isi_100 (w.coordinate_measure J' X') := mul_nonneg period_pairing_add_left_1 (matrix_norm_nonneg _)
  rw [← card_galois_eq_card_index w]
  nlinarith

end com_125.Field.Quantitative_1
