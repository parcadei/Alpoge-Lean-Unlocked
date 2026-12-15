module

public import P.BallFamilyEstimate_M76608
public import P.ExistsInjectiveResidueLifts_M21587
public import P.FinsetSumMemCone_M52545

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalVolume_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_fold_le_sum_error {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} (l : List ι)
    (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_sum_le_sum_dist_1 {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} (s : Finset ι)
    (u v : ι → W.M.F) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact dist_fold_le_sum_error _ _ _

private theorem finite_residue_range {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L}
    {p : PadicComplexValuation L} {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) :
    Finite p.1.ι.range ∧ (Nat.card p.1.ι.range : ℝ) ≤ sc.T := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := LocalVolume_3.exists_injective_residue_lifts K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  refine ⟨Nat.finite_of_card_ne_zero (by omega), ?_⟩
  rw [he]
  exact hT

theorem ball_coordinate_estimate {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (extend_coordinate_family w X pos W (pos α))) t)
      (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) := by
  obtain ⟨hfin, h_loc_25005⟩ := finite_residue_range K
  letI : Fintype p.1.ι.range := Fintype.ofFinite _
  have exh_100 : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans h_loc_25005
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_6344 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one adj_101]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith [sc.hundred_le_thirtieth_power]
    linarith [sc.linear_count_le_log_cube, sc.hundred_le_thirtieth_power]
  have hτ1 : sc.τ ≤ 1 := sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) h_loc_6344)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  have hV : Loc (fun o => ((fun γ => X γ o), (fun α => W α o))) := hG.inherited_identity.1
  have h_loc_24996 : ∀ {Δ : Type} (Z : characteristic_locus → Δ), (∀ o o', (∀ γ, X γ o = X γ o') → (∀ α, W α o = W α o') → Z o = Z o') →
      Loc Z := fun Z int_109 => hV.smooth_curve_pair_function fun o o' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact int_109 o o' (fun γ => congrFun h₁ γ) (fun α => congrFun h₂ α)
  unfold exists_iterate_close_to_constant
  refine (dist_sum_le_sum_dist_1 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : characteristic_locus → p.1.ι.range := fun o => ⟨residue_coordinates p (extend_coordinate_family w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : characteristic_locus → p.1.ι.range := fun o => ⟨residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o,
    ⟨w.conjugate_integer_family 1 (X (pos α)) o + w.conjugate_integer_family 1 (W α) o, map_add _ _ _⟩⟩
  have e₁ : witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (extend_coordinate_family w X pos W (pos α))) = witt_lift_matrix_condition (w.A.res p.1.P) Z₁ :=
    valuation_matrix_eq_of_same_fibers (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  have e₂ : witt_lift_matrix_condition (w.A.res p.1.P) (fun o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) = witt_lift_matrix_condition (w.A.res p.1.P) Z₂ :=
    valuation_matrix_eq_of_same_fibers (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  rw [e₁, e₂]
  have hpr : thi_100 (fun o => Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have e : (fun o => Z₁ o ≠ Z₂ o) =
        fun o => residue_coordinates p (extend_coordinate_family w X pos W (pos α)) o ≠ residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o :=
      funext fun o => propext (not_congr Subtype.ext_iff)
    rw [e]
    exact ball_family_estimate hG α
  refine dist_le_of_rare_disagreement_1 _ (h_loc_24996 Z₁ fun o o' hX hW => ?_) (h_loc_24996 Z₂ fun o o' hX hW => ?_) hpr hτ2 exh_100
  · have hs : extend_coordinate_family w X pos W (pos α) o = extend_coordinate_family w X pos W (pos α) o' := by
      unfold extend_coordinate_family
      split
      · simp only [FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family, hX, hW]
      · exact hX _
    apply Subtype.ext
    simp only [Z₁, residue_coordinates, FlatUltrafilterModel.conjugate_integer_family, hs]
  · apply Subtype.ext
    simp only [Z₂, residue_coordinates, FlatUltrafilterModel.conjugate_integer_family, hX, hW]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalVolume_1
