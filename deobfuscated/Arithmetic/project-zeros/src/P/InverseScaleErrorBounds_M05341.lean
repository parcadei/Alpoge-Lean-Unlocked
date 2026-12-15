module

public import P.SquareCornerBoundsMap_M16091
public import P.InvariantSiegelFamilyExt_M23479
public import P.CardCarryPairsLe_M47867
public import P.BoundedParameterSetSmul_M92708

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {q₁ q₁' : σ → ℕ} [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def residue_box_pair_transform (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
    (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (combine_residue_families_1 a.1 d.1, combine_residue_families_1 a.2 d.2)

theorem projective_image_error_bound (θ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) (η : Inv_100 w (∀ α, ZMod (q₁ α))) {δ : ℝ}
    (h : Le combine_residue_families_1 y η δ) (hT : modular_divisibility_data_condition_1 sc) :
    Le combine_residue_families_1 (global_bound_of_projective_image θ y) (global_bound_of_projective_image θ η) (δ + neg_mul_error_bound sc 3) := by
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have hlo_101 : 0 ≤ neg_mul_error_bound sc 3 := by
    unfold neg_mul_error_bound
    exact Real.rpow_nonneg adj_101 _
  exact family_le_mono (projective_image_relation h θ) (by linarith)

theorem inverse_scale_error_bounds (hT : modular_divisibility_data_condition_1 sc) : 0 ≤ (sc.T ^ 9)⁻¹ ∧ (sc.T ^ 9)⁻¹ ≤ 1 ∧ 0 ≤ neg_mul_error_bound sc 3 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one pol_110
  refine ⟨inv_nonneg.mpr (pow_nonneg adj_101 9), inv_le_one_of_one_le₀ (one_le_pow₀ pol_110), ?_⟩
  unfold neg_mul_error_bound
  exact Real.rpow_nonneg adj_101 _

theorem analytic_matrix_modulus_bound (y : Inv_100 w (∀ α, ZMod (q α))) (η : Inv_100 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (hT : modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_mem_1130 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_arg_11453 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le combine_residue_families_1 (exists_algebraically_closed_lift 1 q' y) (exists_algebraically_closed_lift 1 q₁' η) (δ + e + Λ * int_to_lex_product ((sc.T ^ 9)⁻¹) S + neg_mul_error_bound sc 3) := by
  obtain ⟨h0, h1, hlo_101⟩ := inverse_scale_error_bounds hT
  exact family_le_mono (ResidueEquivalences.analytic_matrix_exception_bound h orbit_height h0 h1
    (ResidueCounting.card_exceptional_residue_pairs_le (q := q) hT hσ h_mem_1130 h_arg_11453)) (by linarith)

theorem small_card_residue_bound (θ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) (η : Inv_100 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (hT : modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_mem_1130 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_arg_11453 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le combine_residue_families_1 (square_corner_bounds_lift θ q' y) (square_corner_bounds_lift θ q₁' η) (δ + e + Λ * int_to_lex_product ((sc.T ^ 9)⁻¹) S + neg_mul_error_bound sc 3) := by
  obtain ⟨h0, h1, hlo_101⟩ := inverse_scale_error_bounds hT
  exact family_le_mono (ResidueEquivalences.scaled_family_exception_bound θ h orbit_height h0 h1
    (ResidueCounting.filtered_residue_pair_card_bound (q := q) hT hσ h_mem_1130 h_arg_11453)) (by linarith)

theorem siegel_family_residue_shift_estimate (θ : ℝ≥0) (y : Inv_100 w (∀ α, ZMod (q α))) (η : Inv_100 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le combine_residue_families_1 y η δ) (orbit_height : dist_le_of_observable_family_close y S Λ e) (hT : modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_mem_1130 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_arg_11453 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le residue_box_pair_transform (square_corner_bounds_map_1 θ q' y) (square_corner_bounds_map_1 θ q₁' η) (δ + e + Λ * int_to_lex_product ((sc.T ^ 9)⁻¹) S + neg_mul_error_bound sc 3) := by
  obtain ⟨h0, h1, hlo_101⟩ := inverse_scale_error_bounds hT
  exact family_le_mono (ResidueEquivalences.scaled_matrix_exception_bound θ h orbit_height h0 h1
    (ResidueCounting.filtered_residue_pair_card_bound (q := q) hT hσ h_mem_1130 h_arg_11453)) (by linarith)

theorem residue_cell_comparison {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ResidueCellEstimate w sc (q α) (a α)) (ζ' : ∀ α, ResidueCellEstimate w sc (q' α) (a α)) (hζ : ∀ α, ResidueMomentBounds (ζ α))
    (hζ' : ∀ α, ResidueMomentBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α)) :
    SquareCornerBounds (square_corner_bounds_map_1 θ q' (square_corner_bounds_map θ id (Inv_100.wei_100 fun α => (ζ α).toInv_100)))
      (Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 θ) (Inv_100.wei_100 fun α => (ζ' α).toInv_100)) (neg_mul_error_bound sc 3 * √(Fintype.card σ)) :=
  ModularMeasure_1.residue_cell_comparison hθ₀ hθ hT hσ ζ ζ' hζ hζ' hq hQ h_loc_21966 _J

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
