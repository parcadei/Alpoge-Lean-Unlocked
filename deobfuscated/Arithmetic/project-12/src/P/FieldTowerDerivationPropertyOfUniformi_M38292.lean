module

public import P.FamilyWeightNonneg_M27720
public import P.ExistsEvalGrowthLipschitz_M36315
public import P.WittLevelRepresentationBound_M08541

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

theorem uniformization_weighted_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  simpa [isi_100] using dist_translate_scaled_sum x y 0 0

theorem size_le_dist_add_size {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : isi_100 x ≤ dist x y + isi_100 y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} {L : RankPreservingEvaluation M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : Mri_100 L.S}

abbrev field_tower_derivation_property_of_uniformity (L : RankPreservingEvaluation M hM) (ν : ι → K) (z : ι → M.F) (ξ : Mri_100 L.S) : ℝ :=
  family_weight_1 fun i => dist (z i) (L.eval_bind_1 (ν i) ξ)

omit [Nonempty ι] in
theorem kernel_quadratic_upper_bound (z : ι → M.F) (ξ : Mri_100 L.S) : L.period_endomorphism_algebra ν ϑ z ξ = field_tower_derivation_property_of_uniformity L ν z ξ ^ 2 / 2 + ϑ * (L.filtration_mass ξ).toReal := by
  rw [family_weight_sq, RankPreservingEvaluation.period_endomorphism_algebra]

theorem torsion_and_mass_bounds (h : L.weighted_filtration_condition ν ϑ z ξ) (theta_pos_1 : 0 ≤ ϑ) (hz : ∀ i, isi_100 (z i) ≤ m) :
    field_tower_derivation_property_of_uniformity L ν z ξ ≤ m ∧ ϑ * (L.filtration_mass ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (matrix_norm_nonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, isi_100 (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (matrix_norm_nonneg _) (hz i) 2
  have en := h.period_algebra_le_integral_closure
  rw [kernel_quadratic_upper_bound] at en
  have dg : 0 ≤ ϑ * (L.filtration_mass ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (field_tower_derivation_property_of_uniformity L ν z ξ)]⟩

theorem local_test_index_le (h : L.weighted_filtration_condition ν ϑ z ξ) (theta_pos_1 : 0 ≤ ϑ) (hz : ∀ i, isi_100 (z i) ≤ m) : isi_100 ξ ≤ m := by
  have hm : 0 ≤ m := (matrix_norm_nonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ)) ≤ m * isi_100 ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (abs_bilinear_form_le_1 _ _).trans <| by
      rw [L.integral_test_eval_bind]
      exact mul_le_mul_of_nonneg_right (hz i) (matrix_norm_nonneg _)
  have self := h.filtration_value_eq_square
  have dg : 0 ≤ ϑ * (L.filtration_mass ξ).toReal := by positivity
  rw [RankPreservingEvaluation.weighted_filtration_value] at self
  nlinarith [matrix_norm_nonneg ξ]

theorem family_weight_bound_of_mass_estimate (hν : IntegralZeroSetBounds ν π) (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R) (hζ : filtration_level_condition ζ R) (h₁ : L.filtration_mass ξ ≠ ∞)
    (h₂ : L.filtration_mass ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.filtration_mass ξ).toReal + (L.filtration_mass ζ).toReal))) ≤ ε ^ 2) :
    family_weight_1 (fun i => dist (L.eval_bind_1 (ν i) (ξ ⊞₂ ζ)) (L.eval_bind_1 (ν i) ξ ⊞₂ L.eval_bind_1 (ν i) ζ)) ≤ ε := by
  refine family_weight_le_of_mean_sq_le hε₀ ((Finset.expect_le_expect fun i _ => L.pairing_error_sum (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.mean_pairing_error_bound hν hR hξ hζ h₁ h₂]

theorem filtration_mass_add_le_1 (hξ : filtration_level_condition ξ R) (hζ : filtration_level_condition ζ R) (h₁ : L.filtration_mass ξ ≠ ∞) (h₂ : L.filtration_mass ζ ≠ ∞) :
    L.filtration_mass (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.filtration_mass (ξ ⊞₂ ζ)).toReal ≤ (L.filtration_mass ξ).toReal + (L.filtration_mass ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.filtration_mass_add_le hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.filtration_mass_add_le hξ hζ)

theorem exists_field_extension_of_integral {x : ι → M.F} {χ h_loc_13854 : Mri_100 L.S} {β : ℝ} (hν : IntegralZeroSetBounds ν π) (theta_pos_1 : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, isi_100 (z i) ≤ m) (hχ : filtration_level_condition χ R) (fin : L.filtration_mass χ ≠ ∞) (hx : ∀ i, dist (x i) (L.eval_bind_1 (ν i) χ) ≤ β)
    (h₀ : L.weighted_filtration_condition ν ϑ z h_loc_13854) (h_loc_7967 : filtration_level_condition h_loc_13854 R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.filtration_mass χ).toReal + (L.filtration_mass h_loc_13854).toReal))) ≤ ε ^ 2) :
    L.period_endomorphism_algebra ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ h_loc_13854) ≤
      L.period_endomorphism_algebra ν ϑ z h_loc_13854 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.filtration_mass χ).toReal := by
  have exi_200 : field_tower_derivation_property_of_uniformity L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ h_loc_13854) ≤ field_tower_derivation_property_of_uniformity L ν z h_loc_13854 + (β + ε) := by
    refine (family_weight_le_of_pointwise_error hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (family_weight_bound_of_mass_estimate hν hR hχ h_loc_7967 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.eval_bind_1 (ν i) (χ ⊞₂ h_loc_13854)) (L.eval_bind_1 (ν i) χ ⊞₂ L.eval_bind_1 (ν i) h_loc_13854),
      dist_translate_scaled_sum (x i) (z i) (L.eval_bind_1 (ν i) χ) (L.eval_bind_1 (ν i) h_loc_13854), hx i]
  have sq := pow_le_pow_left₀ (family_weight_nonneg _) exi_200 2
  have cross := mul_le_mul_of_nonneg_right (torsion_and_mass_bounds h₀ theta_pos_1 hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (filtration_mass_add_le_1 hχ h_loc_7967 fin h₀.1).2 theta_pos_1
  rw [kernel_quadratic_upper_bound, kernel_quadratic_upper_bound]
  linarith

theorem filtration_mass_local_test_bound {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ h_loc_13854 : Mri_100 L.S} {β : ℝ} (hν : IntegralZeroSetBounds ν π) (hR : 0 ≤ R)
    (hχ : filtration_level_condition χ R) (fin : L.filtration_mass χ ≠ ∞) (h_loc_7967 : filtration_level_condition h_loc_13854 R) (h_loc_2772 : L.filtration_mass h_loc_13854 ≠ ∞) (hm : isi_100 h_loc_13854 ≤ m)
    (hx : ∀ i, dist (L.eval_bind_1 (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.eval_bind_1 c₀ χ) x₀ ≤ β)
    (ske_100 : ∀ i, matrix_family_bilinear_form (L.eval_bind_1 (ν i) h_loc_13854) (x i) = 0) (h_arg_12531 : matrix_family_bilinear_form (L.eval_bind_1 c₀ h_loc_13854) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.filtration_mass χ).toReal + (L.filtration_mass h_loc_13854).toReal))) ≤ ε ^ 2) :
    dist (L.eval_bind_1 c₀ (χ ⊞₂ h_loc_13854)) (L.eval_bind_1 c₀ χ ⊞₂ L.eval_bind_1 c₀ h_loc_13854) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.eval_bind_1 c χ) y ≤ β → matrix_family_bilinear_form (L.eval_bind_1 c h_loc_13854) y = 0 →
      |matrix_family_bilinear_form (L.eval_bind_1 c χ) (L.eval_bind_1 c h_loc_13854)| ≤ m * β := fun c y hy h0 => by
    have := pairing_sub_profile_bound (L.eval_bind_1 c h_loc_13854) (L.eval_bind_1 c χ) y
    rw [h0, sub_zero, matrix_family_pairing_comm, L.integral_test_eval_bind] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((matrix_norm_nonneg _).trans hm))
  have drop := L.mean_pairing_error_bound hν hR hχ h_loc_7967 fin h_loc_2772
  have low : -(m * β) - matrix_family_bilinear_form χ h_loc_13854 ≤ 𝔼 i, (matrix_family_bilinear_form (L.eval_bind_1 (ν i) χ) (L.eval_bind_1 (ν i) h_loc_13854) - matrix_family_bilinear_form χ h_loc_13854) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (ske_100 i))).1]
  linarith [L.pairing_error_sum c₀ χ h_loc_13854, (abs_le.1 (small _ _ hx₀ h_arg_12531)).2]

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
