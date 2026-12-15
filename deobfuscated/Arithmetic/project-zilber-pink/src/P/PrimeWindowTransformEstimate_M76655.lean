module

public import P.ValuationNeighborhoodLeBilinear_M43684
public import P.ResiduePairValueEstimate_M60532
import P.ResidueWeightEqSucc_M71103

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

theorem prime_window_transform_estimate {k : ℕ} (D : weighted_atlas_transform.Data_1 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_le_5931 : θ ≤ 1) (h_loc_12721 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ h_loc_7208 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.map_105 P T₀ ⊞₂ A.map_105 P h_loc_7208 = 0)
    (hF : ∀ v, A.map_105 P F₁ ⊞₂ A.map_105 P (F₂ v) = A.map_105 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : is_bounded_integral_filtration y R) (hx : ∀ v, is_bounded_integral_filtration (x v) R) {δ : ℝ} (h_loc_14963 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y R - D.exi_107.coefficient_bound_of_algebraic_independence)
    (h₂ : ∀ v, α₂ ≤ D.exi_107.matrix_action_weight (gal_200 (u v)) (x v) R) (hb : -b ≤ ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208)
    (hr : isi_100 (D.exi_107.exi_113 (0, 1)) ≤ r) (v : ZMod P) :
    valuation_neighborhood_condition P D.exi_107 v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_arg_9161
  have h_loc_22453 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_loc_8506 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_loc_22453.le
  have h_loc_5101 : κ * lo = hi := by rw [h_arg_9161]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_loc_14963
  have hr0 : 0 ≤ r := le_trans (MetricCone.matrix_norm_nonneg _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, valuation_neighborhood_condition P D.exi_107 w q ≤ κ * valuation_neighborhood_condition P D.exi_107 v' q + o' := by
    intro v'
    set p : prime_field_alg_closure P × prime_field_alg_closure P := (kronecker_mul_vec_apply_1 P v', 1) with h_arg_135
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := residue_pair_value_2 P D.exi_107 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have h_le_6175 : isi_100 H ≤ r := by
      have h_loc_11455 := theta_level_eq_1 P D.exi_107 hp hp'
      have h1 : isi_100 H ^ 2 = isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
        rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, hH, h_loc_11455]
      have ha := MetricCone.matrix_norm_nonneg H
      have hb' := MetricCone.matrix_norm_nonneg (D.exi_107.exi_113 (0, 1))
      nlinarith
    have hI := valuation_neighborhood_le_bilinear P D.exi_107 hy q hp
    have h_loc_18809 := valuation_neighborhood_add_bound P D.exi_107 (u v') (hx v') hq
    rw [hu v'] at h_loc_18809
    have hpos := residue_pair_value_estimate P D hp h_loc_7208
    have h_mem_599 := MetricCone.pairing_box_add_of_opposite H (A.map_105 P T₀) (A.map_105 P h_loc_7208)
    rw [hT, MetricCone.bilinear_form_zero_right] at h_mem_599
    have h_loc_13928 := MetricCone.pairing_box_add_of_opposite H (A.map_105 P F₁) (A.map_105 P (F₂ v'))
    rw [hF v'] at h_loc_13928
    have hy1 : |matrix_family_bilinear_form H (A.map_105 P y) - matrix_family_bilinear_form H (A.map_105 P (hi • F₁))| ≤ isi_100 H * dist (A.map_105 P y) (A.map_105 P (hi • F₁)) :=
      MetricCone.pairing_sub_profile_bound _ _ _
    have hx1 : |matrix_family_bilinear_form H (A.map_105 P (x v')) - matrix_family_bilinear_form H (A.map_105 P (lo • F₂ v'))| ≤
        isi_100 H * dist (A.map_105 P (x v')) (A.map_105 P (lo • F₂ v')) := MetricCone.pairing_sub_profile_bound _ _ _
    have hdy : dist (A.map_105 P y) (A.map_105 P (hi • F₁)) ≤ δ := le_trans (Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P _ _) h_loc_14963
    have hdx : dist (A.map_105 P (x v')) (A.map_105 P (lo • F₂ v')) ≤ δ := le_trans (Ari_102.PrimeLocalAnalysis.dist_map_to_residue_field_le P _ _) (hxd v')
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.matrix_family_bilinear_form_smul_right] at hy1
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at hdy
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.matrix_family_bilinear_form_smul_right] at hx1
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at hdx
    have hny : isi_100 H * dist (A.map_105 P y) (hi • A.map_105 P F₁) ≤ r * δ :=
      mul_le_mul h_le_6175 hdy dist_nonneg hr0
    have hnx : isi_100 H * dist (A.map_105 P (x v')) (lo • A.map_105 P (F₂ v')) ≤ r * δ :=
      mul_le_mul h_le_6175 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * matrix_family_bilinear_form H (A.map_105 P (F₂ v')) ≥ α₂ - valuation_neighborhood_condition P D.exi_107 v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * matrix_family_bilinear_form H (A.map_105 P (F₂ v')) ≥ κ * (α₂ - valuation_neighborhood_condition P D.exi_107 v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_loc_8506
      rw [← h_loc_5101]; nlinarith [this]
    have hbt : matrix_family_bilinear_form H (A.map_105 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * matrix_family_bilinear_form H (A.map_105 P F₁) ≤ (hi : ℝ) * (b - matrix_family_bilinear_form H (A.map_105 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, h_loc_18809, hy2, hny, hc', ha]
  obtain ⟨abs_sum_le_of_forall_le, -, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image Finset.univ (fun w => valuation_neighborhood_condition P D.exi_107 w q) Finset.univ_nonempty
  set m := valuation_neighborhood_condition P D.exi_107 abs_sum_le_of_forall_le q with hm
  have hm0 : 0 ≤ m := neighborhood_value_nonneg P D.exi_107 abs_sum_le_of_forall_le q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, valuation_neighborhood_condition P D.exi_107 w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => stable_subspace_of_commuting_span w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have wed_100 : valuation_neighborhood_condition P D.exi_107 v q ≤ ∑ w, valuation_neighborhood_condition P D.exi_107 w q :=
    Finset.single_le_sum (fun w _ => neighborhood_value_nonneg P D.exi_107 w q) (Finset.mem_univ v)
  have hk := key abs_sum_le_of_forall_le
  have h_le_3811 : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right h_loc_12721 hm0
  set M := max o' 0 with hM
  have h_loc_18313 : o' ≤ M := le_max_left _ _
  have first_period_eq : 0 ≤ M := le_max_right _ _
  have h_loc_736 : ((P : ℕ) : ℝ) * m * θ ≤ M := by nlinarith
  have h_loc_542 : ((P : ℕ) : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_9496 : ((P : ℕ) : ℝ) * (1 - θ) * m ≤ ((P : ℕ) : ℝ) * m := by
    nlinarith [mul_nonneg (mul_nonneg hP0 hθ.le) hm0]
  have : (1 + 1 / θ) * M = M / θ + M := by field_simp; ring
  rw [this]
  linarith

end com_125
