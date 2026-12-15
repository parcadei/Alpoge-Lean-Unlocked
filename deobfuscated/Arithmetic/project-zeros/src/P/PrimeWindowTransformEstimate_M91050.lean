module
public import P.ValuationSumLeBilinearForm_M97849
public import P.MatrixActionWeightLe_M45595
public import P.ResiduePairValueEstimate_M17405
import P.ResidueMapPreservesInvariants_M93060
import P.MapToResidueFieldSmul_M56492

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)


theorem residue_map_add_relation {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v => ι (u v)) {T₀ h_loc_7208 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.map_105 T₀ ⊞₂ Z.map_105 h_loc_7208 = 0) (hF : ∀ v, Z.map_105 F₁ ⊞₂ Z.map_105 (F₂ v) = Z.map_105 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : is_bounded_integral_filtration y n) (hx : ∀ v, is_bounded_integral_filtration (x v) n) {δ : ℝ}
    (h_loc_14963 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y n - D.exi_107.coefficient_bound_of_algebraic_independence)
    (h₂ : ∀ v, α₂ ≤ D.exi_107.matrix_action_weight (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208)
    (hr : isi_100 (D.exi_107.exi_113 (0, 1)) ≤ r) (v' : V) :
    ∑ v, Z.valuation_neighborhood_condition D.exi_107 (ι (u v) : OnePoint (prime_field_alg_closure P)) q ≤
      (hi / lo : ℝ) * Z.valuation_neighborhood_condition D.exi_107 (ι (u v') : OnePoint (prime_field_alg_closure P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_arg_9161
  have h_loc_22453 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_loc_8506 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_loc_22453.le
  have h_loc_5101 : κ * lo = hi := by rw [h_arg_9161]; field_simp
  have hr0 : 0 ≤ r := le_trans (MetricCone.matrix_norm_nonneg _) hr
  set definable_exists_coordinates : OnePoint (prime_field_alg_closure P) := (ι (u v') : OnePoint (prime_field_alg_closure P)) with hxv
  set p : prime_field_alg_closure P × prime_field_alg_closure P := matrix_coordinate_pair (projective_point_matrix definable_exists_coordinates) with h_arg_135
  have hp : p ≠ 0 := by
    intro h0
    have h2 : p.2 = 1 := rfl
    rw [h0] at h2
    exact zero_ne_one h2
  set H := Z.residue_pair_value_2 D.exi_107 p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have h_le_6175 : isi_100 H ≤ r := by
    have h_loc_11455 := Z.theta_level_eq_1 D.exi_107 hp hp'
    have h1 : isi_100 H ^ 2 = isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
      rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, hH, h_loc_11455]
    have ha := MetricCone.matrix_norm_nonneg H
    have hb' := MetricCone.matrix_norm_nonneg (D.exi_107.exi_113 (0, 1))
    nlinarith
  have hV : OnePoint.infty ∉ Finset.univ.image fun v => (ι (u v) : OnePoint (prime_field_alg_closure P)) := by
    simp [Finset.mem_image]
  have hI := Z.bounded_filtration_decomposition D.exi_107 hy (Finset.univ.image fun v => (ι (u v) : OnePoint (prime_field_alg_closure P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab => hu (OnePoint.coe_injective hab)), MetricCone.matrix_family_pairing_comm] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = projective_point_matrix definable_exists_coordinates := by
    rw [show projective_point_matrix definable_exists_coordinates = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h_loc_18809 := Z.matrix_action_weight_le_1 D.exi_107 hg hgx (hx v') hq
  rw [MetricCone.matrix_family_pairing_comm, ← h_arg_135, ← hH] at h_loc_18809
  have hpos := Z.residue_pair_value_estimate D hp h_loc_7208
  rw [← hH] at hI hpos
  have h_mem_599 := MetricCone.pairing_box_add_of_opposite H (Z.map_105 T₀) (Z.map_105 h_loc_7208)
  rw [hT, MetricCone.bilinear_form_zero_right] at h_mem_599
  have h_loc_13928 := MetricCone.pairing_box_add_of_opposite H (Z.map_105 F₁) (Z.map_105 (F₂ v'))
  rw [hF v'] at h_loc_13928
  have hy1 : |matrix_family_bilinear_form H (Z.map_105 y) - matrix_family_bilinear_form H (Z.map_105 (hi • F₁))| ≤ isi_100 H * dist (Z.map_105 y) (Z.map_105 (hi • F₁)) :=
    MetricCone.pairing_sub_profile_bound _ _ _
  have hx1 : |matrix_family_bilinear_form H (Z.map_105 (x v')) - matrix_family_bilinear_form H (Z.map_105 (lo • F₂ v'))| ≤
      isi_100 H * dist (Z.map_105 (x v')) (Z.map_105 (lo • F₂ v')) := MetricCone.pairing_sub_profile_bound _ _ _
  have hdy : dist (Z.map_105 y) (Z.map_105 (hi • F₁)) ≤ δ := le_trans (Z.dist_residue_map_le_1 _ _) h_loc_14963
  have hdx : dist (Z.map_105 (x v')) (Z.map_105 (lo • F₂ v')) ≤ δ := le_trans (Z.dist_residue_map_le_1 _ _) (hxd v')
  rw [Z.map_to_residue_field_smul_2, MetricCone.matrix_family_bilinear_form_smul_right] at hy1
  rw [Z.map_to_residue_field_smul_2] at hdy
  rw [Z.map_to_residue_field_smul_2, MetricCone.matrix_family_bilinear_form_smul_right] at hx1
  rw [Z.map_to_residue_field_smul_2] at hdx
  have hny : isi_100 H * dist (Z.map_105 y) (hi • Z.map_105 F₁) ≤ r * δ :=
    mul_le_mul h_le_6175 hdy dist_nonneg hr0
  have hnx : isi_100 H * dist (Z.map_105 (x v')) (lo • Z.map_105 (F₂ v')) ≤ r * δ :=
    mul_le_mul h_le_6175 hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * matrix_family_bilinear_form H (Z.map_105 (F₂ v')) ≥ α₂ - Z.valuation_neighborhood_condition D.exi_107 definable_exists_coordinates q - r * δ := by
    have := h₂ v'; linarith
  have hc' : (hi : ℝ) * matrix_family_bilinear_form H (Z.map_105 (F₂ v')) ≥ κ * (α₂ - Z.valuation_neighborhood_condition D.exi_107 definable_exists_coordinates q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc h_loc_8506
    rw [← h_loc_5101]; nlinarith [this]
  have hbt : matrix_family_bilinear_form H (Z.map_105 T₀) ≤ b := by linarith
  have ha : (hi : ℝ) * matrix_family_bilinear_form H (Z.map_105 F₁) ≤ (hi : ℝ) * (b - matrix_family_bilinear_form H (Z.map_105 (F₂ v'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, h_loc_18809, hy2, hny, hc', ha]

theorem sum_le_of_pointwise_average {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ : ℝ} (hθ : 0 < θ) (h_le_5931 : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (hlo_102 : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨abs_sum_le_of_forall_le, -, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f abs_sum_le_of_forall_le with hm
  have hm0 : 0 ≤ m := hf abs_sum_le_of_forall_le
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => stable_subspace_of_commuting_span w hw
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hk := hlo_102 abs_sum_le_of_forall_le
  have h_le_3811 : κ * m ≤ (Fintype.card V : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have h_loc_18313 : o ≤ M := le_max_left _ _
  have first_period_eq : 0 ≤ M := le_max_right _ _
  have h_loc_736 : (Fintype.card V : ℝ) * m * θ ≤ M := by nlinarith
  have h_loc_542 : (Fintype.card V : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have h1 : (1 / θ) * M = M / θ := by ring
  rw [h1]
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right h_loc_542 (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by field_simp; ring
  have abv_100 : (Fintype.card V : ℝ) * (1 - θ) * m = (Fintype.card V : ℝ) * m * (1 - θ) := by ring
  rw [← hm] at hk
  linarith

theorem prime_window_transform_estimate {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_le_5931 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v => ι (u v))
    (h_loc_12721 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ h_loc_7208 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.map_105 T₀ ⊞₂ Z.map_105 h_loc_7208 = 0) (hF : ∀ v, Z.map_105 F₁ ⊞₂ Z.map_105 (F₂ v) = Z.map_105 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : is_bounded_integral_filtration y n) (hx : ∀ v, is_bounded_integral_filtration (x v) n) {δ : ℝ}
    (h_loc_14963 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y n - D.exi_107.coefficient_bound_of_algebraic_independence)
    (h₂ : ∀ v, α₂ ≤ D.exi_107.matrix_action_weight (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208)
    (hr : isi_100 (D.exi_107.exi_113 (0, 1)) ≤ r) (v : V) :
    Z.valuation_neighborhood_condition D.exi_107 (ι (u v) : OnePoint (prime_field_alg_closure P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := sum_le_of_pointwise_average (fun w => Z.valuation_neighborhood_condition D.exi_107 (ι (u w) : OnePoint (prime_field_alg_closure P)) q)
    (fun w => Z.neighborhood_value_nonneg D.exi_107 _ q) hθ h_le_5931 h_loc_12721
    (Z.residue_map_add_relation D hlo u hu F₂ hT hF hq x hy hx h_loc_14963 hxd h₁ h₂ hb hr)
  have wed_100 : Z.valuation_neighborhood_condition D.exi_107 (ι (u v) : OnePoint (prime_field_alg_closure P)) q ≤ ∑ w, Z.valuation_neighborhood_condition D.exi_107 (ι (u w) : OnePoint (prime_field_alg_closure P)) q :=
    Finset.single_le_sum (f := fun w => Z.valuation_neighborhood_condition D.exi_107 (ι (u w) : OnePoint (prime_field_alg_closure P)) q)
      (fun w _ => Z.neighborhood_value_nonneg D.exi_107 _ q) (Finset.mem_univ v)
  have first_period_eq := le_max_right ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0
  nlinarith

theorem weighted_transform_injective_bound {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ}
    (hθ : 0 < θ) (h_le_5931 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O)
    (hu : Function.Injective fun v => ι (u v)) (h_loc_12721 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ))
    {T₀ h_loc_7208 F₁ : M.F} (F₂ : V → M.F) (hT : Z.map_105 T₀ ⊞₂ Z.map_105 h_loc_7208 = 0)
    (hF : ∀ v, Z.map_105 F₁ ⊞₂ Z.map_105 (F₂ v) = Z.map_105 T₀) {n q : ℕ} (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F)
    (hy : is_bounded_integral_filtration y n) (hx : ∀ v, is_bounded_integral_filtration (x v) n) {δ : ℝ} (h_loc_14963 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.exi_107.matrix_action_weight (projective_point_matrix OnePoint.infty) y n - D.exi_107.coefficient_bound_of_algebraic_independence)
    (h₂ : ∀ v, α₂ ≤ D.exi_107.matrix_action_weight (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, matrix_family_bilinear_form (D.z w) h_loc_7208)
    (hr : isi_100 (D.exi_107.exi_113 (0, 1)) ≤ r) :
    ∑ v, Z.valuation_neighborhood_condition D.exi_107 (ι (u v) : OnePoint (prime_field_alg_closure P)) q ≤
      (1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  exact sum_le_of_pointwise_average (fun w => Z.valuation_neighborhood_condition D.exi_107 (ι (u w) : OnePoint (prime_field_alg_closure P)) q)
    (fun w => Z.neighborhood_value_nonneg D.exi_107 _ q) hθ h_le_5931 h_loc_12721
    (Z.residue_map_add_relation D hlo u hu F₂ hT hF hq x hy hx h_loc_14963 hxd h₁ h₂ hb hr)

end GradedCoefficientSystem

end com_125.Field
