module

public import P.LogPlaceWeightNonneg_M71561
public import P.ExistsNearbyHeightBound_M28133
import P.ExistsMaximalIdealOfValuation_M27479
import P.DistNormalizeLeOfZero_M88122
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.MatrixFamilyPairingComm_M10674
import P.ExistsGroupFactorization_M78171

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisOrbits

variable {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt}

theorem wt_nonneg (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) : 0 ≤ h.log_place_weight p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem threshold_nonneg (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) : 0 ≤ exists_aeval_compatible_specialization S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (wt_nonneg h p) (S p).exp_succ_sub_exp_nonneg

theorem lie_decomposition_invariant {S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p} (ν : ResidueModelSection S) (y : h.W.M.F) : ν.LieDirectSumDecomposition y.exists_maximal_ideal_of_valuation = ν.LieDirectSumDecomposition y := by
  have h_loc_19600 : h.height_1 y.exists_maximal_ideal_of_valuation = h.height_1 y := ArithmeticMeasure_6.height_scalar_action_1 h.toExt (-y.mul_volume_ball_le_lintegral_of_circle_average) y
  have hs : ∑ p ∈ ν.supp, h.log_place_weight p * ((S p).off y.exists_maximal_ideal_of_valuation + (S p).b y.exists_maximal_ideal_of_valuation (ν.n p)) =
      ∑ p ∈ ν.supp, h.log_place_weight p * ((S p).off y + (S p).b y (ν.n p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have e := (S p).exists_alg_closed_valuation_extension.bound_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y (ν.n p)
    rw [one_smul, NNReal.coe_one, one_mul] at e
    have e' : (S p).b y.exists_maximal_ideal_of_valuation (ν.n p) = (S p).b y (ν.n p) := e
    rw [← (S p).exceptional_integer_eq_at_maximal_ideal y, e']
  simp only [ResidueModelSection.LieDirectSumDecomposition]
  rw [h_loc_19600, hs]

theorem finite_place_sum_sub_weight {S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p} (ν : ResidueModelSection S) (y : h.W.M.F) :
    ν.LieDirectSumDecomposition y = finite_place_sum S ν.supp y - ∑ p ∈ ν.supp, h.log_place_weight p * (S p).b y (ν.n p) := by
  simp only [ResidueModelSection.LieDirectSumDecomposition, finite_place_sum, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
theorem residue_section_comparison {S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p} (ν h_arg_3125 : ResidueModelSection S) {cn cartier_operator_of_perfect_field : Finset (PadicComplexValuation L)} (hd : Disjoint cn cartier_operator_of_perfect_field)
    (hQ : h_arg_3125.supp = cn ∪ cartier_operator_of_perfect_field) (h_loc_4405 : ∀ p ∈ cartier_operator_of_perfect_field, h_arg_3125.n p = ν.n p) (uniform_point_valuation_bound : ∀ p ∈ cn, h_arg_3125.n p = ProjectiveKobayashiChain.o)
    (y : h.W.M.F) : h_arg_3125.LieDirectSumDecomposition y = finite_place_sum S (cn ∪ cartier_operator_of_perfect_field) y - ∑ p ∈ cartier_operator_of_perfect_field, h.log_place_weight p * (S p).b y (ν.n p) := by
  rw [finite_place_sum_sub_weight h_arg_3125 y, hQ, Finset.sum_union hd]
  have e1 : ∑ p ∈ cn, h.log_place_weight p * (S p).b y (h_arg_3125.n p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [uniform_point_valuation_bound p hp, show (S p).b y ProjectiveKobayashiChain.o = 0 from (S p).exists_alg_closed_valuation_extension.base_value_eq_zero y, mul_zero]
  have e2 : ∑ p ∈ cartier_operator_of_perfect_field, h.log_place_weight p * (S p).b y (h_arg_3125.n p) = ∑ p ∈ cartier_operator_of_perfect_field, h.log_place_weight p * (S p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by rw [h_loc_4405 p hp]
  rw [e1, e2, zero_add]

theorem finite_place_sum_le_2 (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) {y : h.W.M.F} {R B δ₀ : ℝ}
    (hy : h.IsRat y R B) (hp : isi_100 (exi_148 y) ≤ δ₀) : finite_place_sum S s y ≤ B + δ₀ * exists_aeval_compatible_specialization S s := by
  have key : ∀ p ∈ s, -(h.log_place_weight p * (S p).off y) ≤ h.log_place_weight p * (δ₀ * (S p).len) := by
    intro p _
    have e := (S p).regular_of_not_mem_branch_range y hy.mean
    have e2 : isi_100 (exi_148 y) * (S p).len ≤ δ₀ * (S p).len := mul_le_mul_of_nonneg_right hp (S p).exp_succ_sub_exp_nonneg
    have spe_100 : -(S p).off y ≤ δ₀ * (S p).len := by linarith
    calc -(h.log_place_weight p * (S p).off y) = h.log_place_weight p * (-(S p).off y) := by ring
      _ ≤ h.log_place_weight p * (δ₀ * (S p).len) := mul_le_mul_of_nonneg_left spe_100 (wt_nonneg h p)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have ht : δ₀ * exists_aeval_compatible_specialization S s = ∑ p ∈ s, h.log_place_weight p * (δ₀ * (S p).len) := by
    unfold exists_aeval_compatible_specialization
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold finite_place_sum
  linarith [hy.ht]

theorem log_growth_le_six_mul_log_sq {R R' δ₀ A : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_le_6587 : 20 * δ₀ ≤ 1) (hA : 1 ≤ A) (hR1 : 1 ≤ R')
    (hR' : R' ≤ 3 * R) :
    R' * Real.log (2 * R' / (δ₀ / A)) ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
  have hRA : 1 ≤ R * A := by nlinarith
  have hX : 20 ≤ R * A / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have h_lt_565 : 0 < R * A / δ₀ := by linarith
  have e : 2 * R' / (δ₀ / A) = 2 * R' * A / δ₀ := by
    field_simp
  have h1 : 2 * R' / (δ₀ / A) ≤ 6 * (R * A / δ₀) := by
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₀.le
  have has_independent_restrictions : 1 ≤ 2 * R' / (δ₀ / A) := by
    rw [e, le_div_iff₀ hδ₀]
    nlinarith
  have hpos : 0 < 2 * R' / (δ₀ / A) := by linarith
  have h_loc_12726 : Real.log (2 * R' / (δ₀ / A)) ≤ Real.log 6 + Real.log (R * A / δ₀) := by
    rw [← Real.log_mul (by norm_num) h_lt_565.ne']
    exact Real.log_le_log hpos h1
  have h_loc_3459 : Real.log 6 ≤ Real.log (R * A / δ₀) := Real.log_le_log (by norm_num) (by linarith)
  have h_le_3053 : 1 ≤ Real.log (R * A / δ₀) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R * A / δ₀) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hle_124 : 0 ≤ Real.log (2 * R' / (δ₀ / A)) := Real.log_nonneg has_independent_restrictions
  calc R' * Real.log (2 * R' / (δ₀ / A)) ≤ (3 * R) * (2 * Real.log (R * A / δ₀)) :=
        mul_le_mul hR' (by linarith) hle_124 (by linarith)
    _ = 6 * (R * Real.log (R * A / δ₀)) := by ring
    _ ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
        have hq : Real.log (R * A / δ₀) ≤ Real.log (R * A / δ₀) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ R)
        linarith

theorem sum_log_sq_le_scaled_log_sq {R R₂ δ₀ Θ W : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_le_6587 : 20 * δ₀ ≤ 1) (hΘ : 0 ≤ Θ)
    (hW : 0 ≤ W) (hR1 : 1 ≤ R₂) (hR₂ : R₂ ≤ 6 * R) :
    R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by
  have hpos : 0 < 2 * R₂ * (1 + Θ) := by positivity
  have hle : 2 * R₂ * (1 + Θ) ≤ R * (1 + Θ + W) / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    calc 2 * R₂ * (1 + Θ) * δ₀ = R₂ * ((1 + Θ) * (2 * δ₀)) := by ring
      _ ≤ (6 * R) * ((1 + Θ) * (2 * δ₀)) := mul_le_mul_of_nonneg_right hR₂ (by positivity)
      _ = R * (1 + Θ) * (12 * δ₀) := by ring
      _ ≤ R * (1 + Θ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R * (1 + Θ + W) := by nlinarith
  have hle_124 : 0 ≤ Real.log (2 * R₂ * (1 + Θ)) := Real.log_nonneg (by nlinarith)
  have h_le_6259 : Real.log (2 * R₂ * (1 + Θ)) ≤ Real.log (R * (1 + Θ + W) / δ₀) := Real.log_le_log hpos hle
  have hsq : Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ Real.log (R * (1 + Θ + W) / δ₀) ^ 2 := by nlinarith
  calc R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ (6 * R) * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 :=
        mul_le_mul hR₂ hsq (sq_nonneg _) (by linarith)
    _ = 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by ring

end GaloisOrbits

open Classical in
theorem EquivariantResidueModel.exists_radial_contraction_constant : ∃ C : ℝ, 0 < C ∧ ∀ (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ), EquivariantRadialContraction h extension_set_of_finset m0 →
    ∀ (c : LocallyPermutationInducedMap h.toExt) (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (ν h_arg_3125 : ResidueModelSection S) (cn cartier_operator_of_perfect_field : Finset (PadicComplexValuation L)),
    Disjoint cn cartier_operator_of_perfect_field → ν.supp = cn ∪ cartier_operator_of_perfect_field → h_arg_3125.supp = cn ∪ cartier_operator_of_perfect_field → (∀ p ∈ cartier_operator_of_perfect_field, h_arg_3125.n p = ν.n p) →
    (∀ p ∈ cn, h_arg_3125.n p = ProjectiveKobayashiChain.o) →
    ∀ (yp shi_101 y₂ : h.W.M.F) (R B₁ B₂ B₃ δ₀ W : ℝ), 1 ≤ R → h.IsRat yp R B₁ → h.IsRat shi_101 R B₂ →
    h.IsRat y₂ R B₃ → isi_100 (exi_148 yp) ≤ δ₀ → isi_100 (exi_148 shi_101) ≤ δ₀ → isi_100 (exi_148 y₂) ≤ δ₀ → 0 < δ₀ →
    20 * δ₀ * (1 + exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field)) ≤ 1 → 0 ≤ W →
    ∑ p ∈ cn ∪ cartier_operator_of_perfect_field, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o ≤ W →
    ∃ p₁ p₂ : h.W.M.F, p₁.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ p₂.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      dist p₁ (yp ⊞₂ shi_101) ≤ 8 * (δ₀ / (1 + exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field) + W)) ∧
      dist p₂ (p₁ ⊞₂ y₂) ≤ 8 * (δ₀ / (1 + exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field) + W)) ∧
      ν.LieDirectSumDecomposition p₁ ≤ B₁ + B₂ - ∑ p ∈ cn ∪ cartier_operator_of_perfect_field, h.log_place_weight p * ((S p).b yp (ν.n p) + (S p).b shi_101 (ν.n p)) +
          (C * extension_set_of_finset * R * Real.log (R * (1 + exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field) + W) / δ₀) ^ 2 + 10) ∧
      h_arg_3125.LieDirectSumDecomposition p₁ = ν.LieDirectSumDecomposition p₁ + ∑ p ∈ cn, h.log_place_weight p * (S p).b p₁ (ν.n p) ∧
      -(C * extension_set_of_finset * R * Real.log (R * (1 + exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field) + W) / δ₀) ^ 2 + 10) ≤
        h_arg_3125.LieDirectSumDecomposition p₁ + B₃ - ∑ p ∈ cartier_operator_of_perfect_field, h.log_place_weight p * (S p).b y₂ (ν.n p) +
          ∑ p ∈ cartier_operator_of_perfect_field, h.log_place_weight p * (S p).b p₂ (ν.n p) := by
  obtain ⟨polynomial_index_type_3, hCF, h_loc_441⟩ := EquivariantResidueModel.exists_uniform_rational_height_bound (L := L)
  refine ⟨6 * polynomial_index_type_3 + 12, by positivity, ?_⟩
  intro h extension_set_of_finset m0 hL c S ν h_arg_3125 cn cartier_operator_of_perfect_field hdisj h_le_951 h_le_313 h_loc_4405 uniform_point_valuation_bound yp shi_101 y₂ R B₁ B₂ B₃ δ₀ W hR hyp hyA hy₂ hpp h_mem_2162 hp2
    hδ₀ h_loc_18716 hW h_loc_13235
  have hm := ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt
  have extension_size_le : 0 ≤ extension_set_of_finset := by linarith [hL.hundred]
  have hΘ : 0 ≤ exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field) := GaloisOrbits.threshold_nonneg S _
  obtain ⟨Θ, h_arg_925⟩ : ∃ Θ, Θ = exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field) := ⟨_, rfl⟩
  rw [← h_arg_925] at h_loc_18716 hΘ ⊢
  have hA : 1 ≤ 1 + Θ + W := by linarith
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ, δ = δ₀ / (1 + Θ + W) := ⟨_, rfl⟩
  rw [← h_arg_13908]
  have h_lt_109 : 0 < δ := by rw [h_arg_13908]; exact div_pos hδ₀ (by linarith)
  have h_loc_2592 : δ * (1 + Θ + W) = δ₀ := by rw [h_arg_13908]; exact div_mul_cancel₀ δ₀ (by linarith)
  have h_le_5794 : δ ≤ δ₀ := by rw [h_arg_13908]; exact div_le_self hδ₀.le hA
  have h_le_6587 : 20 * δ₀ ≤ 1 := by nlinarith
  have h_le_6681 : δ₀ * Θ ≤ 1 / 20 := by nlinarith
  have h4 : ∀ x : ℝ, x ≤ W → 4 * δ * (Θ + x) ≤ 4 * δ₀ := by
    intro x hx
    nlinarith [mul_le_mul_of_nonneg_left hx h_lt_109.le]
  have hℓ : 0 ≤ extension_set_of_finset * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by positivity
  have h_le_4752 : 0 ≤ polynomial_index_type_3 * (extension_set_of_finset * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2)) := by positivity
  obtain ⟨distinguished_group_element, estimate_of_bounded_index, scaled_different_family, -, ad, am, ap, coordinate_matrix⟩ := EquivariantResidueModel.exists_nearby_height_bound S hyp h_lt_109
  obtain ⟨yb, bind_map_algebra_map, bM, -, norm_sq_mul_pow_le_sum_of_squares, bounded_rename_monomial_mul_var, bp, hecke_transform⟩ := EquivariantResidueModel.exists_nearby_height_bound S hyA h_lt_109
  have h_loc_9881 := EquivariantResidueModel.section_radius_estimate ν hL.box h_lt_109 (by linarith only [hR, h_lt_109] : δ ≤ R + 2 * δ) estimate_of_bounded_index bind_map_algebra_map scaled_different_family bM
  have exists_denominator_intersection : |(distinguished_group_element ⊞₂ yb).mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * δ := by
    have am' := abs_le.1 am
    have h_loc_13795 := abs_le.1 bounded_rename_monomial_mul_var
    rw [Mri_100.filtration_sum_projection]
    exact abs_le.2 ⟨by linarith only [am'.1, h_loc_13795.1], by linarith only [am'.2, h_loc_13795.2]⟩
  have bounded_automorphy_joint_value : dist (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation (distinguished_group_element ⊞₂ yb) = |(distinguished_group_element ⊞₂ yb).mul_volume_ball_le_lintegral_of_circle_average| := polynomial_point_condition.dist_normalized_eq_abs_shift hm _
  have d1 : dist (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation (yp ⊞₂ shi_101) ≤ 8 * δ := by
    have t1 := dist_triangle (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation (distinguished_group_element ⊞₂ yb) (yp ⊞₂ shi_101)
    have t2 := dist_translate_scaled_sum distinguished_group_element yb yp shi_101
    linarith only [t1, t2, bounded_automorphy_joint_value, exists_denominator_intersection, ad, norm_sq_mul_pow_le_sum_of_squares]
  have h_loc_19238 := GaloisOrbits.lie_decomposition_invariant ν (distinguished_group_element ⊞₂ yb)
  have h_loc_20983 := coordinate_matrix ν
  have h_loc_2243 := hecke_transform ν
  rw [h_le_951, ← h_arg_925] at h_loc_20983 h_loc_2243
  have h_loc_18962 := GaloisOrbits.finite_place_sum_sub_weight ν yp
  have h_loc_13672 := GaloisOrbits.finite_place_sum_sub_weight ν shi_101
  rw [h_le_951] at h_loc_18962 h_loc_13672
  have Hyp := GaloisOrbits.finite_place_sum_le_2 S (cn ∪ cartier_operator_of_perfect_field) hyp hpp
  have h_loc_11627 := GaloisOrbits.finite_place_sum_le_2 S (cn ∪ cartier_operator_of_perfect_field) hyA h_mem_2162
  rw [← h_arg_925] at Hyp h_loc_11627
  have hsplit : ∑ p ∈ cn ∪ cartier_operator_of_perfect_field, h.log_place_weight p * ((S p).b yp (ν.n p) + (S p).b shi_101 (ν.n p)) =
      ∑ p ∈ cn ∪ cartier_operator_of_perfect_field, h.log_place_weight p * (S p).b yp (ν.n p) + ∑ p ∈ cn ∪ cartier_operator_of_perfect_field, h.log_place_weight p * (S p).b shi_101 (ν.n p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
  have number_field_polynomial_4 := GaloisOrbits.log_growth_le_six_mul_log_sq (R' := R + 2 * δ) hR hδ₀ h_le_6587 hA (by linarith only [hR, h_lt_109])
    (by linarith only [hR, h_le_5794, h_le_6587])
  rw [← h_arg_13908] at number_field_polynomial_4
  have h_loc_3845 := mul_le_mul_of_nonneg_left number_field_polynomial_4 extension_size_le
  have exists_nonzero_coordinate_determinant : ν.LieDirectSumDecomposition (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation ≤ B₁ + B₂ -
      ∑ p ∈ cn ∪ cartier_operator_of_perfect_field, h.log_place_weight p * ((S p).b yp (ν.n p) + (S p).b shi_101 (ν.n p)) +
        ((6 * polynomial_index_type_3 + 12) * extension_set_of_finset * R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 + 10) := by
    have t := h4 _ h_loc_13235
    linarith only [h_loc_19238, h_loc_9881, h_loc_20983, h_loc_2243, t, h_loc_18962, h_loc_13672, Hyp, h_loc_11627, hsplit, h_loc_3845, h_le_6681, h_le_6587, hℓ, h_le_4752]
  have r1 : h.IsRat (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation (2 * R + 8 * δ) (h.height_1 (distinguished_group_element ⊞₂ yb)) :=
    ArithmeticMeasure_6.mono (ArithmeticMeasure_6.exists_maximal_ideal_of_valuation (ArithmeticMeasure_6.estimate_add_pairing_le h.toExt estimate_of_bounded_index bind_map_algebra_map) (filtration_level_condition.box ⟨scaled_different_family.2.1, scaled_different_family.2.2⟩ ⟨bM.2.1, bM.2.2⟩))
      (by linarith only [exists_denominator_intersection]) le_rfl
  have r2 : h.IsRat y₂ (2 * R + 8 * δ) B₃ := ArithmeticMeasure_6.mono hy₂ (by linarith only [hR, h_lt_109]) le_rfl
  obtain ⟨q, h_loc_8556, mul_le_pow_add_of_le_pow_3, -, period_lattice_transform, map_mod_principal, qp, h_loc_24982⟩ := EquivariantResidueModel.exists_nearby_height_bound S r1 h_lt_109
  obtain ⟨z, irreducibility_scalar, blo_106, -, conjugate_matrix_action_bound, finite_type_countable_fibre_relations, zp, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport⟩ := EquivariantResidueModel.exists_nearby_height_bound S r2 h_lt_109
  have h_loc_9942 := EquivariantResidueModel.section_radius_estimate h_arg_3125 hL.box h_lt_109 (by linarith only [hR, h_lt_109] : δ ≤ 2 * R + 8 * δ + 2 * δ) h_loc_8556 irreducibility_scalar mul_le_pow_add_of_le_pow_3 blo_106
  have h_le_635 : |(q ⊞₂ z).mul_volume_ball_le_lintegral_of_circle_average| ≤ 4 * δ := by
    have coordinate_lift_mul_vec_comm := abs_le.1 map_mod_principal
    have exists_finite_polynomial_family := abs_le.1 finite_type_countable_fibre_relations
    rw [Mri_100.filtration_sum_projection]
    exact abs_le.2 ⟨by linarith only [coordinate_lift_mul_vec_comm.1, exists_finite_polynomial_family.1], by linarith only [coordinate_lift_mul_vec_comm.2, exists_finite_polynomial_family.2]⟩
  have joint_value_automorphy : dist (q ⊞₂ z).exists_maximal_ideal_of_valuation (q ⊞₂ z) = |(q ⊞₂ z).mul_volume_ball_le_lintegral_of_circle_average| := polynomial_point_condition.dist_normalized_eq_abs_shift hm _
  have d2 : dist (q ⊞₂ z).exists_maximal_ideal_of_valuation ((distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation ⊞₂ y₂) ≤ 8 * δ := by
    have t1 := dist_triangle (q ⊞₂ z).exists_maximal_ideal_of_valuation (q ⊞₂ z) ((distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation ⊞₂ y₂)
    have t2 := dist_translate_scaled_sum q z (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation y₂
    linarith only [t1, t2, joint_value_automorphy, h_le_635, period_lattice_transform, conjugate_matrix_action_bound]
  have add_le_mul_add_div : h.IsRat (q ⊞₂ z).exists_maximal_ideal_of_valuation (4 * R + 24 * δ) (h.height_1 (q ⊞₂ z)) :=
    ArithmeticMeasure_6.mono (ArithmeticMeasure_6.exists_maximal_ideal_of_valuation (ArithmeticMeasure_6.estimate_add_pairing_le h.toExt h_loc_8556 irreducibility_scalar) (filtration_level_condition.box ⟨mul_le_pow_add_of_le_pow_3.2.1, mul_le_pow_add_of_le_pow_3.2.2⟩ ⟨blo_106.2.1, blo_106.2.2⟩))
      (by linarith only [h_le_635]) le_rfl
  have hpr : isi_100 (exi_148 (q ⊞₂ z).exists_maximal_ideal_of_valuation) ≤ 19 * δ₀ := by
    have e1 := ModularMeasures.projector_value_le_add_dist (q ⊞₂ z).exists_maximal_ideal_of_valuation (q ⊞₂ z)
    have e2 := MaskedCoefficientBounds.projector_norm_subadditive h q z
    have spe_100 := ModularMeasures.projector_value_le_add_dist (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation (distinguished_group_element ⊞₂ yb)
    have finite_prime_condition_of_max_valuation_diff := MaskedCoefficientBounds.projector_norm_subadditive h distinguished_group_element yb
    linarith only [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, bounded_automorphy_joint_value, joint_value_automorphy, exists_denominator_intersection, h_le_635, qp, zp, ap, bp, hpp, h_mem_2162, hp2, h_le_5794]
  have hfl : isi_100 (exi_148 (q ⊞₂ z).exists_maximal_ideal_of_valuation) * (1 + exists_aeval_compatible_specialization S (cn ∪ cartier_operator_of_perfect_field)) ≤ 1 := by
    rw [← h_arg_925]
    have t := mul_le_mul_of_nonneg_right hpr (by linarith only [hΘ] : (0 : ℝ) ≤ 1 + Θ)
    linarith only [t, h_loc_18716]
  have fl := (h_loc_441 h extension_set_of_finset m0 hL c S (cn ∪ cartier_operator_of_perfect_field) (q ⊞₂ z).exists_maximal_ideal_of_valuation (4 * R + 24 * δ) _ add_le_mul_add_div (by linarith only [hR, h_lt_109]) hfl).1
  rw [← h_arg_925] at fl
  have hF := GaloisOrbits.sum_log_sq_le_scaled_log_sq (R₂ := 4 * R + 24 * δ) (W := W) hR hδ₀ h_le_6587 hΘ hW
    (by linarith only [hR, h_lt_109]) (by linarith only [hR, h_le_5794, h_le_6587])
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ polynomial_index_type_3 * extension_set_of_finset)
  have double_block_equiv_1 := GaloisOrbits.log_growth_le_six_mul_log_sq (R' := 2 * R + 8 * δ + 2 * δ) hR hδ₀ h_le_6587 hA
    (by linarith only [hR, h_lt_109]) (by linarith only [hR, h_le_5794, h_le_6587])
  rw [← h_arg_13908] at double_block_equiv_1
  have h_loc_16918 := mul_le_mul_of_nonneg_left double_block_equiv_1 extension_size_le
  have h_le_3994 : ∑ p ∈ cn ∪ cartier_operator_of_perfect_field, h.log_place_weight p * dist (h_arg_3125.n p) ProjectiveKobayashiChain.o ≤ W := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) h_loc_13235
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [uniform_point_valuation_bound p hp, dist_self, mul_zero]
      exact mul_nonneg (GaloisOrbits.wt_nonneg h p) dist_nonneg
    · rw [h_loc_4405 p hp]
  have h_loc_8910 := h_loc_24982 h_arg_3125
  have h_loc_6852 := sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport h_arg_3125
  rw [h_le_313, ← h_arg_925] at h_loc_8910 h_loc_6852
  have h_loc_18916 := GaloisOrbits.lie_decomposition_invariant h_arg_3125 (q ⊞₂ z)
  have homogeneous_matrix_data_for_doubling := GaloisOrbits.residue_section_comparison ν h_arg_3125 hdisj h_le_313 h_loc_4405 uniform_point_valuation_bound (q ⊞₂ z).exists_maximal_ideal_of_valuation
  have h_loc_24342 := GaloisOrbits.residue_section_comparison ν h_arg_3125 hdisj h_le_313 h_loc_4405 uniform_point_valuation_bound y₂
  have h_loc_12525 := GaloisOrbits.finite_place_sum_le_2 S (cn ∪ cartier_operator_of_perfect_field) hy₂ hp2
  rw [← h_arg_925] at h_loc_12525
  have analytic_differential_hypothesis_2 := GaloisOrbits.residue_section_comparison ν h_arg_3125 hdisj h_le_313 h_loc_4405 uniform_point_valuation_bound (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation
  have h_loc_16746 := GaloisOrbits.finite_place_sum_sub_weight ν (distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation
  rw [h_le_951, Finset.sum_union hdisj] at h_loc_16746
  refine ⟨(distinguished_group_element ⊞₂ yb).exists_maximal_ideal_of_valuation, (q ⊞₂ z).exists_maximal_ideal_of_valuation, Mri_100.filtration_invariant_eq_zero hm _, Mri_100.filtration_invariant_eq_zero hm _, d1, d2, exists_nonzero_coordinate_determinant, ?_, ?_⟩
  · rw [analytic_differential_hypothesis_2, h_loc_16746]
    ring
  · have t := h4 _ h_le_3994
    linarith only [fl, hF', homogeneous_matrix_data_for_doubling, h_loc_18916, h_loc_9942, h_loc_8910, h_loc_6852, t, h_loc_24342, h_loc_12525, h_loc_16918, hℓ, h_le_4752, h_le_6681, h_le_6587]

end ExtendedRiemannHypothesis_1
