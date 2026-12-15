module

public import P.MatrixReductionOfAuxiliaryBounds_M99299
public import P.OnePointFactorNeZero_M81862

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ}

theorem extended_pair_norm_bound (D : Data_1 M k) (D' : Data_1 M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (isi_100 (D'.exi_107.exi_113 p) ^ 2 - isi_100 (D.exi_107.exi_113 p) ^ 2) / 2 - isi_100 (D'.z (Fin.last k)) ^ 2 ≤
      D.exi_107.matrix_action_weight (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let padic_field_derivation : Data_1 M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        show is_bounded_integral_filtration (if v = Fin.last k then 0 else D'.z v) (D'.R v)
        by_cases h : v = Fin.last k
        · rw [if_pos h]
          exact is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.mono (Nat.zero_le _)
        · rw [if_neg h]
          exact D'.int v }
  have mem_bot_of_is_algebraic : ∀ v : Fin k, ∃ c : K, padic_field_derivation.g (Fin.castSuccEmb v) 0 = c • D.g v 0 := fun v =>
    ⟨1, by simp [padic_field_derivation, hg v]⟩
  have bounded_integral_weighted_coeff : ∀ v : Fin k, padic_field_derivation.z (Fin.castSuccEmb v) = (D.z v).represents_ultralimit_scalar_action (((fun _ : Fin k => (0 : ℤ)) v : ℤ) : ℝ) := by
    intro v
    simp [padic_field_derivation, hz v]
  have h_loc_12695 : ∀ w ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)), padic_field_derivation.z w = 0 := by
    intro w hw
    have hwl : w = Fin.last k := by
      by_contra eva_108
      exact hw ⟨w.castPred eva_108, by simp⟩
    simp [padic_field_derivation, hwl]
  have hD0 : padic_field_derivation.exi_107 = D.exi_107 := by
    apply fixed_pair_ext
    funext a
    have := measure_data_reindex D padic_field_derivation Fin.castSuccEmb (fun _ => (0 : ℤ)) mem_bot_of_is_algebraic bounded_integral_weighted_coeff h_loc_12695 a
    simpa using this
  set nd : Fin (k + 1) → OnePoint K := fun v => projective_matrix_point (D'.g v) with hnd
  have hinj : Function.Injective nd := injective_projective_matrix_point D'
  set N : Finset (OnePoint K) := Finset.univ.image nd with h_loc_22791
  let z' : OnePoint K → M.F := fun s => if h : ∃ v, nd v = s then D'.z h.choose else 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    show D'.z v = if h : ∃ w, nd w = nd v then D'.z h.choose else 0
    rw [dif_pos h, hinj h.choose_spec]
  have h_loc_8439 : ∀ v, padic_field_derivation.z v = z0 (nd v) := by
    intro v
    show (if v = Fin.last k then 0 else D'.z v) = (if nd v = nd (Fin.last k) then 0 else z' (nd v))
    by_cases wed_100 : v = Fin.last k
    · rw [if_pos wed_100, if_pos (by rw [wed_100])]
    · have eva_108 : nd v ≠ nd (Fin.last k) := fun h => wed_100 (hinj h)
      rw [if_neg wed_100, if_neg eva_108]
      exact hz' v
  have hN : ∀ s, s ∈ N ↔ s ∈ Set.range nd := by
    intro s
    simp [h_loc_22791]
  have h_loc_205 : ∀ v, D'.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0 := fun v => projective_point_row_zero (D'.g v)
  have h_loc_4350 : ∀ v, padic_field_derivation.polynomial_expression_bound_map_of_monomials v (field_range_le_of_ratios_generate (nd v)) = 0 := h_loc_205
  have H0 := Data_1.constant_coordinate_relation padic_field_derivation (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) N z0 nd hN h_loc_4350 h_loc_8439
  have H' := Data_1.constant_coordinate_relation D' (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) N z' nd hN h_loc_205 hz'
  have h_loc_14483 := (H0.quadratic_growth_remainder_bounds H').2
  rw [hD0] at h_loc_14483
  have h_le_5601 : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : z' (nd (Fin.last k)) = D'.z (Fin.last k) := (hz' _).symm
  have h_loc_4099 : z0 (nd (Fin.last k)) = 0 := if_pos rfl
  have hoff : ∀ s, s ≠ nd (Fin.last k) → z0 s = z' s := fun s hs => if_neg hs
  have hdist : ∑ s ∈ N, dist (z0 s) (z' s) = isi_100 (D'.z (Fin.last k)) := by
    rw [Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_le_5601]
    · rw [h_loc_4099, hx]
      have := dist_add_right_1 (0 : M.F) (D'.z (Fin.last k))
      rwa [zero_box_add_1] at this
    · intro s _ hs
      rw [hoff s hs, dist_self]
  have h_loc_12608 : TranscendentalParameter.PolynomialGrowthFiltration N z' (D.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0) - TranscendentalParameter.PolynomialGrowthFiltration N z0 (D.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0) =
      TranscendentalParameter.estimate_of_single_depth_weight (nd (Fin.last k)) (D'.z (Fin.last k)) (D.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0) := by
    unfold TranscendentalParameter.PolynomialGrowthFiltration
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_le_5601]
    · rw [h_loc_4099, hx, TranscendentalParameter.estimate_zero, sub_zero]
    · intro s _ hs
      rw [hoff s hs, sub_self]
  have hcon : TranscendentalParameter.estimate_of_single_depth_weight (nd (Fin.last k)) (D'.z (Fin.last k)) (D.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0) =
      D.exi_107.matrix_action_weight (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
    have scaled_root_bound : (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K).coordinate_derivative_of_simple_root 0 (nd (Fin.last k)) = nd (Fin.last k) := specialization_zero_identity _ _
    rw [FixedPairDecomposition.depth_weight_eq_scaled_quotient, scaled_root_bound]
    simp only [ThresholdIndexedPath.valuation_model_weight_one, one_smul, NNReal.coe_one, div_one]
    show D.exi_107.estimate_of_single_depth_weight (projective_point_matrix (projective_matrix_point (D'.g (Fin.last k)))) (D'.z (Fin.last k)) = _
    rw [estimate_projective_matrix_roundtrip D.exi_107 (D'.det _), FixedPairDecomposition.estimate_eq_of_bounded_filtration (D'.det _) D.exi_107 (D'.int _)]
  have hn1 : isi_100 (D'.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0) ^ 2 = isi_100 (D'.exi_107.exi_113 p) ^ 2 := by
    rw [← pairing_self_eq_norm_sq, FixedPairDecomposition.orbit_parameter_distance, FixedPairDecomposition.invariant_eq_square _ hp]
  have hn2 : isi_100 (D.exi_107.backward_orbit_parameter (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) 0) ^ 2 = isi_100 (D.exi_107.exi_113 p) ^ 2 := by
    rw [← pairing_self_eq_norm_sq, FixedPairDecomposition.orbit_parameter_distance, FixedPairDecomposition.invariant_eq_square _ hp]
  rw [h_loc_12608, hdist, hcon, hn1, hn2] at h_loc_14483
  linarith

theorem local_test_quadratic_bound (D : Data_1 M k) {ζ : ℝ} (hζ : ∀ v, isi_100 (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.exi_107.coefficient_bound_of_algebraic_independence ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - isi_100 (D.exi_107.exi_113 p) ^ 2) / 2 := by
  have exists_weighted_homogeneous_monic_relation := D.measure_constant_eq
  unfold Data_1.PolynomialGrowthFiltration at exists_weighted_homogeneous_monic_relation
  rw [D.exi_107.invariant_eq_square hp] at exists_weighted_homogeneous_monic_relation
  have ind_103 : ∀ v, D.exi_107.matrix_action_weight (D.g v) (D.z v) (D.R v) ≤ ζ * isi_100 (D.exi_107.exi_113 p) := by
    intro v
    have h1 := (matrix_action_weight_le (D.det v) D.exi_107 (D.z v) (D.R v) (D.int v)).2
    have hp' : ((-(D.g v) 0 1, (D.g v) 0 0) : K × K) ≠ 0 := by
      intro h
      apply D.det v
      have hei_103 : (D.g v) 0 1 = 0 := by simpa using congrArg Prod.fst h
      have h_loc_19828 : (D.g v) 0 0 = 0 := by simpa using congrArg Prod.snd h
      rw [Matrix.det_fin_two, hei_103, h_loc_19828]
      ring
    have e1 := D.exi_107.invariant_eq_square hp
    have e2 := D.exi_107.invariant_eq_square hp'
    have h2 : isi_100 (D.exi_107.exi_113 (-(D.g v) 0 1, (D.g v) 0 0)) ≤ isi_100 (D.exi_107.exi_113 p) := by
      nlinarith [matrix_norm_nonneg (D.exi_107.exi_113 (-(D.g v) 0 1, (D.g v) 0 0)), matrix_norm_nonneg (D.exi_107.exi_113 p)]
    calc D.exi_107.matrix_action_weight (D.g v) (D.z v) (D.R v) ≤ matrix_family_bilinear_form (D.z v) (D.exi_107.exi_113 (-(D.g v) 0 1, (D.g v) 0 0)) := h1
      _ ≤ |matrix_family_bilinear_form (D.z v) (D.exi_107.exi_113 (-(D.g v) 0 1, (D.g v) 0 0))| := le_abs_self _
      _ ≤ isi_100 (D.z v) * isi_100 (D.exi_107.exi_113 (-(D.g v) 0 1, (D.g v) 0 0)) := abs_bilinear_form_le_1 _ _
      _ ≤ ζ * isi_100 (D.exi_107.exi_113 p) :=
        mul_le_mul (hζ v) h2 (matrix_norm_nonneg _) ((matrix_norm_nonneg _).trans (hζ v))
  have hsum : ∑ v, D.exi_107.matrix_action_weight (D.g v) (D.z v) (D.R v) ≤ k * (ζ * isi_100 (D.exi_107.exi_113 p)) := by
    calc ∑ v, D.exi_107.matrix_action_weight (D.g v) (D.z v) (D.R v) ≤ ∑ _v : Fin k, ζ * isi_100 (D.exi_107.exi_113 p) :=
          Finset.sum_le_sum fun v _ => ind_103 v
      _ = k * (ζ * isi_100 (D.exi_107.exi_113 p)) := by simp
  nlinarith [sq_nonneg ((k : ℝ) * ζ - isi_100 (D.exi_107.exi_113 p))]

end com_125
