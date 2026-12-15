module

public import P.IntegralLieMatrixRealization_M45919
public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.WittLevelRepresentationBound_M54847
public import P.ExistsConvexInterpolationData_M13535
public import P.ReindexingMatrixAction_M82569
public import P.MemProductFiltrationIff_M15783
public import P.LocalizedIndicatorWeightSubEq_M07097

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

theorem dyadic_reciprocal_sum_bound {k ν : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.range ν, scaled_observable_preserves_invariant_tensors (12 * k * 2 ^ s) ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h_le_874 : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_loc_5629 : ∀ s ∈ Finset.range ν, scaled_observable_preserves_invariant_tensors (12 * k * 2 ^ s) ≤
      12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) := by
    intro s hs
    have hs' : s < ν := Finset.mem_range.1 hs
    have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := pow_le_pow_right₀ (by norm_num) hs'.le
    unfold scaled_observable_preserves_invariant_tensors
    push_cast
    have hle : Real.log (2 * (12 * k * 2 ^ s)) ≤ 5 * Real.log (2 * k * (2 : ℝ) ^ ν) := by
      have e : (2 : ℝ) * (12 * k * 2 ^ s) = 12 * (2 * k * 2 ^ s) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (2 * k * 2 ^ s) ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ 12 * k * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left hle h0
  calc ∑ s ∈ Finset.range ν, scaled_observable_preserves_invariant_tensors (12 * k * 2 ^ s)
      ≤ ∑ s ∈ Finset.range ν, 12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) :=
        Finset.sum_le_sum h_loc_5629
    _ = 60 * k * (∑ s ∈ Finset.range ν, (2 : ℝ) ^ s) * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        have h_loc_24468 : ∑ s ∈ Finset.range ν, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := by
          have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) ν
          rw [this]; norm_num
        have hle_124 : 0 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) := le_trans (Real.log_nonneg (by norm_num)) hL
        have : (0 : ℝ) ≤ 60 * k := by positivity
        gcongr

theorem reciprocal_sum_log_bound {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) : scaled_observable_preserves_invariant_tensors (6 * k) ≤ 24 * k * R * Real.log (2 * k * R) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have h_loc_3459 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold scaled_observable_preserves_invariant_tensors
  push_cast
  have e : (2 : ℝ) * (6 * k) = 6 * (2 * k) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 * k) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (2 * k * R) := le_trans (Real.log_nonneg (by norm_num)) hL
  have h3 : Real.log 6 + Real.log (2 * k) ≤ 4 * Real.log (2 * k * R) := by linarith
  have h4 : 6 * (k : ℝ) * (Real.log 6 + Real.log (2 * k)) ≤ 6 * k * (4 * Real.log (2 * k * R)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 24 * (k : ℝ) * Real.log (2 * k * R) ≤ 24 * k * R * Real.log (2 * k * R) := by
    have : (0 : ℝ) ≤ 24 * k * Real.log (2 * k * R) := by positivity
    nlinarith
  linarith

theorem uniform_node_height_estimate : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k) (node : Fin k → ℤ) (H R ν : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v)) →
    (∀ v, E.R v = R) → R = 2 ^ ν →
      d.D (E.exi_113 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, isi_100 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq, hD⟩ := subspace_weight_bound
  obtain ⟨exists_small_kernel_vector_3, submodule_geometry_eq, hB⟩ := exists_uniform_integral_filtration_bound
  obtain ⟨vanishing_of_many_curve_points_2, hF⟩ := uniform_radius_degree_bound
  refine ⟨61 * card_common_zeros_le_of_not_dvd + 25 * exists_small_kernel_vector_3 + |vanishing_of_many_curve_points_2|, fun A d k E node H R ν hk hinj hH hn h_ne_zero_105 h_loc_16840 h_le_8099 => ?_⟩
  subst h_le_8099
  have hz : ∀ v, is_bounded_integral_filtration (E.z v) (2 ^ ν) := fun v => by
    have h := E.int v
    rwa [h_loc_16840 v] at h
  have hfin : ∀ v, A.type_a_weight_parity_condition (E.z v) := E.fin
  have h_le_7456 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have exists_square_parameter_configuration : ∀ t, subspace_weight node d (2 ^ t) (paired_block_subspace E.z (2 ^ t)) ≤ subspace_weight node d 1 (paired_block_subspace E.z 1) +
      ∑ s ∈ Finset.range t, (card_common_zeros_le_of_not_dvd * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (Fin_101.eta_100 ((E.z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((E.z v).step (1 - (i : ℝ)))) +
        card_common_zeros_le_of_not_dvd * scaled_observable_preserves_invariant_tensors (12 * k * 2 ^ s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hD A d k node H (2 ^ t) E.z hinj hH hn Nat.one_le_two_pow hfin
      have e : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [e]
      linarith [h, ih]
  have hdy : ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
      (Fin_101.eta_100 ((E.z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((E.z v).step (1 - (i : ℝ)))) ≤
      ∑ v, isi_100 (E.z v) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := step_mass_comparison (hz v) ν
    have e : ∀ t : ℕ, (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := fun t => pow_succ' 2 t
    simp only [e] at h
    simp_rw [← Finset.mul_sum]
    push_cast
    exact h
  have hsplit : ∑ s ∈ Finset.range ν, (card_common_zeros_le_of_not_dvd * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (Fin_101.eta_100 ((E.z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((E.z v).step (1 - (i : ℝ)))) +
        card_common_zeros_le_of_not_dvd * scaled_observable_preserves_invariant_tensors (12 * k * 2 ^ s)) =
      card_common_zeros_le_of_not_dvd * k * Real.log (2 * H) * ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (Fin_101.eta_100 ((E.z v).step (i : ℝ)) + 1 - Fin_101.eta_100 ((E.z v).step (1 - (i : ℝ)))) +
        card_common_zeros_le_of_not_dvd * ∑ s ∈ Finset.range ν, scaled_observable_preserves_invariant_tensors (12 * k * 2 ^ s) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  have h_loc_16179 : (0 : ℝ) ≤ card_common_zeros_le_of_not_dvd * k * Real.log (2 * H) := by positivity
  have hA := mul_le_mul_of_nonneg_left hdy h_loc_16179
  have hM := mul_le_mul_of_nonneg_left (dyadic_reciprocal_sum_bound (ν := ν) hk) finite_group_eq
  have hbase := hB A d k node H (2 ^ ν) E.z hinj hH hn hfin hz
  have h_loc_7296 := mul_le_mul_of_nonneg_left (reciprocal_sum_log_bound hk (Nat.one_le_two_pow (n := ν))) submodule_geometry_eq
  have h_loc_10960 := hF A d k E node (2 ^ ν) hk hinj h_ne_zero_105 h_loc_16840 Nat.one_le_two_pow
  have exists_weighted_homogeneous_monic_relation := degree_paired_block_subspace d E h_loc_16840
  have h_loc_15041 : subspace_weight node d (2 ^ ν) (paired_block_subspace E.z (2 ^ ν)) =
      d.deg (paired_block_subspace E.z (2 ^ ν)) - d.deg (pull node (2 ^ ν) (paired_block_subspace E.z (2 ^ ν))) := rfl
  have hst := exists_square_parameter_configuration ν
  rw [hsplit] at hst
  have hS : (0 : ℝ) ≤ ∑ v, isi_100 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hE : (0 : ℝ) ≤ k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (0 : ℝ) ≤ Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity
  have matrix_geometry_identity : vanishing_of_many_curve_points_2 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) ≤
      |vanishing_of_many_curve_points_2| * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) := by
    rw [show vanishing_of_many_curve_points_2 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) =
      vanishing_of_many_curve_points_2 * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self vanishing_of_many_curve_points_2) hE
  have hT : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, isi_100 (E.z v) ^ 2 := by positivity
  push_cast at h_loc_10960 hA hM hbase h_loc_7296 hst matrix_geometry_identity hE ⊢
  nlinarith [h_loc_10960, hA, hM, hbase, h_loc_7296, hst, matrix_geometry_identity, hE, hT, exists_weighted_homogeneous_monic_relation, h_loc_15041, abs_nonneg vanishing_of_many_curve_points_2]

theorem exists_uniform_node_bound : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k) (node : Fin k → ℤ) (H R : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v)) →
    (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.exi_113 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, isi_100 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C, hC⟩ := uniform_node_height_estimate
  refine ⟨4 * |C|, fun A d k E node H R hk hinj hH hn h_ne_zero_105 h_loc_16840 hR => ?_⟩
  have hR1 : R ≤ 2 ^ (Nat.log 2 R + 1) := (Nat.lt_pow_succ_log_self (by norm_num) R).le
  have h_le_389 : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by omega : R ≠ 0)
    rw [pow_succ']
    omega
  have hint : ∀ v, is_bounded_integral_filtration (E.z v) (2 ^ (Nat.log 2 R + 1)) := fun v => by
    have h := E.int v
    rw [h_loc_16840 v] at h
    exact h.mono hR1
  let E' : IntegralUnimodularTuple A k := ⟨weighted_atlas_transform.PolynomialMatrix_10.replace_filtration_bounds E.toData_1 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint, E.exists_factorial_unit_threshold_of_std, E.cast,
    E.one, E.fin, E.H, E.bound⟩
  have h := hC A d k E' node H (2 ^ (Nat.log 2 R + 1)) (Nat.log 2 R + 1) hk hinj hH hn h_ne_zero_105 (fun _ => rfl) rfl
  have hoff : E.uniform_polynomial_criterion (1, 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, h_ne_zero_105 v, gal_200, cast_int_matrix]
  have hlo_133 : E.exi_113 (1, 0) = E'.exi_113 (1, 0) := by
    rw [← E.toData_1.fiber_value_eq_of_criterion hoff, ← weighted_atlas_transform.PolynomialMatrix_10.form_specialization_eq E.toData_1 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint (1, 0)]
    exact E'.toData_1.fiber_value_eq_of_criterion hoff
  have h' : d.D (E.exi_113 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, isi_100 (E.z v) ^ 2 +
      C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by
    rw [hlo_133]
    exact h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_15205 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp1 : (R : ℝ) ≤ ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) := by exact_mod_cast hR1
  have hp2 : ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast h_le_389
  have h_le_7456 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hS : (0 : ℝ) ≤ ∑ v, isi_100 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_lt_325 : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have exh_100 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (2 * k * R) := by
    have e1 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ Real.log (2 * (2 * k * R)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (x := 2) (y := 2 * (k : ℝ) * R) (by norm_num) (by positivity)] at e1
    linarith
  have h_le_7154 : 0 ≤ Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have a1 : C * k * Real.log (2 * H) * ∑ v, isi_100 (E.z v) ^ 2 ≤
      4 * |C| * k * Real.log (2 * H) * ∑ v, isi_100 (E.z v) ^ 2 := by
    have hX : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, isi_100 (E.z v) ^ 2 := by positivity
    have hc : C ≤ 4 * |C| := by linarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_right hc hX
    linarith
  have a2 : C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
      4 * |C| * k * R * Real.log (2 * k * R) := by
    have h_mem_1528 : (0 : ℝ) ≤ k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) *
        Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by positivity
    have hY : k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
        k * (2 * R) * (2 * Real.log (2 * k * R)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) exh_100 h_le_7154 (by positivity)
    have evr_100 := mul_le_mul_of_nonneg_right (le_abs_self C) h_mem_1528
    have blm_100 := mul_le_mul_of_nonneg_left hY (abs_nonneg C)
    nlinarith [evr_100, blm_100]
  linarith [h', a1, a2]

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
