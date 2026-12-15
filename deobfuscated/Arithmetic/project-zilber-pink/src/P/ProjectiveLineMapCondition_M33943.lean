module
public import P.ProjectiveScalarExtension_M37276
import P.InterpolantZero_M29110

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p)))

private theorem pairing_le_real_place_factor_1 (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p N z s) u := by
  have h := sum_pairing_le_modified_pairing p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
    (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) u
  rw [Finset.sum_map] at h
  simpa only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift, real_place_factor] using h

private theorem pairing_foldr_add {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X} (h_loc_5357 : AdditivePairingCone 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ matrix_family_bilinear_form x (l.foldr (· ⊞₂ ·) 0) = (l.map (matrix_family_bilinear_form x)).sum
  | [], _ => ⟨h_loc_5357.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := pairing_foldr_add h_loc_5357 hx l fun w hw => hl w (by simp [hw])
    refine ⟨h_loc_5357.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [h_loc_5357.add y hy _ hm x hx, he]

private theorem foldr_eq_sum {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (z : X) :
    ∀ l : List X, (l.map (matrix_family_bilinear_form z)).sum ≤ matrix_family_bilinear_form z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (foldr_eq_sum z l)).trans (pairing_box_add_of_opposite z y _)

theorem projective_family_fiber (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (projective_scalar_extension N z).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) = real_place_factor p N z s := by
  rw [projective_scalar_extension, finite_fiber_map_eq_modification]
  rfl

theorem projective_line_map_condition (z : OnePoint (ZMod p) → M.F) :
    TranscendentalParameter.ExtremalGrowthParameter (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (projective_scalar_extension N z) :=
  transcendental_submodule_condition p _ _

theorem sum_bilinear_le_extension (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, matrix_family_bilinear_form (z w) u ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (projective_scalar_extension N z) := by
  have H := (projective_line_map_condition N z).le (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (by simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes])
  rw [TranscendentalParameter.pairing_eq_sum_local_pairings, Finset.sum_map] at H
  simpa only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] using H

theorem polynomial_growth_map (z r : OnePoint (ZMod p) → M.F) :
    isi_100 (projective_scalar_extension N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, matrix_family_bilinear_form (z w) (r v) ≤
      TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂
        r (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (projective_scalar_extension N z) := by
  have e := (projective_line_map_condition N z).eq
  unfold TranscendentalParameter.PolynomialGrowthFiltration at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] at e ⊢
  have key : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) (projective_scalar_extension N z) + ∑ w ∈ N, matrix_family_bilinear_form (z w) (r v) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v ⊞₂ r v) (projective_scalar_extension N z) := fun v _ =>
    (add_le_add (le_refl _) (sum_bilinear_le_extension N z (r v))).trans (TranscendentalParameter.estimate_add_limit_le_translate _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem real_place_factor_pairing (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, matrix_family_bilinear_form (z w) (r v) ≤ matrix_family_bilinear_form (real_place_factor p N z s) (real_place_factor p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := polynomial_growth_map N z r
  have h2 : TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) ⊞₂
      r (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (projective_scalar_extension N z) ≤ matrix_family_bilinear_form (projective_scalar_extension N z) (projective_scalar_extension N fun v => z v ⊞₂ r v) :=
    (projective_line_map_condition N fun v => z v ⊞₂ r v).le (projective_scalar_extension N z) (projective_line_map_condition N z).fin
  have h3 := TranscendentalParameter.bilinear_form_le_specialization (projective_scalar_extension N z) (projective_scalar_extension N fun v => z v ⊞₂ r v) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)
  rw [projective_family_fiber, projective_family_fiber] at h3
  have h4 : isi_100 (real_place_factor p N z s) = isi_100 (projective_scalar_extension N z) := by rw [← projective_family_fiber N z s, TranscendentalParameter.integrality_invariant_under_modification_1]
  rw [h4]
  linarith

theorem pairing_projective_scalar_extension (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, matrix_family_bilinear_form (z v) (z' w) ≤ matrix_family_bilinear_form (projective_scalar_extension N z) (projective_scalar_extension N z') := by
  haveI : Infinite (OnePoint (padic_matrix_set_transform p)) :=
    Infinite.of_injective (fun x : padic_matrix_set_transform p => (x : OnePoint (padic_matrix_set_transform p))) OnePoint.coe_injective
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ s : OnePoint (padic_matrix_set_transform p), ∑ v ∈ N, ∑ w ∈ N, matrix_family_bilinear_form (z v) (z' w) ≤
      matrix_family_bilinear_form ((projective_scalar_extension N z).exi_113 s) ((projective_scalar_extension N z').exi_113 s) := by
    intro s
    simp only [projective_scalar_extension, finite_fiber_map_eq_modification]
    refine le_trans ?_ (sum_pairing_le_modified_pairing p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
    have h := sum_pairing_le_modified_pairing p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] at h
    rw [Finset.sum_congr rfl fun w _ => matrix_family_pairing_comm (z v) (z' w), matrix_family_pairing_comm (z v)]
    exact h
  exact ge_of_tendsto (TranscendentalParameter.tendsto_specialized_pairing _ _) (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)

private theorem fiber_eq_zero_of_ne_zero (s : OnePoint (padic_matrix_set_transform p)) : (0 : scalar_extension_condition_1 p M).exi_113 s = 0 := by
  simpa using TranscendentalParameter.polynomial_criterion_smul (0 : scalar_extension_condition_1 p M) s 0

private theorem exceptional_fiber_comparison_1 {ι : Type} (t : Finset ι) (ξ : ι → scalar_extension_condition_1 p M) (s : OnePoint (padic_matrix_set_transform p)) {𝒦 : Set M.F}
    (h_loc_5357 : AdditivePairingCone 𝒦) (hK : ∀ i ∈ t, (ξ i).exi_113 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → matrix_family_bilinear_form ((ξ i).exi_113 s) ((ξ j).exi_113 s) ≤ matrix_family_bilinear_form (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).exi_113 s = (l.map fun i => (ξ i).exi_113 s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using fiber_eq_zero_of_ne_zero s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := exceptional_fiber_comparison_1 t ξ s h_loc_5357 hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [TranscendentalParameter.fiber_add _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).exi_113 s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(pairing_foldr_add h_loc_5357 (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (foldr_eq_sum (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem fiber_distance_le {ι : Type} (t : Finset ι) (ξ : ι → scalar_extension_condition_1 p M) (s : OnePoint (padic_matrix_set_transform p))
    (exists_chain_preimage : ∃ 𝒦 : Set M.F, AdditivePairingCone 𝒦 ∧ ∀ i ∈ t, (ξ i).exi_113 s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → matrix_family_bilinear_form ((ξ i).exi_113 s) ((ξ j).exi_113 s) ≤ matrix_family_bilinear_form (ξ i) (ξ j)) :
    (prime_power_fiber_scaling_finset_sum t ξ).exi_113 s = prime_power_fiber_scaling_finset_sum t fun i => (ξ i).exi_113 s := by
  obtain ⟨𝒦, h_loc_5357, hK⟩ := exists_chain_preimage
  exact exceptional_fiber_comparison_1 t ξ s h_loc_5357 hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem exists_polynomial_growth_list {ι : Type} (ξ : ι → scalar_extension_condition_1 p M) (N' : Finset (OnePoint (padic_matrix_set_transform p))) (z : OnePoint (padic_matrix_set_transform p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).transcendental_parameter_condition) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).transcendental_parameter_condition ∧
        (l.map fun i => TranscendentalParameter.PolynomialGrowthFiltration N' z (ξ i)).sum ≤ TranscendentalParameter.PolynomialGrowthFiltration N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (0 : M.F)).transcendental_parameter_condition := by simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes]
    have hf : (0 : scalar_extension_condition_1 p M).transcendental_parameter_condition := by simpa using TranscendentalParameter.transcendental_parameter_condition.smul h0 0
    refine ⟨hf, ?_⟩
    have hd := TranscendentalParameter.polynomial_growth_smul N' z 0 (0 : scalar_extension_condition_1 p M)
    simp only [MetricCone.nnreal_zero_smul, NNReal.coe_zero, zero_mul] at hd
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact le_of_eq hd.symm
  | a :: l, hl => by
    obtain ⟨hf, hd⟩ := exists_polynomial_growth_list ξ N' z l fun i hi => hl i (by simp [hi])
    have ha : (ξ a).transcendental_parameter_condition := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨TranscendentalParameter.transcendental_parameter_condition.box ha hf, (add_le_add (le_refl _) hd).trans (TranscendentalParameter.growth_superadditive_of_sum N' z ha hf)⟩

theorem exists_subset_with_growth_bound {ι : Type} (t : Finset ι) (ξ : ι → scalar_extension_condition_1 p M) (hfin : ∀ i ∈ t, (ξ i).transcendental_parameter_condition)
    (N' : Finset (OnePoint (padic_matrix_set_transform p))) (z : OnePoint (padic_matrix_set_transform p) → M.F) :
    (prime_power_fiber_scaling_finset_sum t ξ).transcendental_parameter_condition ∧ ∑ i ∈ t, TranscendentalParameter.PolynomialGrowthFiltration N' z (ξ i) ≤ TranscendentalParameter.PolynomialGrowthFiltration N' z (prime_power_fiber_scaling_finset_sum t ξ) := by
  obtain ⟨hf, hd⟩ := exists_polynomial_growth_list ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem real_place_factor_add_const {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : matrix_family_bilinear_form V (real_place_factor p N z s) ≤ ∑ v ∈ N, matrix_family_bilinear_form V (z v)) :
    real_place_factor p N (fun v => z v ⊞₂ V) s = real_place_factor p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := bilinear_form_le_sum (p := p) V
  have e1 := hbot N z s hV
  have u1 : isi_100 (real_place_factor p N (fun v => z v ⊞₂ V) s) ≤ isi_100 (real_place_factor p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v ⊞₂ V)) s) :=
    finite_modification_integrality p _ _ _ d _
  have h_loc_2669 : ∀ v, d.adjoint_sub_eq_smul_imaginary_unit (z v ⊞₂ V) = d.adjoint_sub_eq_smul_imaginary_unit (z v) ⊞₂ (1 : ℝ≥0) • d.adjoint_sub_eq_smul_imaginary_unit V := fun v => by
    simpa using hd.adjoint_combination (z v) 1
  have mem_subfield_of_algebraic_sequence : real_place_factor p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v ⊞₂ V)) s = real_place_factor p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s ⊞₂ k • d.adjoint_sub_eq_smul_imaginary_unit V := by
    simp only [h_loc_2669]
    have hk' := finite_modification_add_smul p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))
      (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) hd.adj_100 (fun v _ => hd.the_104 _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have triple_sub_one_mul_eq_zero : isi_100 (real_place_factor p N (fun v => d.adjoint_sub_eq_smul_imaginary_unit (z v)) s ⊞₂ k • d.adjoint_sub_eq_smul_imaginary_unit V) = isi_100 (real_place_factor p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.adjoint_combination, d.integral_test_invariant_2]
  have height_linear_forms_le : isi_100 (real_place_factor p N (fun v => z v ⊞₂ V) s) ≤ isi_100 (real_place_factor p N z s ⊞₂ k • V) := by
    rw [← triple_sub_one_mul_eq_zero, ← mem_subfield_of_algebraic_sequence]
    exact u1
  have t1 := real_place_factor_pairing N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := pairing_le_real_place_factor_1 N (fun v => z v ⊞₂ V) s V
  have matrix_submodule_bound_combined : ∀ v ∈ N, matrix_family_bilinear_form V (z v) + isi_100 V ^ 2 ≤ matrix_family_bilinear_form (z v ⊞₂ V) V := fun v _ => by
    rw [matrix_family_pairing_comm (z v ⊞₂ V), ← pairing_self_eq_norm_sq V]
    exact pairing_box_add_of_opposite V (z v) V
  have integral_base_of_positive_level := Finset.sum_le_sum matrix_submodule_bound_combined
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at integral_base_of_positive_level
  have hsq : isi_100 (real_place_factor p N z s ⊞₂ k • V) ^ 2 =
      isi_100 (real_place_factor p N z s) ^ 2 + (k : ℝ) ^ 2 * isi_100 V ^ 2 + 2 * (k * matrix_family_bilinear_form V (real_place_factor p N z s)) := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm]
    ring
  have hsym : ∑ w ∈ N, matrix_family_bilinear_form (z w) V = ∑ w ∈ N, matrix_family_bilinear_form V (z w) := Finset.sum_congr rfl fun w _ => matrix_family_pairing_comm _ _
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := k.2
  refine add_of_eventual_residue_model height_linear_forms_le ?_
  rw [hsq, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (real_place_factor p N (fun v => z v ⊞₂ V) s) (real_place_factor p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ matrix_comparison_of_local_data
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (integral_base_of_positive_level.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : prime_measure_space_2 p} [W.IsDense]

theorem real_place_factor_bounded {Γ Δ : Type} {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : mem_polar_cone_1 x)
    (hx₁ : bou_100 Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z₂ (y v)) (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ real_place_factor p N y s := by
  have hfix : bou_100 Z₂ (real_place_factor p N y s) := by
    refine PrimeResidueMeasure_1.finite_modification_preserves_boundedness (fun v wed_100 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
    simpa only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift] using hy w hw
  have h0 : matrix_family_bilinear_form x (real_place_factor p N y s) = 0 := bilinear_form_eq_zero_of_indep hi hx hx₁ hfix
  have hV : matrix_family_bilinear_form x (real_place_factor p N y s) ≤ ∑ v ∈ N, matrix_family_bilinear_form x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v wed_100 => bilinear_form_eq_zero_of_indep hi hx hx₁ (hy v wed_100)]
  have e := real_place_factor_add_const N s hV
  rw [binary_sum_comm] at e
  simpa only [binary_sum_comm x] using e

end com_125.Cone
