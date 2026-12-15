module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UniformJointFiberBound_M87152
public import P.ExistsWeightApproximation_M67128
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.DistNormalizeLeOfZero_M88122
public import P.NormKroneckerEqMul_M07387
public import P.IndependentSumMatrixEstimate_M99878
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505
public import P.MatrixFamilyPairingComm_M10674
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.IntegralBoundLeOne_M09622
public import P.FiltrationLevelOfBoundedIntegral_M00348
public import P.ArithmeticAction_M35644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixMeasure_1.MatrixMeasure_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem filtration_smul_equivariant (g : residue_coordinate_space) (R : ℕ) (y : w.A.M.F) : g • weighted_atlas_transform.filtration_eq_self_of_bounded R y = weighted_atlas_transform.filtration_eq_self_of_bounded R (g • y) := by
  have e : ∀ u : w.A.M.F, g • u = w.A.aeval_preserves_congruence g u := fun _ => rfl
  apply Mri_100.ext
  funext a
  rw [e, e, NormalizedMeasureAction.action_step]
  simp only [weighted_atlas_transform.filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step]
  split_ifs
  · exact (w.A.act.hom g).app_top
  · rw [NormalizedMeasureAction.action_step]
  · exact (w.A.act.hom g).app_bot

theorem bounded_filtration_smul_2 {Γ : Type} {Z : characteristic_locus → Γ} {y : w.A.M.F} (h : bou_100 Z y) (R : ℕ) : bou_100 Z (weighted_atlas_transform.filtration_eq_self_of_bounded R y) :=
  fun g hg => by rw [filtration_smul_equivariant, h g hg]

theorem bounded_parameter_smul {Γ : Type} {Z : characteristic_locus → Γ} {y : w.A.M.F} (h : bou_100 Z y) (c : ℝ≥0) : bou_100 Z (c • y) :=
  (box_cone_and_is_closed_of_bounded_parameters Z).1.smul c y h

theorem valuation_data_sum (x y : w.A.M.F) : (x ⊞₂ y).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ y.exists_maximal_ideal_of_valuation := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  simp only [Mri_100.exists_maximal_ideal_of_valuation]
  rw [Mri_100.filtration_sum_projection, neg_add, ← Mri_100.shift_shift_1, ← Mri_100.scalar_action_add_left, binary_sum_comm, ← Mri_100.scalar_action_add_left,
    binary_sum_comm]

theorem valuation_sum_character {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) : (prime_power_fiber_scaling_finset_sum s u).exists_maximal_ideal_of_valuation = prime_power_fiber_scaling_finset_sum s fun i => (u i).exists_maximal_ideal_of_valuation := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => simpa using Mri_100.valuation_zero_2
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, valuation_data_sum, ih]

theorem filtration_bound_of_pointwise {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) (R : ℕ)
    (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration ((fun _ => (0 : w.A.M.F)) v) R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun _ => (0 : w.A.M.F)) R h).exi_107.exi_113 p = 0 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  set padic_field_derivation := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun _ => (0 : w.A.M.F)) 0 (fun _ => weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion) with hD0
  have h1 := weighted_atlas_transform.dist_eval_le_sum_dist (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun _ => (0 : w.A.M.F)) R h) padic_field_derivation rfl p hp
  have h_loc_21736 : dist ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun _ => (0 : w.A.M.F)) R h).exi_107.exi_113 p) (padic_field_derivation.exi_107.exi_113 p) ≤ 0 := by
    refine h1.trans (le_of_eq ?_)
    simp [hD0, unimodular_family_construction]
  have h2 := weighted_atlas_transform.Data_1.integral_filtration_at_infty padic_field_derivation hp
  have h_loc_4634 : padic_field_derivation.arithmetic_compatibility_of_three_comparisons = 0 := by simp [hD0, unimodular_family_construction, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  rw [h_loc_4634] at h2
  have h2' := com_125.filtration_level_of_bounded_integral h2
  rw [Nat.cast_zero] at h2'
  have h3 := AverageEstimates.height_le_of_filtration hm le_rfl h2'
  have h4 : padic_field_derivation.exi_107.exi_113 p = 0 := by
    rw [← gauge_eq_zero_iff]
    exact le_antisymm (by exact_mod_cast h3) (dist_nonneg)
  have h5 := dist_le_zero.1 h_loc_21736
  rw [h5, h4]

theorem filtration_level_smul {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hu : filtration_level_condition u (R / t)) :
    filtration_level_condition (t • u) R := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Mri_100.smul_step_bounds (ne_of_gt ht)]
    convert h1 using 2
    field_simp
  · rw [Mri_100.smul_step_bounds (ne_of_gt ht)]
    apply h2
    exact (lt_div_iff₀ exc_101).2 (by rw [div_mul_cancel₀ _ exc_101.ne']; exact ha)

theorem scaled_filtration_size_le {a u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ} (hu : filtration_level_condition u (R / t))
    (hd : dist u a ≤ o) : dist (t • a) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • a)) ≤ 2 * (t * o) + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hc : (t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u := filtration_level_condition.truncate_normalized_eq (by exact_mod_cast filtration_level_smul ht hu)
  have h1 : dist (t • a) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hd t.2
  have h2 : dist (t • u) ((t • a).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • u) (t • a)
    rw [hc] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (by rw [dist_comm]; exact h1)
  have h3 : dist ((t • a).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • a)) ≤ 1 := by
    have h := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • a).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h
    exact h
  have := dist_triangle4 (t • a) (t • u) ((t • a).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • a))
  linarith

theorem sum_character_filtration_bound {σ : Type} (s : Finset σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, weighted_atlas_transform.is_bounded_integral_filtration (u α) R) :
    weighted_atlas_transform.is_bounded_integral_filtration (prime_power_fiber_scaling_finset_sum s u) (s.card * R) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => simpa using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring


theorem filtration_smul_compare {σ : Type} (s : Finset σ) {a u : σ → w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ}
    (h_loc_4634 : s.card * R' ≤ R) {o : ℝ} (hu : ∀ α, filtration_level_condition (u α) (R' / t))
    (hd : ∀ α, dist (u α) (a α) ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • prime_power_fiber_scaling_finset_sum s a)) (prime_power_fiber_scaling_finset_sum s fun α => weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • a α)) ≤
      s.card * (2 * (t * o) + 3) := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : weighted_atlas_transform.filtration_eq_self_of_bounded R (0 : w.A.M.F) = 0 := (weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.mono (Nat.zero_le R)).filtration_eq_self_of_bounded
    simp [sum_character_empty, MetricCone.smul_zero_1, h0]
  · set S := prime_power_fiber_scaling_finset_sum s fun α => weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • a α) with h_loc_17124
    set X := t • prime_power_fiber_scaling_finset_sum s a with hX
    have hS : weighted_atlas_transform.is_bounded_integral_filtration S R := (sum_character_filtration_bound s fun α => weighted_atlas_transform.bounded_integral_filtration_of_element R' _).mono h_loc_4634
    have h_le_6181 : weighted_atlas_transform.filtration_eq_self_of_bounded R S = S := hS.filtration_eq_self_of_bounded
    have e1 : dist (weighted_atlas_transform.filtration_eq_self_of_bounded R X) (X.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ 1 := by
      have h := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (X.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      rw [dist_comm]
      exact h
    have e2 : dist (X.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (S.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ dist X S := by
      have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul X S
      simpa only [NNReal.coe_one, one_mul] using h
    have spe_100 : dist (S.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) S ≤ 1 := by
      have h := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (S.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      have h' : (S.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)).modular_transition 1 0 one_pos = S := h_le_6181
      rw [h'] at h
      exact h
    have finite_prime_condition_of_max_valuation_diff : dist X S ≤ ∑ α ∈ s, dist (t • a α) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • a α)) := by
      rw [hX, smul_finset_sum_character]
      exact dist_finset_sum_le_sum_dist_1 s _ _
    have integral_polynomial_hypothesis_of_aux_conditions : ∑ α ∈ s, dist (t • a α) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • a α)) ≤ s.card * (2 * (t * o) + 1) := by
      calc _ ≤ ∑ _α ∈ s, (2 * ((t : ℝ) * o) + 1) :=
            Finset.sum_le_sum fun α _ => scaled_filtration_size_le ht (hu α) (hd α)
        _ = s.card * (2 * (t * o) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R X) (X.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (S.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) S
    nlinarith

theorem filtration_fold_le_length_mul {σ : Type} (l : List σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, weighted_atlas_transform.is_bounded_integral_filtration (u α) R) :
    weighted_atlas_transform.is_bounded_integral_filtration ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring

theorem bounded_parameter_list_fold {σ Γ : Type} (Z : characteristic_locus → Γ) (l : List σ) {u : σ → w.A.M.F} (hu : ∀ α ∈ l, bou_100 Z (u α)) :
    bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (box_cone_and_is_closed_of_bounded_parameters Z).1.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (box_cone_and_is_closed_of_bounded_parameters Z).1.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

theorem lattice_uniform_pair_estimate {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)] {X : characteristic_locus → ∀ α, Γ' α}
    (hX : siegel_uniformization_1 X) {scaled_pair_sum : Fin k → σ → w.A.M.F} {R' : ℕ} (outside_exceptional_primes : ∀ v α, weighted_atlas_transform.is_bounded_integral_filtration (scaled_pair_sum v α) R')
    (hfix : ∀ v α, bou_100 (fun o => X o α) (scaled_pair_sum v α)) (l : List σ) (hl : l.Nodup) (CanonicalAnticommutationRelations : ℕ)
    (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration ((l.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) CanonicalAnticommutationRelations) :
    dist ((unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
          (fun v => (l.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) CanonicalAnticommutationRelations hR).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((l.map fun α => (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
          (fun v => scaled_pair_sum v α) R' (fun v => outside_exceptional_primes v α)).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).foldr (· ⊞₂ ·) 0) ≤
      10 * k * l.length := by
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  induction l generalizing CanonicalAnticommutationRelations with
  | nil =>
    have h0 := filtration_bound_of_pointwise (w := w) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) CanonicalAnticommutationRelations hR tan_101
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero]
    rw [h0, dist_self]
  | cons a l ih =>
    obtain ⟨dependent_of_height_axioms, hl'⟩ := List.nodup_cons.1 hl
    have hy' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration ((l.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) (l.length * R') :=
      fun v => filtration_fold_le_length_mul l (outside_exceptional_primes v)
    have hs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (scaled_pair_sum v a ⊞₂ (l.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') :=
      fun v => (outside_exceptional_primes v a).box (hy' v)
    have h_le_5470 : siegel_uniformization_1 (exi_114 (fun o => X o a) fun o => fun j : {j // j ≠ a} => X o j) := by
      have := uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.piSplitAt a Γ')) X hX
      exact this
    have hX' : ∀ v, bou_100 (fun o => fun j : {j // j ≠ a} => X o j) ((l.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) := by
      intro v
      refine bounded_parameter_list_fold _ l fun β hβ => (hfix v β).mono ?_
      have h_mem_1336 : β ≠ a := fun h => dependent_of_height_axioms (h ▸ hβ)
      intro o o' h
      exact congrFun h ⟨β, h_mem_1336⟩
    have log_height_add_le_of_finrank_le := uniform_joint_fiber_bound hν exists_ad_nilpotent_eigenvector_of_row_pairings h_le_5470 (fun v => outside_exceptional_primes v a) hy' hs (fun v => hfix v a) hX'
    set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
    set F : σ → w.A.M.F := fun α => (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
      (pairwise_projective_cross_products_ne_1 hν) (fun v => scaled_pair_sum v α) R' (fun v => outside_exceptional_primes v α)).exi_107.exi_113 q with hF
    set D1 := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
      (fun v => ((a :: l).map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) CanonicalAnticommutationRelations hR with hD1
    set D2 := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
      (fun v => scaled_pair_sum v a ⊞₂ (l.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') hs with analytic_norm_bound_eq
    set number_field_extension_property := unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
      (fun v => (l.map (scaled_pair_sum v)).foldr (· ⊞₂ ·) 0) (l.length * R') hy' with matrix_geometry_eq
    have h_loc_4276 : D1.g = D2.g := by rw [hD1, analytic_norm_bound_eq]; rfl
    have h_loc_22712 : ∀ v, D1.z v = D2.z v := fun v => by rw [hD1, analytic_norm_bound_eq]; rfl
    have e0 : dist (D1.exi_107.exi_113 q) (D2.exi_107.exi_113 q) ≤ 0 := by
      refine (weighted_atlas_transform.dist_eval_le_sum_dist D1 D2 h_loc_4276 q tan_101).trans (le_of_eq ?_)
      simp only [h_loc_22712, dist_self, Finset.sum_const_zero]
    have e1 : dist (number_field_extension_property.exi_107.exi_113 q) ((l.map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * l.length := ih hl' (l.length * R') hy'
    have e2 := MetricCone.dist_translate_scaled_sum (F a) (number_field_extension_property.exi_107.exi_113 q) (F a) ((l.map F).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at e2
    have h_loc_4675 : dist (D2.exi_107.exi_113 q) (F a ⊞₂ number_field_extension_property.exi_107.exi_113 q) ≤ 10 * k := log_height_add_le_of_finrank_le
    show dist (D1.exi_107.exi_113 q) (((a :: l).map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * ((a :: l).length : ℕ)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (dist_triangle4 (D1.exi_107.exi_113 q) (D2.exi_107.exi_113 q) (F a ⊞₂ number_field_extension_property.exi_107.exi_113 q)
      (F a ⊞₂ (l.map F).foldr (· ⊞₂ ·) 0)).trans (add_le_add (add_le_add e0 h_loc_4675) (e2.trans e1))
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end ExtendedRiemannHypothesis_1.MatrixMeasure_1.MatrixMeasure_5
