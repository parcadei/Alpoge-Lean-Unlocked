module
public import P.ExistsAlgebraicallyClosedLift_M39853
public import P.CombineListCons_M38416
public import P.DisjointPrimeFamilyEstimate_M22641
public import P.ConeDistanceSqEqSum_M58749

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem frobenius_scaling_map_pair (x y : W.M.F) :
    TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (x ⊞₂ y) = TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) x ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) y := by
  refine TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_
  rw [TranscendentalParameter.recover_lattice_coordinate, TranscendentalParameter.fiber_add]
  · rw [TranscendentalParameter.recover_lattice_coordinate, TranscendentalParameter.recover_lattice_coordinate]
  · rw [TranscendentalParameter.recover_lattice_coordinate, TranscendentalParameter.recover_lattice_coordinate, TranscendentalParameter.bilinear_form_eq_of_frame]

theorem frobenius_scaling_dist (x y : W.M.F) :
    dist (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) x) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) y) = dist x y := by
  have hn : ∀ z : W.M.F, isi_100 (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) z) = isi_100 z := fun z => by
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (ξ := TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) z) (s := OnePoint.infty), TranscendentalParameter.recover_lattice_coordinate]
  have h := dist_sq_eq_symm_integral (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) x) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) y)
  rw [hn, hn, TranscendentalParameter.bilinear_form_eq_of_frame, ← dist_sq_eq_symm_integral x y] at h
  calc dist (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) x) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) y)
      = √(dist (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) x) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) y) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ = √(dist x y ^ 2) := by rw [h]
    _ = dist x y := Real.sqrt_sq dist_nonneg

theorem frobenius_scaling_zero : TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (0 : W.M.F) = 0 := by
  have h := TranscendentalParameter.filtration_transform_smul (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (z := (0 : W.M.F)) 0
  simpa using h

theorem dist_mul_le (X X' Y Y' : W.M.F) :
    matrix_family_bilinear_form X Y - matrix_family_bilinear_form X' Y' ≤ dist X X' * isi_100 Y + isi_100 X' * dist Y Y' := by
  have h1 := pairing_sub_profile_bound Y X X'
  have h2 := pairing_sub_profile_bound X' Y Y'
  rw [matrix_family_pairing_comm Y X, matrix_family_pairing_comm Y X'] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).2
  linarith

theorem frobenius_scaling_matrix_map {α : Type} (m : List α) (x : α → W.M.F) (ξ : scalar_extension_condition_1 p W.M) :
    (m.map fun k => matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (x k)) ξ).sum ≤
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) ((m.map x).foldr (· ⊞₂ ·) 0)) ξ := by
  induction m with
  | nil => simp [frobenius_scaling_zero]
  | cons a m ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [frobenius_scaling_map_pair]
    have h := pairing_box_add_of_opposite ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (x a))
      (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) ((m.map x).foldr (· ⊞₂ ·) 0))
    rw [matrix_family_pairing_comm ξ, matrix_family_pairing_comm ξ, matrix_family_pairing_comm ξ] at h
    linarith

theorem exists_sign_order_approximation (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {σ : SignOrderData r}
    (hσ : sign_order_condition_1 n σ) (h_loc_2414 : prime_sign_condition p σ) {J : Type} [Fintype J] (y : J → SignOrderData r) (hy : ∀ j, sign_order_condition_1 n (y j))
    {δ : ℝ} (hδ : 0 < δ) : Nonempty (ThetaMeasureExtension S n σ Z y δ) := by
  classical
  have hloc : Loc Z := int_109.1
  have h_loc_6445 : ∀ {b : SignOrderData r}, sign_order_condition_1 n b → ∀ v w : marked_geometric_fiber, isi_100 (optional_residue_weight S n b Z v) = isi_100 (optional_residue_weight S n b Z w) := by
    intro b hb v w
    have h1 := pairing_residue_weights S hb hb int_109 v
    have h2 := pairing_residue_weights S hb hb int_109 w
    rw [pairing_self_eq_norm_sq] at h1 h2
    have h3 := h1.trans h2.symm
    calc isi_100 (optional_residue_weight S n b Z v) = √(isi_100 (optional_residue_weight S n b Z v) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
      _ = √(isi_100 (optional_residue_weight S n b Z w) ^ 2) := by rw [h3]
      _ = isi_100 (optional_residue_weight S n b Z w) := Real.sqrt_sq (matrix_norm_nonneg _)
  have h_loc_23419 : sign_order_condition_1 n (σ ∘ Fin.rev) := fun i => hσ (Fin.rev i)
  set h_loc_10130 : ℝ := isi_100 (optional_residue_weight S n σ Z none) with h_loc_2928
  set h_loc_21669 : ℝ := isi_100 (optional_residue_weight S n (σ ∘ Fin.rev) Z none) with h_le_5217
  set matrix_mul_basepoint_eq_zero : ℝ := ∑ j, isi_100 (optional_residue_weight S n (y j) Z none) with h_loc_19519
  have h_le_4285 : 0 ≤ h_loc_10130 := matrix_norm_nonneg _
  have h_le_3511 : 0 ≤ h_loc_21669 := matrix_norm_nonneg _
  have h_ne_zero_1159 : 0 ≤ matrix_mul_basepoint_eq_zero := Finset.sum_nonneg fun j _ => matrix_norm_nonneg _
  have hny : ∀ j (v : marked_geometric_fiber), isi_100 (optional_residue_weight S n (y j) Z v) ≤ matrix_mul_basepoint_eq_zero := fun j v => by
    rw [h_loc_6445 (hy j) v none]
    exact Finset.single_le_sum (f := fun j => isi_100 (optional_residue_weight S n (y j) Z none)) (fun j _ => matrix_norm_nonneg _)
      (Finset.mem_univ j)
  obtain ⟨matrix_constraint_submodule, h_arg_10167, h_le_6180⟩ := exists_sign_weight_comparison_constant p n r
  obtain ⟨PrimitiveIdempotentData, h_arg_163, h_loc_6184⟩ := exists_sign_measure_comparison_constant p n r
  set M : ℝ := matrix_constraint_submodule + PrimitiveIdempotentData + 2 * h_loc_10130 + h_loc_21669 + 2 * matrix_mul_basepoint_eq_zero + 4 with hM
  have first_period_eq : 0 < M := by rw [hM]; linarith
  set δ₀ : ℝ := min 1 ((δ / M) ^ 2) with hδ₀
  have h_lt_1014 : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hδ first_period_eq) 2)
  set ε : ℝ := √δ₀ with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have congruent_one_pow : ε ≤ 1 := by
    rw [hε, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have h_le_2164 : ε * M ≤ δ := by
    have h : ε ≤ δ / M := by
      rw [hε]
      calc √δ₀ ≤ √((δ / M) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = δ / M := Real.sqrt_sq (div_pos hδ first_period_eq).le
    calc ε * M ≤ δ / M * M := mul_le_mul_of_nonneg_right h first_period_eq.le
      _ = δ := div_mul_cancel₀ _ first_period_eq.ne'
  have aev_102 : ∀ x, x ≤ M → ε * x ≤ δ := fun x hx => (mul_le_mul_of_nonneg_left hx hε0).trans h_le_2164
  have h_loc_6186 : ε * ε ≤ ε := mul_le_of_le_one_right hε0 congruent_one_pow
  let a : Option J → SignOrderData r := fun o => o.elim σ y
  have ha : ∀ o, sign_order_condition_1 n (a o) := by
    rintro (_ | j)
    · exact hσ
    · exact hy j
  obtain ⟨ι, hι, U, μ, hUp, pairwise_disjoint_1, -, hμU, happ⟩ := witt_matrix_estimate (p := p) hW a ha h_lt_1014
  have h_loc_6669 : ∀ k, MeasurableSet (U k) := fun k => (hUp k).1.measurableSet
  have hUI : ∀ k, U k ⊆ ima_100 p := fun k => (hUp k).2.1
  have h_le_5281 : ∀ k, μ k ∈ ima_100 p := fun k => hUI k (hμU k)
  set cf : Option J → ι → Fin (r + 1) → ℕ → ℝ≥0 := fun o k => projective_coefficient (a o) (μ k) with hcf
  have h_loc_6340 : ∀ o k, coefficient_level_condition n (cf o k) := fun o k => projective_coefficient_level_condition (ha o) (μ k)
  set l : List ι := (Finset.univ : Finset ι).toList with hl
  have h_loc_9011 : l.Nodup := Finset.nodup_toList _
  have h_ne_230 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k') := fun k _ k' _ h => pairwise_disjoint_1 h
  have h_loc_23778 : ∀ e : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, coefficient_level_condition n (e k)) → sign_order_condition_1 n (sign_order_data_of_list l e U) := fun e he =>
    sign_order_data_of_list_spec l (fun k _ => he k) (fun k _ => h_loc_6669 k) (fun k _ => hUI k)
  have h_loc_17754 : ∀ e : Fin (r + 1) → ℕ → ℝ≥0, coefficient_level_condition n e → ∀ k, sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero e (U k)) := fun e he k =>
    restriction_condition_of_measurable he (h_loc_6669 k) (hUI k)
  have h_loc_14233 : ∀ {β : Type} [AddCommMonoid β] (s : Finset ι) (f : ι → β),
      (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  have h_loc_4255 : ∀ (s : Finset ι) (f : ι → ℝ), (s.toList.map f).sum = ∑ k ∈ s, f k := fun s f => h_loc_14233 s f
  have h_loc_12723 : ∀ o, ∑ i, com_125.Cone.subspace_comparison p n (a o i) (sign_order_data_of_list l (cf o) U i) ≤ δ₀ := fun o => by
    have h := happ o
    have e : ∀ i, sign_order_data_of_list l (cf o) U i = ∑ k, eq_zero_of_forall_lie_eq_zero (cf o k) (U k) i := fun i => by
      show ((l.map fun k => eq_zero_of_forall_lie_eq_zero (cf o k) (U k)).sum) i = _
      rw [hl, h_loc_14233, Finset.sum_apply]
    simp only [e]
    exact h
  have hdist : ∀ o (v : marked_geometric_fiber), dist (optional_residue_weight S n (a o) Z v) (optional_residue_weight S n (sign_order_data_of_list l (cf o) U) Z v) ≤ ε := fun o v => by
    have h := cone_distance_sq_eq_sum S int_109 (ha o) (h_loc_23778 _ (h_loc_6340 o)) v
    calc dist (optional_residue_weight S n (a o) Z v) (optional_residue_weight S n (sign_order_data_of_list l (cf o) U) Z v)
        = √(dist (optional_residue_weight S n (a o) Z v) (optional_residue_weight S n (sign_order_data_of_list l (cf o) U) Z v) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ = √(∑ i, com_125.Cone.subspace_comparison p n (a o i) (sign_order_data_of_list l (cf o) U i)) := by rw [h]
      _ ≤ ε := Real.sqrt_le_sqrt (h_loc_12723 o)
  have hdiag : ∀ e e' : ι → Fin (r + 1) → ℕ → ℝ≥0, (∀ k, coefficient_level_condition n (e k)) → (∀ k, coefficient_level_condition n (e' k)) →
      sign_order_distance p n (sign_order_data_of_list l e U) (sign_order_data_of_list l e' U) = ∑ k, sign_order_distance p n (eq_zero_of_forall_lie_eq_zero (e k) (U k)) (eq_zero_of_forall_lie_eq_zero (e' k) (U k)) := by
    intro e e' he lie_bracket_eq_zero_of_ne
    rw [sign_order_distance_bound l (fun k _ => he k) (fun k _ => h_loc_6669 k) (fun k _ => hUI k) (h_loc_23778 e' lie_bracket_eq_zero_of_ne), hl, h_loc_4255]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sign_order_distance_bound_1 l (fun k _ => lie_bracket_eq_zero_of_ne k) (fun k _ => h_loc_6669 k) (fun k _ => hUI k) (h_loc_17754 _ (he k) k), hl,
      h_loc_4255]
    refine Finset.sum_eq_single k (fun k' _ hk' => residue_distance_zero (pairwise_disjoint_1 (Ne.symm hk')) _ _) (by simp)
  have h_loc_18428 : ∀ k, ∃ F : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → scalar_extension_condition_1 p W.M,
      (∀ v₀ c, coefficient_level_condition n c → FixedResidueParameters S n (U k) Z v₀ c (F v₀ c)) ∧
      ∀ v₀ c h_arg_9546 c', coefficient_level_condition n c → coefficient_level_condition n c' → prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c' (U k)) →
        matrix_family_bilinear_form (F v₀ c) (F h_arg_9546 c') = sign_order_distance p n (eq_zero_of_forall_lie_eq_zero c (U k)) (eq_zero_of_forall_lie_eq_zero c' (U k)) := fun k => by
    obtain ⟨lam, ok⟩ := (hUp k).2.2
    exact exists_integer_filtration S hW (hUp k).1 (hUI k) ok int_109 hn
  choose F h_loc_6618 hFi using h_loc_18428
  set c : ι → Fin (r + 1) → ℕ → ℝ≥0 := cf none with hc
  have h_mem_2316 : ∀ k, prime_sign_condition p (eq_zero_of_forall_lie_eq_zero (c k) (U k)) := fun k => projective_coefficient_restriction_bound h_loc_2414 (h_le_5281 k) (U k)
  set T : ι → scalar_extension_condition_1 p W.M := fun k => F k 0 (c k) with hT
  have h_loc_10696 : ∀ k, FixedResidueParameters S n (U k) Z 0 (c k) (T k) := fun k => h_loc_6618 k 0 (c k) (h_loc_6340 none k)
  obtain ⟨hfin, con_105, hfix, h_loc_24587, h_arg_4126⟩ := sign_order_list_of_disjoint_opens S int_109 l h_loc_9011 (fun k _ => (hUp k).1) (fun k _ => hUI k)
    h_ne_230 (fun k _ => h_loc_6340 none k) (fun k _ => h_mem_2316 k) (fun k _ => h_loc_10696 k)
  set η := combine_list l T with hη
  have h_loc_3957 : ∀ ξ : scalar_extension_condition_1 p W.M, ∑ k, matrix_family_bilinear_form ξ (T k) ≤ matrix_family_bilinear_form ξ η := fun ξ => by
    have h := h_arg_4126 ξ
    rwa [hl, h_loc_4255] at h
  have h_loc_18580 : ∀ k (u : W.M.F), admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) (T k) := fun k => (h_loc_10696 k).pos
  have h_lt_154 : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η := fun u hu =>
    (Finset.sum_nonneg fun k _ => h_loc_18580 k u hu).trans (h_loc_3957 _)
  have h_loc_13935 : isi_100 η ≤ h_loc_10130 + ε := by
    have h1 : dist (optional_residue_weight S n σ Z none) (optional_residue_weight S n (sign_order_data_of_list l c U) Z none) ≤ ε := hdist none none
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 (ξ := η) (s := marked_geometric_fiber.field_range_le_of_ratios_generate p none), h_loc_24587 none]
    have h2 := dist_triangle (optional_residue_weight S n (sign_order_data_of_list l c U) Z none) (optional_residue_weight S n σ Z none) 0
    have e1 : isi_100 (optional_residue_weight S n (sign_order_data_of_list l c U) Z none) = dist (optional_residue_weight S n (sign_order_data_of_list l c U) Z none) 0 := rfl
    have e2 : h_loc_10130 = dist (optional_residue_weight S n σ Z none) 0 := rfl
    rw [dist_comm] at h1
    linarith
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ (e : Fin (r + 1) → ℕ → ℝ≥0), coefficient_level_condition n e → ∀ k (v : marked_geometric_fiber), admissible_parameter (optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero e (U k)) Z v) :=
    fun e he k v => (bounded_optional_residue_weight S (h_loc_17754 e he k) int_109 v).parameter_condition_of_local hloc
  have h_loc_466 : ∀ (b b' : SignOrderData r), sign_order_condition_1 n b → sign_order_condition_1 n b' → ∀ j,
      sign_order_distance p n (y j) b - sign_order_distance p n (sign_order_data_of_list l (cf (some j)) U) b' ≤
        ε * isi_100 (optional_residue_weight S n b Z none) + (matrix_mul_basepoint_eq_zero + ε) * dist (optional_residue_weight S n b Z none) (optional_residue_weight S n b' Z none) := by
    intro b b' hb hb' j
    rw [← pairing_residue_weights S (hy j) hb int_109 none, ← pairing_residue_weights S (h_loc_23778 _ (h_loc_6340 (some j))) hb' int_109 none]
    have h1 := dist_mul_le (optional_residue_weight S n (y j) Z none) (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z none)
      (optional_residue_weight S n b Z none) (optional_residue_weight S n b' Z none)
    have h2 : dist (optional_residue_weight S n (y j) Z none) (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z none) ≤ ε := hdist (some j) none
    have h3 : isi_100 (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z none) ≤ matrix_mul_basepoint_eq_zero + ε := by
      have h4 := dist_triangle (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z none) (optional_residue_weight S n (y j) Z none) 0
      have e1 : isi_100 (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z none) =
          dist (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z none) 0 := rfl
      have e2 : isi_100 (optional_residue_weight S n (y j) Z none) = dist (optional_residue_weight S n (y j) Z none) 0 := rfl
      rw [dist_comm] at h2
      linarith [hny j none]
    have h5 := mul_le_mul_of_nonneg_right h2 (matrix_norm_nonneg (optional_residue_weight S n b Z none))
    have abv_100 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := optional_residue_weight S n b Z none) (y := optional_residue_weight S n b' Z none))
    linarith
  refine ⟨⟨η, hfin, hfix, ?_, h_lt_154, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro v
    have h1 : dist (optional_residue_weight S n σ Z v) (optional_residue_weight S n (sign_order_data_of_list l c U) Z v) ≤ ε := hdist none v
    have h2 : η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (v.exists_multiple_of_eigenvalue_mem p)) = optional_residue_weight S n (sign_order_data_of_list l c U) Z v := h_loc_24587 v
    rw [h2, dist_comm]
    exact h1.trans ((le_mul_of_one_le_right hε0 (by rw [hM]; linarith)).trans h_le_2164)
  ·
    intro B
    have h1 := h_loc_3957 (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W))
    have h2 : ∑ k, -sign_weight p n (eq_zero_of_forall_lie_eq_zero (c k) (U k)) ≤ ∑ k, matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) (T k) :=
      Finset.sum_le_sum fun k _ => (h_loc_10696 k).neg B
    have h3 : sign_weight p n (sign_order_data_of_list l c U) = ∑ k, sign_weight p n (eq_zero_of_forall_lie_eq_zero (c k) (U k)) := by
      rw [sign_weight_list_eq_sum l (fun k _ => h_loc_6340 none k) (fun k _ => h_loc_6669 k) (fun k _ => hUI k), hl, h_loc_4255]
    have h4 := h_le_6180 (sign_order_data_of_list l c U) σ (h_loc_23778 _ (h_loc_6340 none)) hσ
    have h5 : √(∑ i, com_125.Cone.subspace_comparison p n (σ i) (sign_order_data_of_list l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_loc_12723 none)
    have abv_100 := mul_le_mul_of_nonneg_left h5 h_arg_10167
    have h7 := aev_102 matrix_constraint_submodule (by rw [hM]; linarith)
    rw [Finset.sum_neg_distrib] at h2
    linarith
  ·
    have h1 : ∑ k, (T k).coefficient_bound_of_algebraic_independence ≤ ∑ k, sign_order_measure p n (eq_zero_of_forall_lie_eq_zero (c k) (U k)) :=
      Finset.sum_le_sum fun k _ => (h_loc_10696 k).dg (h_mem_2316 k).1
    have h0 : (l.map fun k => (T k).coefficient_bound_of_algebraic_independence).sum = ∑ k, (T k).coefficient_bound_of_algebraic_independence := by rw [hl, h_loc_4255]
    have h3 : sign_order_measure p n (sign_order_data_of_list l c U) = ∑ k, sign_order_measure p n (eq_zero_of_forall_lie_eq_zero (c k) (U k)) := by
      rw [sign_measure_list_eq_sum l (fun k _ => h_loc_6340 none k) (fun k _ => h_loc_6669 k) (fun k _ => hUI k), hl, h_loc_4255]
    have h4 := h_loc_6184 (sign_order_data_of_list l c U) σ (h_loc_23778 _ (h_loc_6340 none)) hσ
    have h5 : √(∑ i, com_125.Cone.subspace_comparison p n (σ i) (sign_order_data_of_list l c U i)) ≤ ε := Real.sqrt_le_sqrt (h_loc_12723 none)
    have abv_100 := mul_le_mul_of_nonneg_left h5 h_arg_163
    have h7 := aev_102 PrimitiveIdempotentData (by rw [hM]; linarith)
    rw [h0] at con_105
    linarith
  ·
    intro j h_loc_19363 v
    have h_loc_10630 : ∀ k, denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) := fun k => projective_coefficient_condition h_loc_19363 (h_le_5281 k) (U k)
    have h_loc_7458 : dist (optional_residue_weight S n (y j) Z v) (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    have h1 : matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z v)) η -
        matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (y j) Z v)) η ≤ isi_100 η * ε := by
      have h := pairing_sub_profile_bound η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z v))
        (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (optional_residue_weight S n (y j) Z v))
      rw [frobenius_scaling_dist, matrix_family_pairing_comm η, matrix_family_pairing_comm η, dist_comm] at h
      have h' := (abs_le.1 h).2
      have h'' := mul_le_mul_of_nonneg_left h_loc_7458 (matrix_norm_nonneg η)
      linarith
    have h_loc_4764 := optional_residue_weight_formula S int_109 l (fun k _ => h_loc_6340 (some j) k) (fun k _ => h_loc_6669 k) (fun k _ => hUI k) v
    have h2 : ∀ k, sign_order_pairing p n (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) (eq_zero_of_forall_lie_eq_zero (c k) (U k)) ≤
        matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z v)) (T k) := fun k => by
      rw [h_loc_4764]
      refine le_trans ?_ (frobenius_scaling_matrix_map l (fun k' => optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero (cf (some j) k') (U k')) Z v) (T k))
      rw [hl, h_loc_4255]
      have hg := (h_loc_10696 k).gen (h_mem_2316 k).1 (cf (some j) k) (h_loc_6340 (some j) k) (h_loc_10630 k) v
      rw [← hg]
      exact Finset.single_le_sum
        (f := fun k' => matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero (cf (some j) k') (U k')) Z v)) (T k))
        (fun k' _ => h_loc_18580 k _ (exists_ad_nilpotent_eigenvector_of_row_pairings _ (h_loc_6340 (some j) k') k' v)) (Finset.mem_univ k)
    have h3 := h_loc_3957 (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z v))
    have h4 : sign_order_pairing p n (sign_order_data_of_list l (cf (some j)) U) (sign_order_data_of_list l c U) =
        ∑ k, sign_order_pairing p n (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) (eq_zero_of_forall_lie_eq_zero (c k) (U k)) := by
      have h_loc_16502 : ∀ k, coefficient_level_condition n (c k ∘ Fin.rev) := fun k =>
        ⟨fun i => (h_loc_6340 none k).1 (Fin.rev i), fun i m hm => (h_loc_6340 none k).2 (Fin.rev i) m hm⟩
      show sign_order_distance p n (sign_order_data_of_list l (cf (some j)) U) (sign_order_data_of_list l c U ∘ Fin.rev) = _
      rw [sign_order_list_comp_rev, hdiag _ _ (h_loc_6340 (some j)) h_loc_16502]
      rfl
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    have h_loc_12697 : sign_order_condition_1 n (sign_order_data_of_list l c U ∘ Fin.rev) := fun i => h_loc_23778 _ (h_loc_6340 none) (Fin.rev i)
    have abv_100 := h_loc_466 (σ ∘ Fin.rev) (sign_order_data_of_list l c U ∘ Fin.rev) h_loc_23419 h_loc_12697 j
    rw [← h_le_5217] at abv_100
    have h7 : dist (optional_residue_weight S n (σ ∘ Fin.rev) Z none) (optional_residue_weight S n (sign_order_data_of_list l c U ∘ Fin.rev) Z none) ≤ ε := by
      have h := cone_distance_sq_eq_sum S int_109 h_loc_23419 h_loc_12697 none
      have e : ∑ i, com_125.Cone.subspace_comparison p n ((σ ∘ Fin.rev) i) ((sign_order_data_of_list l c U ∘ Fin.rev) i) =
          ∑ i, com_125.Cone.subspace_comparison p n (σ i) (sign_order_data_of_list l c U i) :=
        Equiv.sum_comp Fin.revPerm (fun i => com_125.Cone.subspace_comparison p n (σ i) (sign_order_data_of_list l c U i))
      calc dist (optional_residue_weight S n (σ ∘ Fin.rev) Z none) (optional_residue_weight S n (sign_order_data_of_list l c U ∘ Fin.rev) Z none)
          = √(dist (optional_residue_weight S n (σ ∘ Fin.rev) Z none) (optional_residue_weight S n (sign_order_data_of_list l c U ∘ Fin.rev) Z none) ^ 2) :=
            (Real.sqrt_sq dist_nonneg).symm
        _ = √(∑ i, com_125.Cone.subspace_comparison p n (σ i) (sign_order_data_of_list l c U i)) := by rw [h, e]
        _ ≤ ε := Real.sqrt_le_sqrt (h_loc_12723 none)
    have h_loc_9582 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ matrix_mul_basepoint_eq_zero + ε)
    have h_loc_102 := mul_le_mul_of_nonneg_right h_loc_13935 hε0
    have hlo_156 := aev_102 (h_loc_21669 + matrix_mul_basepoint_eq_zero + h_loc_10130 + 2) (by rw [hM]; linarith)
    show sign_order_pairing p n (y j) σ - δ ≤ _
    have e1 : sign_order_pairing p n (y j) σ = sign_order_distance p n (y j) (σ ∘ Fin.rev) := rfl
    have e2 : sign_order_pairing p n (sign_order_data_of_list l (cf (some j)) U) (sign_order_data_of_list l c U) =
        sign_order_distance p n (sign_order_data_of_list l (cf (some j)) U) (sign_order_data_of_list l c U ∘ Fin.rev) := rfl
    rw [e1]
    rw [e2] at h4
    linarith
  ·
    intro j weight_difference_bound v wed_100
    show sign_order_distance p n (y j) σ - δ ≤ TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p v) (optional_residue_weight S n (y j) Z v) η
    have h_ne_zero_743 : ∀ k, c k ≠ 0 → sign_order_weight_condition p (recursive_weight_bound (U k)) (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) := fun k hk => by
      apply projective_restriction_successor_bound (h_le_5281 k)
      intro i m
      apply weight_difference_bound i m (μ k) (h_le_5281 k)
      by_contra eva_108
      simp only [not_exists, ne_eq, not_not] at eva_108
      apply hk
      funext i' m'
      show σ i' m' (μ k) / (μ k).toNNReal = 0
      rw [eva_108 i' m', zero_div]
    have hτ : ∀ (v' : ℤ) k, sign_order_distance p n (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) (eq_zero_of_forall_lie_eq_zero (c k) (U k)) ≤ matrix_family_bilinear_form (F k v' (cf (some j) k)) η :=
      fun v' k => by
        have h1 := h_loc_3957 (F k v' (cf (some j) k))
        have h2 : ∀ k', 0 ≤ matrix_family_bilinear_form (F k v' (cf (some j) k)) (T k') := fun k' =>
          pairing_nonneg_of_specialization hloc (h_loc_6618 k v' (cf (some j) k) (h_loc_6340 (some j) k)).fix (h_loc_18580 k')
        have h3 := Finset.single_le_sum (f := fun k' => matrix_family_bilinear_form (F k v' (cf (some j) k)) (T k'))
          (fun k' _ => h2 k') (Finset.mem_univ k)
        have h4 := hFi k v' (cf (some j) k) 0 (c k) (h_loc_6340 (some j) k) (h_loc_6340 none k) (h_mem_2316 k)
        have h5 : matrix_family_bilinear_form (F k v' (cf (some j) k)) (T k) = sign_order_distance p n (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) (eq_zero_of_forall_lie_eq_zero (c k) (U k)) := h4
        linarith
    set P : Finset ι := Finset.univ.filter fun k => c k ≠ 0 with hP
    set Q : Finset ι := Finset.univ.filter fun k => ¬ c k ≠ 0 with hQ
    have hPc : ∀ k ∈ P.toList, c k ≠ 0 := fun k hk => (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
    have h_le_4402 : ∑ k ∈ P, sign_order_distance p n (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) (eq_zero_of_forall_lie_eq_zero (c k) (U k)) ≤
        TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p v) (optional_residue_weight S n (sign_order_data_of_list P.toList (cf (some j)) U) Z v) η := by
      rcases v with _ | v'
      · have hfy := wed_100 rfl
        have h_loc_10630 : ∀ k, denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) := fun k => projective_coefficient_condition hfy (h_le_5281 k) (U k)
        have h := disjoint_prime_family_uniform_bound S hW int_109 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => pairwise_disjoint_1 h) (fun k _ => h_loc_6340 (some j) k) (fun k _ => h_loc_10630 k)
          (fun k hk => h_ne_zero_743 k (hPc k hk)) (v := 0) (τ := fun k => F k 0 (cf (some j) k))
          (fun k _ => h_loc_6618 k 0 (cf (some j) k) (h_loc_6340 (some j) k)) hfin
        rw [h_loc_4255] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ 0 k) h
      · have h := disjoint_prime_family_estimate S hW int_109 P.toList (Finset.nodup_toList _) (fun k _ => (hUp k).1)
          (fun k _ => hUI k) (fun k _ k' _ h => pairwise_disjoint_1 h) (fun k _ => h_loc_6340 (some j) k)
          (fun k hk => h_ne_zero_743 k (hPc k hk)) (v := v') (τ := fun k => F k v' (cf (some j) k))
          (fun k _ => h_loc_6618 k v' (cf (some j) k) (h_loc_6340 (some j) k)) hfin
        rw [h_loc_4255] at h
        exact le_trans (Finset.sum_le_sum fun k _ => hτ v' k) h
    have hsplit : sign_order_data_of_list l (cf (some j)) U = sign_order_data_of_list P.toList (cf (some j)) U + sign_order_data_of_list Q.toList (cf (some j)) U := by
      simp only [sign_order_data_of_list]
      rw [hl, h_loc_14233, h_loc_14233, h_loc_14233]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h_loc_7426 : ∀ s : Finset ι, sign_order_condition_1 n (sign_order_data_of_list s.toList (cf (some j)) U) := fun s =>
      sign_order_data_of_list_spec _ (fun k _ => h_loc_6340 (some j) k) (fun k _ => h_loc_6669 k) (fun k _ => hUI k)
    have h_le_7061 := h_loc_7426 P
    have h_loc_21966 := h_loc_7426 Q
    have log_height_add_le_of_finrank_le := optional_residue_weight_add_1 S h_le_7061 h_loc_21966 int_109 v
    have height_bound_scaled_monomial := TranscendentalParameter.estimate_add_limit_le_translate (ξ := η) (s := marked_geometric_fiber.field_range_le_of_ratios_generate p v) (z := optional_residue_weight S n (sign_order_data_of_list P.toList (cf (some j)) U) Z v)
      (z' := optional_residue_weight S n (sign_order_data_of_list Q.toList (cf (some j)) U) Z v)
    have h_lt_421 := h_lt_154 _ ((bounded_optional_residue_weight S h_loc_21966 int_109 v).parameter_condition_of_local hloc)
    rw [← log_height_add_le_of_finrank_le, ← hsplit] at height_bound_scaled_monomial
    have h_loc_12449 : ∑ k ∈ P, sign_order_distance p n (eq_zero_of_forall_lie_eq_zero (cf (some j) k) (U k)) (eq_zero_of_forall_lie_eq_zero (c k) (U k)) =
        sign_order_distance p n (sign_order_data_of_list l (cf (some j)) U) (sign_order_data_of_list l c U) := by
      rw [hdiag _ _ (h_loc_6340 (some j)) (h_loc_6340 none), hP]
      refine Finset.sum_filter_of_ne fun k _ eva_108 => ?_
      intro h_loc_24255
      apply eva_108
      rw [h_loc_24255]
      simp [sign_order_distance, com_125.Cone.sum_100, eq_zero_of_forall_lie_eq_zero, pri_101, com_125.mat_100]
    have hlip := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := η) (s := marked_geometric_fiber.field_range_le_of_ratios_generate p v) (z := optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z v)
      (z' := optional_residue_weight S n (y j) Z v)
    have h_loc_7458 : dist (optional_residue_weight S n (y j) Z v) (optional_residue_weight S n (sign_order_data_of_list l (cf (some j)) U) Z v) ≤ ε := hdist (some j) v
    rw [dist_comm] at hlip
    have hm1 := mul_le_mul_of_nonneg_right h_loc_7458 (matrix_norm_nonneg η)
    have par_101 := mul_le_mul_of_nonneg_left h_loc_13935 hε0
    have abv_100 := h_loc_466 σ (sign_order_data_of_list l c U) hσ (h_loc_23778 _ (h_loc_6340 none)) j
    rw [← h_loc_2928] at abv_100
    have h7 : dist (optional_residue_weight S n σ Z none) (optional_residue_weight S n (sign_order_data_of_list l c U) Z none) ≤ ε := hdist none none
    have h_loc_9582 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ matrix_mul_basepoint_eq_zero + ε)
    have hlo_156 := aev_102 (2 * h_loc_10130 + matrix_mul_basepoint_eq_zero + 2) (by rw [hM]; linarith)
    linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
