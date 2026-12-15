import P.Curves_M28213

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition

variable {k d : ℕ}

private lemma monic_specialization_coeff (b : Fin d → ℂ) (n : ℕ) :
    (monic_of_monic_specializations b).coeff n = if h : n < d then b ⟨n, h⟩ else if n = d then 1 else 0 := by
  simp only [monic_of_monic_specializations, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < d
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [h, h.ne]
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (Fin.ext hn.symm) hi
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro i _
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (hn ▸ i.2) h

private lemma nat_degree_monic_specialization (b : Fin d → ℂ) : (monic_of_monic_specializations b).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h1 : ¬N < d := by omega
    have h2 : N ≠ d := by omega
    simp [monic_specialization_coeff, h1, h2]
  · apply le_natDegree_of_ne_zero
    simp [monic_specialization_coeff]

private lemma monic_scale_eq_scale_roots (κ : ℂ) (u : GaloisEquivariantPlaneData k d) :
    monic_of_monic_specializations (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).2 = (monic_of_monic_specializations u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, nat_degree_monic_specialization, monic_specialization_coeff, monic_specialization_coeff]
  split_ifs with h h'
  · simp only [GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale]
    rw [← pow_mul]
    ring
  · simp [h']
  · simp

private lemma nat_degree_plane_polynomial_1 (u : GaloisEquivariantPlaneData k d) (T : ℂ) : (u.F T).natDegree = k := by
  have hle : (u.F T).natDegree ≤ k := by
    unfold GaloisEquivariantPlaneData.F
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le _) (by simp))) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans p.1.2.is_lt.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp only [GaloisEquivariantPlaneData.F, coeff_add, coeff_sub, coeff_X_pow_self, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun p _ => by simp [p.1.2.is_lt.ne']]
    simp [hk.ne']

private lemma weighted_monomial_substitution (κ x T Z : ℂ) {a b e : ℕ} (h : e + (a * k + b * (k + 1)) = k * (k + 1)) :
    κ ^ e * x * (κ ^ k * T) ^ a * (κ ^ (k + 1) * Z) ^ b = (κ ^ (k + 1)) ^ k * (x * T ^ a * Z ^ b) := by
  rw [← pow_mul, mul_comm (k + 1) k, ← h]
  ring

private lemma eval_scaled_plane (κ T Z : ℂ) (u : GaloisEquivariantPlaneData k d) :
    eval (κ ^ (k + 1) * Z) ((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).F (κ ^ k * T)) = (κ ^ (k + 1)) ^ k * eval Z (u.F T) := by
  simp only [GaloisEquivariantPlaneData.F, GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_finsetSum, eval_mul]
  rw [mul_add ((κ ^ (k + 1)) ^ k), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => weighted_monomial_substitution _ _ _ _ (Nat.sub_add_cancel p.2.le)

private lemma weighted_scale_eval {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) (T : ℂ) :
    (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  refine Polynomial.funext fun W => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z, W = κ ^ (k + 1) * Z := ⟨W / κ ^ (k + 1), by field_simp⟩
  rw [eval_scaled_plane, scaleRoots_eval_mul, nat_degree_plane_polynomial_1]

private lemma scale_roots_separable_iff {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable ↔ p.Separable := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hq : p.scaleRoots s ≠ 0 := scaleRoots_ne_zero hp s
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits hp (IsAlgClosed.splits _), roots_scaleRoots _ (IsUnit.mk0 _ hs)]
  exact Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)

private lemma is_root_scale_roots_iff {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) (Y : ℂ) :
    (p.scaleRoots s).IsRoot (s * Y) ↔ p.IsRoot Y := by
  simp [IsRoot, scaleRoots_eval_mul, hs]

private def complex_plane_pair_homeomorph (k : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Homeomorph.mulLeft₀ (κ ^ k) (pow_ne_zero _ hκ)).prodCongr
    (Homeomorph.mulLeft₀ (κ ^ (k + 1)) (pow_ne_zero _ hκ))

private lemma weighted_homeomorph_apply {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    complex_plane_pair_homeomorph k hκ z = (κ ^ k * z.1, κ ^ (k + 1) * z.2) := rfl

private lemma mem_affine_locus_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) (O : Set ℂ) (z : ℂ × ℂ) :
    complex_plane_pair_homeomorph k hκ z ∈ (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).has_100 O ↔ z ∈ u.has_100 ((κ ^ k * ·) ⁻¹' O) := by
  obtain ⟨T, Y⟩ := z
  simp only [weighted_homeomorph_apply, GaloisEquivariantPlaneData.has_100, Set.mem_ofPred_eq, mem_preimage]
  rw [weighted_scale_eval hκ, scale_roots_separable_iff (pow_ne_zero _ hκ), is_root_scale_roots_iff (pow_ne_zero _ hκ)]

private lemma scaled_curve_eq_image {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) (O : Set ℂ) :
    (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).has_100 O = complex_plane_pair_homeomorph k hκ '' u.has_100 ((κ ^ k * ·) ⁻¹' O) := by
  ext w
  constructor
  · intro hw
    refine ⟨(complex_plane_pair_homeomorph k hκ).symm w, ?_, (complex_plane_pair_homeomorph k hκ).apply_symm_apply w⟩
    rw [← mem_affine_locus_scale_iff hκ, Homeomorph.apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (mem_affine_locus_scale_iff hκ u O z).2 hz

private lemma preimage_punctured_ball_mul {a : ℂ} (ha : a ≠ 0) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' (ball (a * β) r \ {a * β}) = ball β (r / ‖a‖) \ {β} := by
  ext T
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, ← mul_sub, norm_mul,
    mul_right_inj' ha, lt_div_iff₀ ha', mul_comm ‖a‖]

private lemma card_connected_components_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨h.continuous.connectedComponentsMap, h.symm.continuous.connectedComponentsMap,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.apply_symm_apply]

private lemma card_connected_components_image (e : ℂ × ℂ ≃ₜ ℂ × ℂ) (A : Set (ℂ × ℂ)) :
    Nat.card (ConnectedComponents (e '' A)) = Nat.card (ConnectedComponents A) :=
  (card_connected_components_homeomorph (e.image A)).symm

private lemma eventually_div_right_iff_1 {c : ℝ} (hc : 0 < c) (P : ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P (r / c)) ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  have height_ratio_le : Tendsto (· / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => div_pos hr hc⟩
    exact ((continuous_id.div_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (· * c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => mul_pos hr hc⟩
    exact ((continuous_id.mul_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    filter_upwards [hmul.eventually h] with r hr
    simpa [mul_div_cancel_right₀ r hc.ne'] using hr
  · intro h
    exact height_ratio_le.eventually h

private lemma analytic_order_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) (β : ℂ) (n : ℕ) :
    (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).analytic_order_condition_2 (κ ^ k * β) n ↔ u.analytic_order_condition_2 β n := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hcard : ∀ r : ℝ, Nat.card (ConnectedComponents ((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).has_100 (ball (κ ^ k * β) r \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.has_100 (ball β (r / ‖κ ^ k‖) \ {β}))) := by
    intro r
    rw [scaled_curve_eq_image hκ, preimage_punctured_ball_mul ha, card_connected_components_image]
  unfold GaloisEquivariantPlaneData.analytic_order_condition_2
  simp only [hcard]
  exact eventually_div_right_iff_1 (norm_pos_iff.mpr ha) fun r =>
    Nat.card (ConnectedComponents (u.has_100 (ball β r \ {β}))) = n

private lemma root_multiplicity_scale {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) (β : ℂ) :
    (monic_of_monic_specializations (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).2).rootMultiplicity (κ ^ k * β) = (monic_of_monic_specializations u.2).rootMultiplicity β := by
  rw [monic_scale_eq_scale_roots, Polynomial.rootMultiplicity_scaleRoots]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (pow_ne_zero k hκ)

private lemma leading_coordinate_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) (β : ℂ) :
    (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).leading_coordinate_condition_1 (κ ^ k * β) ↔ u.leading_coordinate_condition_1 β := by
  simp only [GaloisEquivariantPlaneData.leading_coordinate_condition_1, analytic_order_scale_iff hκ, root_multiplicity_scale hκ]

private lemma analytic_on_nhd_weighted_scale (hS : BoxMeasureSpace.divisor_space_polynomial_system_condition) (k d n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ × analytic_family_type k d n => w.2.eval_weighted_homogeneous_scale w.1) univ := by
  intro w _
  simp only [analytic_family_type.eval_weighted_homogeneous_scale]
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.comp (g := fun p : ℂ × GaloisEquivariantPlaneData k d => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale p.1 p.2)
      (f := fun w : ℂ × analytic_family_type k d n => (w.1, w.2.1)) ((hS k d).1 _ (mem_univ _))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  · rw [analyticAt_pi_iff]
    intro i
    have hi : AnalyticAt ℂ (fun w : ℂ × analytic_family_type k d n => w.2.2 i) w :=
      analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) i
    exact ((analyticAt_fst.pow _).mul (analyticAt_fst.comp hi)).prod ((analyticAt_fst.pow _).mul (analyticAt_snd.comp hi))

theorem continuous_analytic_condition_1 : curve_core_condition := fun C k d n => by
  have hS := C.valued_polynomial_data
  refine ⟨analytic_on_nhd_weighted_scale hS k d n, fun u κ => ⟨?_, fun κ' => ?_, fun hκ => ?_, fun hκ v wed_100 => ?_⟩⟩
  · exact Prod.ext ((hS k d).2 u.1 1).1 (funext fun i => by simp [analytic_family_type.eval_weighted_homogeneous_scale])
  · exact Prod.ext (((hS k d).2 u.1 κ).2.1 κ')
      (funext fun i => Prod.ext (by simp only [analytic_family_type.eval_weighted_homogeneous_scale]; ring) (by simp only [analytic_family_type.eval_weighted_homogeneous_scale]; ring))
  · have h_loc_23921 := ((hS k d).2 u.1 κ).2.2.2.1 hκ
    refine ⟨and_congr h_loc_23921.2.1 ((complex_plane_pair_homeomorph k hκ).injective.of_comp_iff u.2),
      and_congr h_loc_23921.2.2 (and_congr (forall_congr' fun i => ?_)
        ((mul_right_injective₀ (pow_ne_zero k hκ)).of_comp_iff fun i => (u.2 i).1)),
      imp_congr h_loc_23921.2.1 (forall_congr' fun i => h_loc_23921.1 (u.2 i).1)⟩
    have h := mem_affine_locus_scale_iff hκ u.1 univ (u.2 i)
    rwa [preimage_univ] at h
  · have h_loc_8506 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
    exact ⟨((hS k d).2 u.1 κ).2.2.2.2 hκ (fun s => (v s).1) wed_100.1,
      fun i h => wed_100.2 i ((leading_coordinate_scale_iff h_loc_8506 _ _).2 h)⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
