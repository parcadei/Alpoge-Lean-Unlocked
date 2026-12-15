import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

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

private lemma related_matrix_images_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) :
    (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).RelatedMatrixImages ↔ u.RelatedMatrixImages := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  constructor
  · intro h β
    exact (leading_coordinate_scale_iff hκ u β).1 (h _)
  · intro h β
    have := (leading_coordinate_scale_iff hκ u (β / κ ^ k)).2 (h _)
    rwa [mul_div_cancel₀ _ ha] at this

private lemma prime_power_window_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : GaloisEquivariantPlaneData k d) :
    (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).Num_100 ↔ u.Num_100 := by
  unfold GaloisEquivariantPlaneData.Num_100
  rw [related_matrix_images_scale_iff hκ, monic_scale_eq_scale_roots, scale_roots_separable_iff (pow_ne_zero _ hκ)]

private lemma plane_homeomorph_symm_apply {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    (complex_plane_pair_homeomorph k hκ).symm z = ((κ ^ k)⁻¹ * z.1, (κ ^ (k + 1))⁻¹ * z.2) := rfl

private lemma preimage_ball_unit_mul {a : ℂ} (ha : ‖a‖ = 1) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' ball (a * β) r = ball β r := by
  ext T
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

private lemma scaled_curve_local_condition {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → GaloisEquivariantPlaneData k d} {β : ℂ}
    {b : ℂ × ℂ × ℂ → Fin k → ℂ} (hb : GaloisEquivariantPlaneData.IntegralDifferentialBasis v β b) :
    GaloisEquivariantPlaneData.IntegralDifferentialBasis (fun s => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v s)) (κ ^ k * β)
      (fun w => b (w.1, (complex_plane_pair_homeomorph k (norm_ne_zero_iff.mp (hκ ▸ one_ne_zero))).symm w.2)) := by
  have h_loc_8506 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_loc_8506
  have hb' : κ ^ (k + 1) ≠ 0 := pow_ne_zero _ h_loc_8506
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨χ, h_loc_7550, h_le_4882, exi_115⟩ := hb
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((κ ^ k) ^ d)⁻¹ two_pos
  have h_loc_968 : ω ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (pow_ne_zero d ha) (by simpa using hω.symm)
  have hβ : κ ^ k * β / κ ^ k = β := by field_simp
  refine ⟨fun w => ω * χ (w.1, w.2 / κ ^ k), ?_, ?_, ?_⟩
  · have combine_arithmetic_bounds : ContinuousAt (fun w : ℂ × ℂ => (w.1, w.2 / κ ^ k)) (0, κ ^ k * β) := by fun_prop
    exact continuousAt_const.mul (h_loc_7550.comp_of_eq combine_arithmetic_bounds (by simp only [hβ]))
  · simpa only [hβ] using mul_ne_zero h_loc_968 h_le_4882
  · filter_upwards [exi_115] with s ⟨han, ⟨M, hM⟩, dif_105⟩
    refine ⟨?_, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      have hz' : (complex_plane_pair_homeomorph k h_loc_8506).symm z ∈ (v s).has_100 univ := by
        have := (mem_affine_locus_scale_iff h_loc_8506 (v s) univ ((complex_plane_pair_homeomorph k h_loc_8506).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_univ] at this
      have combine_arithmetic_bounds : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => (w.1, (complex_plane_pair_homeomorph k h_loc_8506).symm w.2)) (s, z) := by
        simp only [plane_homeomorph_symm_apply]
        exact analyticAt_fst.prod ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))
      exact AnalyticAt.comp (g := b) (f := fun w : ℂ × ℂ × ℂ => (w.1, (complex_plane_pair_homeomorph k h_loc_8506).symm w.2))
        (han _ hz') combine_arithmetic_bounds
    · intro z hz
      have hz' : (complex_plane_pair_homeomorph k h_loc_8506).symm z ∈ (v s).has_100 (ball β 1) := by
        have := (mem_affine_locus_scale_iff h_loc_8506 (v s) (ball (κ ^ k * β) 1) ((complex_plane_pair_homeomorph k h_loc_8506).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_ball_unit_mul hna] at this
      exact hM _ hz'
    · intro T hT
      obtain ⟨T₀, rfl⟩ : ∃ T₀, T = κ ^ k * T₀ := ⟨T / κ ^ k, by field_simp⟩
      have hF := weighted_scale_eval h_loc_8506 (v s) T₀
      have hsep : ((v s).F T₀).Separable := by
        rwa [hF, scale_roots_separable_iff hb'] at hT
      have hsum : ∀ a a' : Fin k,
          ((((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (complex_plane_pair_homeomorph k h_loc_8506).symm (κ ^ k * T₀, Y)) a *
              b (s, (complex_plane_pair_homeomorph k h_loc_8506).symm (κ ^ k * T₀, Y)) a').sum) =
          ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        intro a a'
        rw [hF, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb'), Multiset.map_map]
        congr 2
        ext Y
        simp only [Function.comp_apply, plane_homeomorph_symm_apply, inv_mul_cancel_left₀ ha,
          inv_mul_cancel_left₀ hb']
      have h_loc_21243 : (Matrix.of fun a a' : Fin k =>
          ((((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (complex_plane_pair_homeomorph k h_loc_8506).symm (κ ^ k * T₀, Y)) a *
              b (s, (complex_plane_pair_homeomorph k h_loc_8506).symm (κ ^ k * T₀, Y)) a').sum)) =
          Matrix.of fun a a' : Fin k => ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        ext a a'
        exact hsum a a'
      show (Matrix.of fun a a' : Fin k =>
          ((((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (complex_plane_pair_homeomorph k h_loc_8506).symm (κ ^ k * T₀, Y)) a *
              b (s, (complex_plane_pair_homeomorph k h_loc_8506).symm (κ ^ k * T₀, Y)) a').sum)).det =
        (monic_of_monic_specializations (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v s)).2).eval (κ ^ k * T₀) * (ω * χ (s, κ ^ k * T₀ / κ ^ k)) ^ 2
      rw [h_loc_21243, dif_105 T₀ hsep, monic_scale_eq_scale_roots, scaleRoots_eval_mul, nat_degree_monic_specialization,
        mul_div_cancel_left₀ _ ha, mul_pow, hω]
      field_simp

private lemma analytic_curve_of_scaled {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → GaloisEquivariantPlaneData k d}
    (h : GaloisEquivariantPlaneData.analytic_curve_condition_1 fun s => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v s)) : GaloisEquivariantPlaneData.analytic_curve_condition_1 v := by
  have h_loc_8506 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_loc_8506
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨β, n, hnorm, h_loc_19016, h_loc_2456, hsep⟩ := h
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = κ ^ k * β₀ := ⟨β / κ ^ k, by field_simp⟩
  refine ⟨β₀, n, fun β' hβ' => ?_, (analytic_order_scale_iff h_loc_8506 _ _ _).mp h_loc_19016, ?_, fun b hb => ?_⟩
  · exact (leading_coordinate_scale_iff h_loc_8506 _ _).mp (hnorm _ fun h => hβ' (mul_left_cancel₀ ha h))
  · rwa [root_multiplicity_scale h_loc_8506] at h_loc_2456
  · obtain ⟨c, hc, hr⟩ := hsep _ (scaled_curve_local_condition hκ hb)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hr] with r hr z hz z' hz' h_loc_20426 hnot
    set e := complex_plane_pair_homeomorph k h_loc_8506 with he
    have hS : (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v 0)).has_100 (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) =
        e '' (v 0).has_100 (ball β₀ r \ {β₀}) := by
      rw [scaled_curve_eq_image h_loc_8506, preimage_punctured_ball_mul ha, hna, div_one]
    have hmem : ∀ w ∈ (v 0).has_100 (ball β₀ r \ {β₀}),
        e w ∈ (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v 0)).has_100 (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) :=
      fun w hw => hS ▸ mem_image_of_mem e hw
    have hout : e z' ∉ connectedComponentIn ((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v 0)).has_100
        (ball (κ ^ k * β₀) r \ {κ ^ k * β₀})) (e z) := by
      rw [hS, ← Homeomorph.image_connectedComponentIn e hz]
      rintro ⟨w, hw, hwe⟩
      exact hnot (e.injective hwe ▸ hw)
    have key := hr (e z) (hmem z hz) (e z') (hmem z' hz')
      (by simp only [he, weighted_homeomorph_apply, h_loc_20426]) hout
    simpa only [Homeomorph.symm_apply_apply] using key

private lemma analytic_on_weighted_scale :
    AnalyticOnNhd ℂ (fun w : ℂ × GaloisEquivariantPlaneData k d => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2) univ := by
  intro w _
  simp only [GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale]
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro p
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj p).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)
  · rw [analyticAt_pi_iff]
    intro i
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)

private lemma weighted_scale_one (u : GaloisEquivariantPlaneData k d) : GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale 1 u = u := by
  exact Prod.ext (funext fun p => by simp [GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale]) (funext fun i => by simp [GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale])

private lemma weighted_scale_mul (κ κ' : ℂ) (u : GaloisEquivariantPlaneData k d) :
    GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (κ' * κ) u = GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ' (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u) := by
  exact Prod.ext (funext fun p => by simp only [GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale]; ring)
    (funext fun i => by simp only [GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale]; ring)

private lemma scale_roots_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (r : ℂ) :
    (∏ i ∈ s, f i).scaleRoots r = ∏ i ∈ s, (f i).scaleRoots r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih]

private lemma weighted_scale_factorization (κ : ℂ) (u : GaloisEquivariantPlaneData k d) (y : Fin d → ℂ)
    (hy : monic_of_monic_specializations u.2 = ∏ i, (X - C (y i))) : monic_of_monic_specializations (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).2 = ∏ i, (X - C (κ ^ k * y i)) := by
  rw [monic_scale_eq_scale_roots, hy, scale_roots_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [X_sub_C_scaleRoots, mul_comm]

theorem valued_ring_property : polynomial_system_of_core_hypotheses := fun _ k d =>
  ⟨analytic_on_weighted_scale, fun u κ => ⟨weighted_scale_one u, fun κ' => weighted_scale_mul κ κ' u,
    fun y hy => weighted_scale_factorization κ u y hy,
    fun hκ => ⟨fun T => by rw [weighted_scale_eval hκ, scale_roots_separable_iff (pow_ne_zero _ hκ)],
      related_matrix_images_scale_iff hκ u, prime_power_window_scale_iff hκ u⟩,
    fun hκ _ h => analytic_curve_of_scaled hκ h⟩⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
