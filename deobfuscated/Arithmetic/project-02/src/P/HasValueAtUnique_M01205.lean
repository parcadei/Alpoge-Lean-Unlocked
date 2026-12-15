import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1 in
theorem has_value_at_unique_2 (dual_integrality_2 : ded_100) {K : Type} [Field K] [Algebra ℂ K]
    {X : ProjectiveImageCriterion ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : point_character_compatible X P) {r : K} {v v' : ℂ}
    (h : has_value_at X r P v) (h' : has_value_at X r P v') : v = v' := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, exi_115⟩ := dual_integrality_2 ℂ K X P b hP hb
  obtain ⟨m, rfl⟩ := (exi_115 r v).1 h
  obtain ⟨m', rfl⟩ := (exi_115 r v').1 h'
  rfl

open w_arith.V.SchemeSetting_1 in
theorem not_has_value_inverse_of_zero (dual_integrality_2 : ded_100) {K : Type} [Field K] [Algebra ℂ K]
    {X : ProjectiveImageCriterion ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : point_character_compatible X P) {r : K} {v : ℂ} (hr : r ≠ 0)
    (h0 : has_value_at X r P 0) (h1 : has_value_at X r⁻¹ P v) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, exi_115⟩ := dual_integrality_2 ℂ K X P b hP hb
  obtain ⟨m, hm⟩ := (exi_115 r 0).1 h0
  obtain ⟨m', hm'⟩ := (exi_115 _ v).1 h1
  have e : (⟨r, m⟩ : exists_column_choice_for_det_product q) * ⟨r⁻¹, m'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
  have := congrArg ev e
  rw [map_mul, map_one, hm, hm', zero_mul] at this
  exact zero_ne_one this

open w_arith.V.SchemeSetting_1 in
theorem has_value_of_inv_smul (scale : RationalUltrascale) {K : Type} [Field K] [Algebra ℂ K] {X : ProjectiveImageCriterion ℂ K}
    {r : K} {P : Fin (X.M + 1) → ℂ} {a v : ℂ} (ha : a ≠ 0) (wed_100 : has_value_at X r (a⁻¹ • P) v) :
    has_value_at X r P v := by
  have := (scale ℂ K X _ a ha).2 r v wed_100
  rwa [smul_inv_smul₀ ha] at this

open w_arith.V.SchemeSetting_1 in
theorem linear_map_apply_coord {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    (l : Fin n) : f v l = ∑ a, v a * f (Pi.single a 1) l := by
  have e : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, Finset.sum_apply]

open w_arith.V.SchemeSetting_1 in
theorem is_closed_character_cone {K : Type} [Field K] [Algebra ℂ K] (X : ProjectiveImageCriterion ℂ K) :
    IsClosed (insert 0 {P | point_character_compatible X P}) := by
  have e : insert 0 {P | point_character_compatible X P} = ⋂ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ)
      (_ : G.IsHomogeneous e) (_ : MvPolynomial.aeval X.x G = 0),
        {P | MvPolynomial.eval P G = 0} := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro (rfl | hP) G e hG hx
      · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra h0
        have he : e = 0 := by simpa [eq_comm] using hG h0
        subst he
        have hC : G = MvPolynomial.C (G.coeff 0) := by
          by_cases hne_106 : G = 0
          · subst hne_106
            simp
          · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hG.totalDegree hne_106)
        rw [hC, MvPolynomial.aeval_C] at hx
        exact h0 ((algebraMap ℂ K).injective (by simpa using hx))
      · simpa [MvPolynomial.coe_aeval_eq_eval] using hP.2 G e hG hx
    · intro h
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, fun G e hG hx => by
          simpa [MvPolynomial.coe_aeval_eq_eval] using h G e hG hx⟩
  rw [e]
  exact isClosed_iInter fun G => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval G) continuous_const

open w_arith.V.SchemeSetting_1 in
theorem projective_image_of_trdeg (dual_integrality_2 : ded_100) (scale : RationalUltrascale) (stable_lift_of_double_jump : weighted_valuation_extension_condition_1)
    {K : Type} [Field K] [Algebra ℂ K] {X : ProjectiveImageCriterion ℂ K} {p t : ℕ} {c : Fin t → K}
    {y : Fin t → Fin p → K} (trace_bound_of_entry_bounds : HasTrdeg_1 ℂ K (p + 1)) (hX : projective_image_condition X)
    (hB : local_value_condition X c y) {P : Fin (X.M + 1) → ℂ} (hP : point_character_compatible X P) :
    ∃ (b : Fin (X.M + 1)) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
      (U : Set (Fin (p + 1) → ℂ)) (W : Set (Fin (X.M + 1) → ℂ))
      (ψ : (Fin (p + 1) → ℂ) → Fin (X.M + 1) → ℂ),
      P b ≠ 0 ∧ AnalyticGroupCoordinatesAtOne X b D z U W ψ ∧ (P b)⁻¹ • P ∈ W ∧ ∀ w ∈ U,
        (∃ v, has_value_at X (exists_common_source_indices D c y) (ψ w) v) ∧
          ∀ l, ∃ v, has_value_at X (derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  have hb' : ((P b)⁻¹ • P) b = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hP' := (scale ℂ K X P (P b)⁻¹ (inv_ne_zero hb)).1 hP
  obtain ⟨q, ev, hq, exi_115⟩ := dual_integrality_2 ℂ K X _ b hP' (by rw [hb']; exact one_ne_zero)
  have val : ∀ r ∈ X.localRing_1 b q, ∃ v, has_value_at X r ((P b)⁻¹ • P) v :=
    fun r hr => ⟨_, (exi_115 r _).2 ⟨hr, rfl⟩⟩
  obtain ⟨z, D, hD, hz, hs, hf⟩ := hB b q hq
  obtain ⟨U, W, ψ, hψ, hW, hT⟩ := stable_lift_of_double_jump K X (p + 1) b _ D z
    (insert (exists_common_source_indices D c y)
      (Finset.univ.image fun l => derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    trace_bound_of_entry_bounds hX hP' hb' hD (fun i => val _ (hz i).1)
    (fun i l => val _ ((hz i).2 _ (mem_local_ring_of_mem_ring q (coordinate_ratio_mem_field X b l))))
    (by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact val _ hs
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hr
        exact val _ (hf l))
  exact ⟨b, D, z, U, W, ψ, hb, hψ, hW, fun w hw =>
    ⟨hT _ (Finset.mem_insert_self _ _) w hw, fun l => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))) w hw⟩⟩

theorem projective_field_criterion : model_lifting_field_degree_condition := by
  intro d_skew_adjoint partition field_parameter_condition_2 dual_integrality_2 scale multivariate_polynomial_condition_48 stable_lift_of_double_jump differential_expression transition
    field_index_condition overlap K _ _ X p t c y D trace_bound_of_entry_bounds hX hB
  classical
  choose map_polynomial_family_comp block_diagonal_sum adjoint_conjugate_bracket_coordinates period_block_projection integral_parameter h_arg_12343 hb hch hW hreg using fun P : {P | point_character_compatible X P} =>
    projective_image_of_trdeg dual_integrality_2 scale stable_lift_of_double_jump trace_bound_of_entry_bounds hX hB P.2
  obtain ⟨r, s, χ, hsum, hχ⟩ := partition (X.M + 1) {P | point_character_compatible X P} map_polynomial_family_comp integral_parameter
    (is_closed_character_cone X) (fun P hP a ha => (scale ℂ K X P a ha).1 hP)
    fun P => ⟨hb P, (hch P).isOpen.2, hW P⟩
  choose C h_loc_18551 hC h_loc_10935 using fun j => (hχ j).2.2
  have h_loc_5323 := fun i j => transition K X (p + 1) (map_polynomial_family_comp (s j)) (map_polynomial_family_comp (s i)) (block_diagonal_sum (s j)) (block_diagonal_sum (s i))
    (adjoint_conjugate_bracket_coordinates (s j)) (adjoint_conjugate_bracket_coordinates (s i)) (period_block_projection (s j)) (period_block_projection (s i)) (integral_parameter (s j)) (integral_parameter (s i)) (h_arg_12343 (s j)) (h_arg_12343 (s i))
    (hch (s j)) (hch (s i))
  choose T hT using fun i j => (h_loc_5323 i j).2
  have pt := fun j => (hch (s j)).point
  have inj : ∀ j, ∀ w ∈ period_block_projection (s j), ∀ w' ∈ period_block_projection (s j), h_arg_12343 (s j) w = h_arg_12343 (s j) w' → w = w' := by
    intro j w hw w' hw' he
    funext l
    refine has_value_at_unique_2 dual_integrality_2 (pt j w hw).1 ((hch (s j)).value w hw l) ?_
    rw [he]
    exact (hch (s j)).value w' hw' l
  obtain ⟨V, hV⟩ : ∃ V : Fin r → Fin r → Set (Fin (p + 1) → ℂ), ∀ i j, V i j =
      {w ∈ period_block_projection (s j) | h_arg_12343 (s j) w (map_polynomial_family_comp (s i)) ≠ 0 ∧
        (h_arg_12343 (s j) w (map_polynomial_family_comp (s i)))⁻¹ • h_arg_12343 (s j) w ∈ integral_parameter (s i)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin (p + 1) → ℂ) → ℂ, ∀ j, ∀ w ∈ period_block_projection (s j),
      has_value_at X (exists_common_source_indices (block_diagonal_sum (s j)) c y) (h_arg_12343 (s j) w) (h j w) :=
    ⟨fun j w => Classical.epsilon (has_value_at X (exists_common_source_indices (block_diagonal_sum (s j)) c y) (h_arg_12343 (s j) w)),
      fun j w hw => Classical.epsilon_spec (hreg (s j) w hw).1⟩
  obtain ⟨finite_closure_of_mul_sub_mul, hbf⟩ : ∃ finite_closure_of_mul_sub_mul : Fin r → Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ, ∀ j l, ∀ w ∈ period_block_projection (s j),
      has_value_at X (derivation_array_expression (block_diagonal_sum (s j)) c y (adjoint_conjugate_bracket_coordinates (s j) l) * ∏ i ∈ Finset.univ.erase l, adjoint_conjugate_bracket_coordinates (s j) i)
        (h_arg_12343 (s j) w) (finite_closure_of_mul_sub_mul j l w) :=
    ⟨fun j l w => Classical.epsilon (has_value_at X
        (derivation_array_expression (block_diagonal_sum (s j)) c y (adjoint_conjugate_bracket_coordinates (s j) l) * ∏ i ∈ Finset.univ.erase l, adjoint_conjugate_bracket_coordinates (s j) i) (h_arg_12343 (s j) w)),
      fun j l w hw => Classical.epsilon_spec ((hreg (s j) w hw).2 l)⟩
  have h_loc_8341 : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w) ∧
      ((∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → ∀ l, ∑ a, finite_closure_of_mul_sub_mul j a w / omit_coordinate a w *
        fderiv ℂ (T i j) w (Pi.single a 1) l =
          (fderiv ℂ (T i j) w).det * (finite_closure_of_mul_sub_mul i l (T i j w) / omit_coordinate l (T i j w))) := by
    intro i j w hw
    rw [hV] at hw
    obtain ⟨h_mem_1579, eva_108, hmem⟩ := hw
    obtain ⟨hTU, h_arg_369, -, dif_105, hA⟩ := hT i j w h_mem_1579 eva_108 hmem
    have sc : ∀ r v, has_value_at X r (h_arg_12343 (s i) (T i j w)) v → has_value_at X r (h_arg_12343 (s j) w) v := by
      intro r v wed_100
      refine has_value_of_inv_smul scale eva_108 ?_
      rw [← h_arg_369]
      exact wed_100
    exact overlap K X p t (h_arg_12343 (s j) w) (block_diagonal_sum (s j)) (block_diagonal_sum (s i)) (adjoint_conjugate_bracket_coordinates (s j)) (adjoint_conjugate_bracket_coordinates (s i)) c y w (T i j w)
      (fun l => finite_closure_of_mul_sub_mul j l w) (fun l => finite_closure_of_mul_sub_mul i l (T i j w)) (h j w) (h i (T i j w)) _
      (fun a l => fderiv ℂ (T i j) w (Pi.single a 1) l) (pt j w h_mem_1579).1 (hch (s j)).dual
      (hch (s i)).dual (fun l => ⟨(hch (s j)).value w h_mem_1579 l, sc _ _ ((hch (s i)).value _ hTU l),
        hbf j l w h_mem_1579, sc _ _ (hbf i l _ hTU), fun a => hA a l⟩) (hh j w h_mem_1579)
      (sc _ _ (hh i _ hTU)) dif_105

  have hA : SmoothValuationAtlas (fun j => period_block_projection (s j)) V T (fun k j w => χ k (h_arg_12343 (s j) w)) h finite_closure_of_mul_sub_mul := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨(hch (s j)).isOpen.1, ?_, ?_⟩
      · rw [hV]
        exact (h_loc_5323 i j).1
      · rw [hV]
        exact Set.sep_subset _ _
    · intro i j w hw
      rw [hV] at hw
      obtain ⟨h_mem_1579, eva_108, hmem⟩ := hw
      obtain ⟨hTU, h_arg_369, h_loc_10579, -, -⟩ := hT i j w h_mem_1579 eva_108 hmem
      have exists_ad_nilpotent_eigenvector_of_row_pairings := pt j w h_mem_1579
      have shifted_commutator_sandwich_eq_zero : h_arg_12343 (s i) (T i j w) (map_polynomial_family_comp (s j)) ≠ 0 := by
        rw [h_arg_369, Pi.smul_apply, smul_eq_mul, exists_ad_nilpotent_eigenvector_of_row_pairings.2.1]
        simpa using eva_108
      have mul_106 : (h_arg_12343 (s i) (T i j w) (map_polynomial_family_comp (s j)))⁻¹ • h_arg_12343 (s i) (T i j w) = h_arg_12343 (s j) w := by
        rw [h_arg_369, Pi.smul_apply, smul_eq_mul, exists_ad_nilpotent_eigenvector_of_row_pairings.2.1, mul_one, inv_inv, smul_inv_smul₀ eva_108]
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (h_arg_12343 (s i) (T i j w) (map_polynomial_family_comp (s j)))⁻¹ • h_arg_12343 (s i) (T i j w) ∈ integral_parameter (s j) := by
        rw [mul_106]
        exact exists_ad_nilpotent_eigenvector_of_row_pairings.2.2
      refine ⟨?_, ?_, h_loc_10579⟩
      · rw [hV]
        exact ⟨hTU, shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
      · obtain ⟨h_subset_113, h_arg_10184, -⟩ := hT j i (T i j w) hTU shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection
        exact inj j _ h_subset_113 w h_mem_1579 (by rw [h_arg_10184, mul_106])
    · intro k j
      exact ⟨(hχ k).1.comp ((hch (s j)).smooth.restrict_scalars ℝ)
        (fun w hw => (pt j w hw).1.1), fun w _ => ((hχ k).2.1 _).1⟩
    · intro k i j w hw
      rw [hV] at hw
      obtain ⟨h_mem_1579, eva_108, hmem⟩ := hw
      obtain ⟨-, h_arg_369, -⟩ := hT i j w h_mem_1579 eva_108 hmem
      show χ k (h_arg_12343 (s i) (T i j w)) = χ k (h_arg_12343 (s j) w)
      rw [h_arg_369]
      exact ((hχ k).2.1 _).2 _ (inv_ne_zero eva_108)
    · intro i j w hw
      by_contra eva_108
      apply hw.2
      obtain ⟨h1, h2⟩ := h_loc_10935 i _ eva_108
      rw [hV]
      exact ⟨hw.1, h1, h_loc_18551 i h2⟩
    · intro j
      refine ⟨{w ∈ period_block_projection (s j) | h_arg_12343 (s j) w ∈ C j}, Set.sep_subset _ _,
        (hch (s j)).compact _ (h_loc_18551 j) (hC j), ?_⟩
      intro w hw
      by_contra eva_108
      apply hw.2
      obtain ⟨-, h2⟩ := h_loc_10935 j _ eva_108
      refine ⟨hw.1, ?_⟩
      rwa [(pt j w hw.1).2.1, inv_one, one_smul] at h2
    · intro j w hw
      exact hsum _ (pt j w hw).1
    · intro j
      exact ⟨(differential_expression K X (p + 1) _ _ _ _ _ _ (period_block_projection (s j)) _ (h j) (hch (s j))
        (hch (s j)).isOpen.1 subset_rfl (hh j)).1, fun l => (differential_expression K X (p + 1) _ _ _ _ _ _
          (period_block_projection (s j)) _ (finite_closure_of_mul_sub_mul j l) (hch (s j)) (hch (s j)).isOpen.1 subset_rfl (hbf j l)).1⟩
    · intro j w hw hnz
      exact field_index_condition K X p t _ _ _ _ _ _ c y (h j w) (finite_closure_of_mul_sub_mul j) (hch (s j)) (hbf j) w hw
        (hh j w hw) hnz
    · intro i j w hw
      exact (h_loc_8341 i j w hw).1
    · intro i j w hw hnz
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← (h_loc_8341 i j w hw).2 hnz l, linear_map_apply_coord]

  have h0 := d_skew_adjoint (p + 1) (Fin r) _ _ _ _ _ _ hA
  by_contra hs
  have hsj : ∀ j, exists_common_source_indices (block_diagonal_sum (s j)) c y ≠ 0 := by
    intro j hj
    apply hs
    rw [((field_parameter_condition_2 ℂ K p t D c y 0).2 (block_diagonal_sum (s j)) (adjoint_conjugate_bracket_coordinates (s j)) (hch (s j)).dual).2.2, hj, mul_zero]
  obtain ⟨P0, hP0, height_cons_one_le_sum⟩ :=
    (multivariate_polynomial_condition_48 K X).2 (Finset.univ.image fun j => (exists_common_source_indices (block_diagonal_sum (s j)) c y)⁻¹)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum P0 hP0]; exact one_ne_zero)
  obtain ⟨analytic_polynomial_condition_of_special_linear, analytic_geometry⟩ := h_loc_10935 k P0 hk
  have hP1 := (scale ℂ K X P0 _ (inv_ne_zero analytic_polynomial_condition_of_special_linear)).1 hP0
  obtain ⟨w, h_mem_1579, h_loc_17515⟩ := (hch (s k)).exists_theta_mem_mul_with_smul_identity _ (h_loc_18551 k analytic_geometry) hP1 (by simp [analytic_polynomial_condition_of_special_linear])
  have com_102 := hh k w h_mem_1579
  rw [h0 k w h_mem_1579, h_loc_17515] at com_102
  obtain ⟨v, wed_100⟩ := height_cons_one_le_sum _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact not_has_value_inverse_of_zero dual_integrality_2 hP1 (hsj k) com_102
    ((scale ℂ K X P0 _ (inv_ne_zero analytic_polynomial_condition_of_special_linear)).2 _ _ wed_100)


end w_arith.uniform_bombieri_lang
