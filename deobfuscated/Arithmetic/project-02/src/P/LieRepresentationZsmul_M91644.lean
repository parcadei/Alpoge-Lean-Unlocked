import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuationComparison

open Module IntermediateField w_arith.IntermediateFieldIndependence_2
open scoped NNReal Classical

section field_tower_coordinate_size_identity

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem automorphism_fixes_simple_extension (σ : Ω ≃ₐ[L⟮t⟯] Ω) (x : Ω) (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes (⟨x, hx⟩ : L⟮t⟯)

def conjugate_absolute_value_1 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : AbsoluteValueExtensionPoint L t) : AbsoluteValueExtensionPoint L t :=
  ⟨b.1.comap (σ : Ω →+* Ω), fun a ha => by
      have h := b.2.1 a ha
      simpa [automorphism_fixes_simple_extension σ _ (IntermediateField.algebraMap_mem _ a)] using h, by
      have ht : σ t = t := automorphism_fixes_simple_extension σ t (mem_adjoin_simple_self L t)
      have h := b.2.2
      simpa [ht, automorphism_fixes_simple_extension σ _ (IntermediateField.algebraMap_mem _ _)] using h⟩

theorem translated_frame_eq (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b b' : AbsoluteValueExtensionPoint L t) (h : b.TranslatedFrame σ b') : conjugate_absolute_value_1 σ b = b' :=
  Subtype.ext (Valuation.ext fun a => (h a).symm)

theorem extension_weight_nonneg (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : AbsoluteValueExtensionPoint L t) : 0 ≤ extension_weight_1 N σ b := by
  unfold extension_weight_1 AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  split_ifs
  · exact Real.sInf_nonneg fun x hx => hx.1.le
  · exact le_rfl

theorem mem_field_of_fixed_by_automorphisms (hB : TrivialPolynomialReduction L t) (N : IterateUpperBound L t) (x : Ω)
    (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ x = x) : x ∈ N.1 := by
  have := hB.char
  have := hB.closed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have : Algebra.IsAlgebraic N.1 Ω := ⟨fun x => (hB.alg.isAlgebraic x).tower_top N.1⟩
  have : Normal N.1 Ω := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hx := (InfiniteGalois.mem_bot_iff_fixed x).mpr h
  rw [IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

end field_tower_coordinate_size_identity


section Inv_100

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : witt_homogeneous_certificate L F t)

theorem lie_representation_zsmul (γ : Ω ≃ₐ[C.N.1] Ω) (c : Ω) (v : F) : C.ρ γ (c • v) = γ c • C.ρ γ v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible]

theorem galois_action_sum_smul {r : ℕ} (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω) (e : Fin r → F) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • C.ρ γ (e i) := by
  rw [map_sum]
  simp only [lie_representation_zsmul]

theorem mem_span_of_frame {r : ℕ} (N : IterateUpperBound L t) (e : Fin r → F) {q : F} (hq : q ∈ exists_intermediate_field_with_indep_generators N e) :
    q ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨g, -, rfl⟩ := hq
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem fixed_frame_invariant {r : ℕ} (e : Fin r → F) (he : ∀ γ i, C.ρ γ (e i) = e i) {q : F} (hq : q ∈ exists_intermediate_field_with_indep_generators C.N e)
    (γ : Ω ≃ₐ[C.N.1] Ω) : C.ρ γ q = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  rw [galois_action_sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi : γ (g i) = g i := γ.commutes ⟨g i, hg i⟩
  rw [he, hgi]

theorem mem_fixed_span_iff (hB : TrivialPolynomialReduction L t) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e)
    (he : ∀ γ i, C.ρ γ (e i) = e i) (q : F) :
    q ∈ exists_intermediate_field_with_indep_generators C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q := by
  refine ⟨fun hq => ⟨mem_span_of_frame C.N e hq, fixed_frame_invariant C e he hq⟩, fun ⟨hq, hfix⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  refine ⟨a, fun i => mem_field_of_fixed_by_automorphisms hB C.N (a i) fun γ => ?_, rfl⟩
  have h := hfix γ
  rw [galois_action_sum_smul] at h
  simp only [he] at h
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => γ (a i) - a i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (h0 i)

theorem relation_mul [IsCurveFunctionField Ω F] (hL : Bou_101) (X : Frame Ω F) {m m' : ℤ} {x y : F} (hx : x ∈ X.R m 0)
    (hy : y ∈ X.R m' 0) : x * y ∈ X.R (m + m') 0 := by
  unfold Frame.R at *
  rw [hL.algebraic_extension_condition_1] at *
  intro P
  have h := P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (hx P) (hy P)
  convert h using 1
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, add_mul]
  ring

variable {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem map_smul_of_compatible (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) (c : Ω) (v : F) :
    j (c • v) = σ c • j v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj]

theorem map_mem_span_range_1 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {v : F} (wed_100 : v ∈ Submodule.span Ω (Set.range e)) : j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp wed_100
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul_of_compatible σ j hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem symm_mem_span_of_mem_span (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {w : F'} (hw : w ∈ Submodule.span Ω (Set.range (j ∘ e))) : j.symm w ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : a i • (j ∘ e) i = j (σ.symm (a i) • e i) := by
    rw [map_smul_of_compatible σ j hj, AlgEquiv.apply_symm_apply, Function.comp_apply]
  rw [h, RingEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def weighted_extension_norm (n : ℤ) (b : AbsoluteValueExtensionPoint L t) (q : F') : ℝ≥0 := C.hat n (conjugate_absolute_value_1 σ b) (j.symm q)

theorem hat_of_translated_frame [IsCurveFunctionField Ω F] (model_at_level : differential_exactness_valuation_condition) (hB : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) {n : ℤ} (hn : 2 ≤ n) {q : F}
    (hq : q ∈ C.X.R n 0) (γ : Ω ≃ₐ[C.N.1] Ω) (b b' : AbsoluteValueExtensionPoint L t) (h : b.TranslatedFrame γ b') :
    C.hat n b' q = C.hat n b (C.ρ γ q) := by
  obtain ⟨r, e, hs, hli, hinv, -, log_height_rat_cast_le_1⟩ := (model_at_level L Ω F t hB hg C n hn).2.2.1
  rw [← hs] at hq
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  rw [log_height_rat_cast_le_1 γ b b' h a, galois_action_sum_smul]
  simp only [hinv]

theorem curve_field_twist_criterion [IsCurveFunctionField Ω F] (hA : ValuationNormMeanHypotheses) (model_at_level : differential_exactness_valuation_condition) (hB : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    (h_loc_6271 : ∃ c ∈ C.N.1, σ c ≠ c) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {n : ℤ}
    (hn : 2 ≤ n) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e) (hR : ∀ i, e i ∈ C.X.R n 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) :
    SemilinearNormComparison C.N σ j.toAddEquiv (C.hat n) (weighted_extension_norm C σ j n) e where
  mat_109 := h_loc_6271
  map_aeval_eq_aeval_map_of_compatible c v := map_smul_of_compatible σ j hj c v
  conj b b' h v := by
    show C.hat n (conjugate_absolute_value_1 σ b) (j.symm (j v)) = _
    rw [translated_frame_eq σ b b' h, RingEquiv.symm_apply_apply]
  ind := hli
  valuation_group_data := (hA.degree L Ω t hB F F F).sub _ _ _ (model_at_level L Ω F t hB hg C n hn).2.1
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR))
  exists_bounded_rational_representation γ b b' h a := by
    have hq : ∑ i, a i • e i ∈ C.X.R n 0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hR i)
    rw [hat_of_translated_frame C model_at_level hB hg hn hq γ b b' h, galois_action_sum_smul]
    simp only [hinv]
  value b v wed_100 := ((model_at_level L Ω F t hB hg C n hn).2.2.2.1 b v
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR) (mem_span_of_frame C.N e wed_100))).2
    (fixed_frame_invariant C e hinv wed_100)

end Inv_100

section Agree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : witt_homogeneous_certificate L F t) {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem product_error_le (w u v : ℝ≥0) (ε : ℝ) (h : w ≤ u * v) (hu : u ≤ 1) (wed_100 : v ≤ 1)
    (hε : (u : ℝ) ≤ ε ∨ (v : ℝ) ≤ ε) : (w : ℝ) ≤ ε := by
  have hw : (w : ℝ) ≤ u * v := by exact_mod_cast h
  have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast wed_100
  have hu0 := u.2
  have height_cons_one_le_sum := v.2
  rcases hε with h1 | h1
  · nlinarith
  · nlinarith

theorem tag_map_membership (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {r : ℕ}
    (e : Fin r → F) (hR : ∀ i, e i ∈ C.X.R m 0) (b : AbsoluteValueExtensionPoint L t) {p : F × F'}
    (hp : p ∈ tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat m) (weighted_extension_norm C σ j m) e b) :
    p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 ∧ C.hat m b p.1 ≤ 1 ∧ weighted_extension_norm C σ j m b p.2 ≤ 1 ∧
      ((p.1 ∈ exists_intermediate_field_with_indep_generators C.N e ∧ p.2 = j p.1) ∨
        ((C.hat m b p.1 : ℝ) ≤ Real.exp (-extension_weight_1 C.N σ b) ∧
          (weighted_extension_norm C σ j m b p.2 : ℝ) ≤ Real.exp (-extension_weight_1 C.N σ b))) := by
  have commuting_matrix_polynomial_relation : Submodule.span Ω (Set.range e) ≤ C.X.R m 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hε : Real.exp (-extension_weight_1 C.N σ b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (extension_weight_nonneg C.N σ b))
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have h2' : p.2 = j p.1 := h2
    refine ⟨commuting_matrix_polynomial_relation (mem_span_of_frame C.N e h1), ?_, h3, h4, Or.inl ⟨h1, h2'⟩⟩
    rw [h2', RingEquiv.symm_apply_apply]
    exact commuting_matrix_polynomial_relation (mem_span_of_frame C.N e h1)
  · have ha : (C.hat m b p.1 : ℝ) ≤ Real.exp (-extension_weight_1 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_left) h3
    have hb : (weighted_extension_norm C σ j m b p.2 : ℝ) ≤ Real.exp (-extension_weight_1 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_right) h3
    refine ⟨commuting_matrix_polynomial_relation h1, commuting_matrix_polynomial_relation (symm_mem_span_of_mem_span σ j hj e h2), ?_, ?_, Or.inr ⟨ha, hb⟩⟩
    · exact_mod_cast ha.trans hε
    · exact_mod_cast hb.trans hε

theorem section_basis_product_bound [IsCurveFunctionField Ω F] (hL : Bou_101) (model_at_level : differential_exactness_valuation_condition) (hB : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m m' : ℤ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {r r' r'' : ℕ} (e : Fin r → F) (e' : Fin r' → F) (e'' : Fin r'' → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hR' : ∀ i, e' i ∈ C.X.R m' 0) (hinv : ∀ γ i, C.ρ γ (e i) = e i)
    (hinv' : ∀ γ i, C.ρ γ (e' i) = e' i) (h_arg_10943 : LinearIndependent Ω e'')
    (hs'' : Submodule.span Ω (Set.range e'') = C.X.R (m + m') 0) (h_arg_2102 : ∀ γ i, C.ρ γ (e'' i) = e'' i)
    (b : AbsoluteValueExtensionPoint L t) {p p' : F × F'}
    (hp : p ∈ tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat m) (weighted_extension_norm C σ j m) e b)
    (hp' : p' ∈ tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat m') (weighted_extension_norm C σ j m') e' b) :
    p * p' ∈ tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat (m + m')) (weighted_extension_norm C σ j (m + m')) e'' b := by
  obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds⟩ := tag_map_membership C σ j hj e hR b hp
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := tag_map_membership C σ j hj e' hR' b hp'
  have hmul := (model_at_level L Ω F t hB hg C m hm).2.2.2.2 m' hm'
  have hx := (hmul b p.1 x1 p'.1 mixed_anticommutator_eq_scaled_delta).2
  have hy := (hmul (conjugate_absolute_value_1 σ b) (j.symm p.2) deformed_anticommutator (j.symm p'.2) y2).2
  have hx' : C.hat (m + m') b (p * p').1 ≤ C.hat m b p.1 * C.hat m' b p'.1 := hx
  have hy' : weighted_extension_norm C σ j (m + m') b (p * p').2 ≤ weighted_extension_norm C σ j m b p.2 * weighted_extension_norm C σ j m' b p'.2 := by
    show C.hat (m + m') (conjugate_absolute_value_1 σ b) (j.symm (p.2 * p'.2)) ≤ _
    rw [map_mul]
    exact hy
  have hR1 : (p * p').1 ∈ C.X.R (m + m') 0 := relation_mul hL C.X x1 mixed_anticommutator_eq_scaled_delta
  have h_le_389 : j.symm (p * p').2 ∈ C.X.R (m + m') 0 := by
    show j.symm (p.2 * p'.2) ∈ _
    rw [map_mul]
    exact relation_mul hL C.X deformed_anticommutator y2
  rcases differential_criterion_of_chordal_bounds with ⟨index_le_threshold, scaled_height_le_dyadic_bound⟩ | ⟨index_le_threshold, scaled_height_le_dyadic_bound⟩
  · rcases h_loc_9460 with ⟨h_loc_14151, h_loc_15686⟩ | ⟨h_loc_14151, h_loc_15686⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · refine (mem_fixed_span_iff C hB e'' h_arg_10943 h_arg_2102 _).mpr ⟨hs'' ▸ hR1, fun γ => ?_⟩
        show C.ρ γ (p.1 * p'.1) = p.1 * p'.1
        rw [map_mul, fixed_frame_invariant C e hinv index_le_threshold, fixed_frame_invariant C e' hinv' h_loc_14151]
      · show p.2 * p'.2 = j (p.1 * p'.1)
        rw [map_mul, scaled_height_le_dyadic_bound, h_loc_15686]
      · exact hx'.trans (mul_le_one' cubic_parameter_bound h_le_4472)
      · exact hy'.trans (mul_le_one' delta_le_initial_mul_pow_two distinguished_value_2)
    · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
      · have h := map_mem_span_range_1 σ j hj e'' (hs'' ▸ h_le_389)
        rwa [RingEquiv.apply_symm_apply] at h
      · rw [NNReal.coe_max, max_le_iff]
        exact ⟨product_error_le _ _ _ _ hx' cubic_parameter_bound h_le_4472 (Or.inr h_loc_14151), product_error_le _ _ _ _ hy' delta_le_initial_mul_pow_two distinguished_value_2 (Or.inr h_loc_15686)⟩
  · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
    · have h := map_mem_span_range_1 σ j hj e'' (hs'' ▸ h_le_389)
      rwa [RingEquiv.apply_symm_apply] at h
    · rw [NNReal.coe_max, max_le_iff]
      exact ⟨product_error_le _ _ _ _ hx' cubic_parameter_bound h_le_4472 (Or.inl index_le_threshold), product_error_le _ _ _ _ hy' delta_le_initial_mul_pow_two distinguished_value_2 (Or.inl scaled_height_le_dyadic_bound)⟩

theorem invariant_section_independence (hB : TrivialPolynomialReduction L t) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ}
    {r s : ℕ} (e : Fin r → F) (f : Fin s → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) (hli : LinearIndependent Ω f)
    (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (h_mem_1926 : ∀ γ i, C.ρ γ (f i) = f i) (b : AbsoluteValueExtensionPoint L t) :
    tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat m) (weighted_extension_norm C σ j m) e b ⊆
      tag_map_of_disjoint_indices C.N σ j.toAddEquiv (C.hat m) (weighted_extension_norm C σ j m) f b := by
  have commuting_matrix_polynomial_relation : Submodule.span Ω (Set.range e) ≤ Submodule.span Ω (Set.range f) :=
    hs ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  rintro p (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨(mem_fixed_span_iff C hB f hli h_mem_1926 _).mpr ⟨commuting_matrix_polynomial_relation (mem_span_of_frame C.N e h1), fixed_frame_invariant C e hinv h1⟩,
      h2, h3, h4⟩
  · refine Or.inr ⟨commuting_matrix_polynomial_relation h1, ?_, h3⟩
    have h := map_mem_span_range_1 σ j hj f (commuting_matrix_polynomial_relation (symm_mem_span_of_mem_span σ j hj e h2))
    rwa [RingEquiv.apply_symm_apply] at h

theorem mem_paired_span_iff (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {s : ℕ}
    (f : Fin s → F) (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (p : F × F') :
    p ∈ both Ω j.toAddEquiv f ↔ p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 := by
  rw [both, Submodule.mem_prod, ← hs]
  refine and_congr_right fun _ => ⟨symm_mem_span_of_mem_span σ j hj f, fun h => ?_⟩
  have h' := map_mem_span_range_1 σ j hj f h
  rwa [RingEquiv.apply_symm_apply] at h'

end Agree

end w_arith.IntermediateFieldIndependence_2.Pair.ValuationComparison
