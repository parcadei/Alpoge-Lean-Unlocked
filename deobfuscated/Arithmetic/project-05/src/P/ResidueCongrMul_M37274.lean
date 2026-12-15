module
public import P.NumberFieldExtensionCondition_M94356
public import P.PartialDerivationApplyGenerator_M60377
public import P.LogHeightLeSumLogHeight_M49236
public import P.EffectiveFormBoundMono_M06258
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.Bounded_1.ExplicitInequalities_1

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1
open scoped IntermediateField.algebraAdjoinAdjoin

namespace number_field_extension_condition_10

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (he : Exceptional_1 e t) :
    Exceptional_1 e' t :=
  let ⟨H, hH, hb, hz⟩ := he
  ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, hz⟩

theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {u : K} (hu : u ∈ z.A) :
    z.val u = z.φ ⟨u, hu⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, hu]

theorem place_aeval {K F ι : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {u : ι → K} (hu : ∀ i, u i ∈ z.A)
    (c : MvPolynomial ι ℤ) : aeval u c ∈ z.A ∧ z.val (aeval u c) = aeval (fun i => z.val (u i)) c := by
  let u' : ι → z.A := fun i => ⟨u i, hu i⟩
  have h1 : aeval u c = ((aeval u' c : z.A) : K) := (comp_aeval_apply (f := u') z.A.subtype.toIntAlgHom c).symm
  have hm : aeval u c ∈ z.A := h1 ▸ (aeval u' c).2
  refine ⟨hm, ?_⟩
  rw [val_eq_hom_of_mem z hm]
  have h2 : (⟨aeval u c, hm⟩ : z.A) = aeval u' c := Subtype.ext h1
  have h3 : z.φ (aeval u' c) = aeval (fun i => z.φ.toIntAlgHom (u' i)) c := comp_aeval_apply (f := u') z.φ.toIntAlgHom c
  rw [h2, h3]
  exact congrArg (fun v => aeval v c) (funext fun i => (val_eq_hom_of_mem z (hu i)).symm)

theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {u v : K} (hu : u ∈ z.A) (wed_100 : v ∈ z.A) :
    z.val (u * v) = z.val u * z.val v := by
  rw [val_eq_hom_of_mem z (z.A.mul_mem hu wed_100), val_eq_hom_of_mem z hu, val_eq_hom_of_mem z wed_100, ← map_mul]
  rfl

theorem specialization_bound_of_alg_size {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {u : K} (hu : u ∈ z.A)
    (hi : u⁻¹ ∈ z.A) (h0 : u ≠ 0) : z.val u ≠ 0 := by
  intro h
  have h1 := residue_congr_mul z hu hi
  rw [mul_inv_cancel₀ h0, val_eq_hom_of_mem z z.A.one_mem, h, zero_mul] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

theorem place_val_zero {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

theorem eval_two_option_equiv_left_eq_aeval_1 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem aeval_ne_zero_of_independent_vars {σ K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem rational_shadow_estimate {G : ℕ → ℕ} (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : height_index_condition g P T) (hn : P.n + 1 ≤ G g) (hg : g ≤ G g) {r : Fin P.n → P.K}
    (hr : AlgebraicIndependent ℚ r) (hrs : ∀ i, Alg_102 (G g) (P.x ∘ T) (r i)) (b : Fin (P.M + 1)) :
    ∃ H : MvPolynomial (Option (Fin P.n)) ℤ, H ≠ 0 ∧ Bounded_1 (G (G g)) H ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) r) H = 0 := by
  let E : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have extended_function_family : E.Inv_100 (G g) (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_fin]
      exact hn
    · rintro (_ | i)
      · exact exceptional_mono_1 hg (hP.2.2.1 b)
      · exact hrs i
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    intro h
    have ht := (hr.option_iff_transcendental (P.x b)).1 h
    rw [← IntermediateField.transcendental_adjoin_iff] at ht
    exact ht ((intermediate_field_integer_criterion_2 P r hr).isAlgebraic (P.x b))
  exact exists_bihomogeneous_coordinates.2.2.1 E (G g) _ _ extended_function_family h_linIndep_45

end number_field_extension_condition_10

open number_field_extension_condition_10 in
theorem number_field_extension_condition_holds_2 : number_field_extension_condition_10 := by
  classical
  intro G G' hL exists_bihomogeneous_coordinates point root g P T f hP hind hq
  have hG : Num_100 G := hL.1
  have height_linear_forms_le : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.iterate_le_size_add_mul h le_rfl
  have hr1 : 0 < P.r := by
    obtain ⟨j, _⟩ := P.proper
    exact j.pos
  have h_le_6398 : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_le_7478 : g < G^[1] g := hG.weight_lt_of_boundary_bound g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hP.1; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hP.1; omega
  have hg2 : g + P.n * g ≤ G^[2] g := by
    have := hG.mat_101 (i := 1) hn1 h_le_7478.le
    calc g + P.n * g = (P.n + 1) * g := by ring
      _ ≤ _ := this
  choose a b ha hb analytic_polynomial_condition_of_special_linear hab using hq
  obtain ⟨p, hp⟩ : ∃ p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ,
      ∀ i, p i = a i * ∏ j ∈ Finset.univ.erase i, b j := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : P.K, q = (∏ j, aeval P.x (b j)) / f 0 := ⟨_, rfl⟩
  have h_loc_2874 : ∀ i, q * f i = aeval P.x (p i) := by
    intro i
    rw [hp, hq, map_mul, map_prod, ← hab i,
      ← Finset.mul_prod_erase Finset.univ (fun j => aeval P.x (b j)) (Finset.mem_univ i)]
    ring
  have hpb : ∀ i, Bounded_1 (G^[2] g) (p i) := by
    intro i
    rw [hp]
    have h1 := bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (ha i) (bombieri_lang_height_conjecture_1.bounded_finset_prod (Finset.univ.erase i) b fun j _ => hb j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    exact bombieri_lang_height_conjecture_1.effective_form_bound_mono hg2 h1
  refine ⟨p, q, fun i => ⟨bombieri_lang_height_conjecture_1.effective_form_bound_mono (hL.le (i := 2) le_rfl (by norm_num)) (hpb i), h_loc_2874 i⟩, ?_⟩
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hr
  let E : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hx : ∀ l, Alg_102 g (P.x ∘ T) (P.x l) := hP.2.2.1
  have hxm : ∀ {e}, g ≤ e → ∀ l, Alg_102 e (P.x ∘ T) (P.x l) := fun he l => exceptional_mono_1 he (hx l)
  have hrs : ∀ i, Alg_102 (G g) (P.x ∘ T) (r i) := fun i =>
    (exists_bihomogeneous_coordinates.2.1 E g (Fin (P.M + 1))).1 P.x (r i) hx ⟨a i.succ, b i.succ, ha _, hb _, analytic_polynomial_condition_of_special_linear _, hab _⟩
  choose H h_ne_zero_173 h_loc_24104 h_loc_9833 using fun l => rational_shadow_estimate exists_bihomogeneous_coordinates hP hn1 h_le_7478.le hind hrs l
  obtain ⟨R, hR⟩ : ∃ R : Fin (P.M + 1) → Polynomial (MvPolynomial (Fin P.n) ℤ),
      ∀ l, R l = optionEquivLeft ℤ (Fin P.n) (H l) := ⟨_, fun _ => rfl⟩
  have hlo_118 : ∀ l, R l ≠ 0 := fun l => by
    rw [hR]
    exact (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin P.n)).injective).2 (h_ne_zero_173 l)
  have hRb : ∀ l, height_polynomial_bound (G^[2] g) (R l) := fun l => by
    rw [hR]
    exact bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 (h_loc_24104 l)
  have h_loc_16502 : ∀ l, aeval r (R l).leadingCoeff ≠ 0 := fun l =>
    aeval_ne_zero_of_independent_vars hind (Polynomial.leadingCoeff_ne_zero.2 (hlo_118 l))
  have log_height_rat_cast_le_1 : ∀ {ι : Type} (w : ι → P.K) (v : P.K), (∀ l, Alg_102 (G^[2] g) (P.x ∘ T) (w l)) →
      Quo_100 (G^[2] g) w v → Alg_102 (G^[3] g) (P.x ∘ T) v := fun w v hw wed_100 =>
    (exists_bihomogeneous_coordinates.2.1 E (G^[2] g) _).1 w v hw wed_100
  have hinv : ∀ {ι : Type} (w : ι → P.K) (c : MvPolynomial ι ℤ), Bounded_1 (G^[2] g) c →
      (∀ l, Alg_102 (G^[2] g) (P.x ∘ T) (w l)) → Alg_102 (G^[3] g) (P.x ∘ T) (aeval w c)⁻¹ := by
    intro ι w c hc hw
    have h1 : Bounded_1 (G^[2] g) (C 1 : MvPolynomial ι ℤ) := bombieri_lang_height_conjecture_1.bounded_int_const (by simpa using Nat.one_le_two_pow)
    by_cases h0 : aeval w c = 0
    · rw [h0, inv_zero]
      exact log_height_rat_cast_le_1 w 0 hw ⟨0, C 1, bombieri_lang_height_conjecture_1.bounded_zero_1 _, h1, by simp, by simp⟩
    · exact log_height_rat_cast_le_1 w _ hw ⟨C 1, c, h1, hc, h0, by simp [h0]⟩
  let 𝒢 : Finset P.K := Finset.univ.image r ∪
    insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
  have h_loc_20058 : Field.subgroup_growth_condition (G^[3] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have c1 : (Finset.univ.image r).card ≤ P.n := Finset.card_image_le.trans (by simp)
      have c2 : (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹).card ≤ P.M + 1 :=
        Finset.card_image_le.trans (by simp)
      have curve_point_vanishing_of_fiber_hypotheses := Finset.card_union_le (Finset.univ.image r)
        (insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹))
      have integer_ring_criterion_of_saturation := Finset.card_insert_le (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
      have h1 : P.n + 1 + (P.M + 1) ≤ G^[2] g := hG.lev_100 (i := 1) hn1 hM1
      have h2 := height_linear_forms_le (show 2 ≤ 3 by norm_num)
      change (Finset.univ.image r ∪ insert (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)).card ≤ G^[3] g
      omega
    · intro v wed_100
      simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at wed_100
      rcases wed_100 with ⟨i, rfl⟩ | rfl | ⟨l, rfl⟩
      · exact exceptional_mono_1 (height_linear_forms_le (by norm_num : 1 ≤ 3)) (hrs i)
      · exact hinv P.x (p 0) (hpb 0) (hxm (height_linear_forms_le (by norm_num : 0 ≤ 2)))
      · exact hinv r _ ((hRb l).2 _) fun i => exceptional_mono_1 (height_linear_forms_le (by norm_num : 1 ≤ 2)) (hrs i)
  have extended_function_family : E.Inv_100 (G^[3] g) P.x := by
    refine ⟨?_, ?_, hxm (height_linear_forms_le (by norm_num : 0 ≤ 3))⟩
    · change Fintype.card (Fin P.n) ≤ _
      have := height_linear_forms_le (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
    · have := height_linear_forms_le (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
  obtain ⟨h, h_loc_13043, log_height_linear_family, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := point E (G^[3] g) (Fin (P.M + 1)) P.x 𝒢 extended_function_family P.integral_comparison_eq h_loc_20058
  obtain ⟨N, lie_103, h_le_2509, h_loc_25007⟩ := exists_bihomogeneous_coordinates.2.2.2.2.2.2.2.2.1 E (G (G^[3] g)) (Fin (P.M + 1)) P.x T h rfl
    (hxm (height_linear_forms_le (by norm_num : 0 ≤ 4))) h_loc_13043 log_height_linear_family
  intro F _ _ y hy
  by_cases hyh : aeval y h = 0
  · left
    exact ⟨N, lie_103, bombieri_lang_height_conjecture_1.effective_form_bound_mono (hL.le (i := 5) le_rfl (by norm_num)) h_le_2509, h_loc_25007 F y hy hyh⟩
  right
  obtain ⟨z, h_loc_22566, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F y hy hyh
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have h_le_1793 : ∀ i, r i ∈ z.A := fun i =>
    h_loc_22566 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have h_mem_2162 : ∀ j, aeval P.x (p j) ∈ z.A ∧ z.val (aeval P.x (p j)) = aeval y (p j) := by
    intro j
    obtain ⟨h1, h2⟩ := place_aeval z hxA (p j)
    exact ⟨h1, h2.trans (congrArg (fun v => aeval v (p j)) (funext fun l => (hzx l).2))⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin P.n → F, w = fun i => z.val (r i) := ⟨_, rfl⟩
  have hwq : ∀ i, w i = aeval y (p i.succ) / aeval y (p 0) := by
    intro i
    have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h0 => hind.ne_zero i (by simp [hr, h0])
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← h_loc_2874, hq, div_mul_cancel₀ _ eq_zero_of_rat_mul_integral]
      exact Finset.prod_ne_zero_iff.2 fun j _ => analytic_polynomial_condition_of_special_linear j
    have h_mem_316 : (aeval P.x (p 0))⁻¹ ∈ z.A :=
      h_loc_22566 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 : aeval y (p 0) ≠ 0 := by
      rw [← (h_mem_2162 0).2]
      exact specialization_bound_of_alg_size z (h_mem_2162 0).1 h_mem_316 hp0
    have hrel : r i * aeval P.x (p 0) = aeval P.x (p i.succ) := by
      rw [← h_loc_2874, ← h_loc_2874, hr]
      field_simp
    have h1 := residue_congr_mul z (h_le_1793 i) (h_mem_2162 0).1
    rw [hrel, (h_mem_2162 0).2, (h_mem_2162 i.succ).2] at h1
    rw [hw]
    exact eq_div_of_mul_eq hy0 h1.symm
  set L := logHeight fun j => aeval y (p j) with h_loc_21268
  have h_loc_7383 : ∀ i, ht (w i) ≤ L / finrank ℚ F := by
    intro i
    rw [ht, hwq i, logHeight₁_div_eq_logHeight]
    gcongr
    have h1 : (![aeval y (p i.succ), aeval y (p 0)] : Fin 2 → F) = (fun j => aeval y (p j)) ∘ ![i.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [h1]
    exact logHeight_comp_le _ _
  have scaled_root_bound : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (w i)) := by
    intro l
    have h_loc_24499 := place_aeval z h_le_1793 (R l).leadingCoeff
    have hci : (aeval r (R l).leadingCoeff)⁻¹ ∈ z.A :=
      h_loc_22566 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    have h_loc_8932 : aeval w ((R l).coeff (R l).natDegree) ≠ 0 := by
      rw [hw, ← Polynomial.leadingCoeff, ← h_loc_24499.2]
      exact specialization_bound_of_alg_size z h_loc_24499.1 hci (h_loc_16502 l)
    have hu : ∀ o : Option (Fin P.n), o.elim (P.x l) r ∈ z.A := by
      rintro (_ | i)
      · exact hxA l
      · exact h_le_1793 i
    have h0 : z.val (aeval (fun o : Option (Fin P.n) => o.elim (P.x l) r) (H l)) =
        aeval (fun o : Option (Fin P.n) => z.val (o.elim (P.x l) r)) (H l) := (place_aeval z hu (H l)).2
    rw [h_loc_9833 l, place_val_zero] at h0
    have h_loc_24996 : (fun o : Option (Fin P.n) => o.elim (y l) w) = fun o => z.val (o.elim (P.x l) r) := by
      funext o
      cases o <;> simp [(hzx l).2, hw]
    have heval : (R l).eval₂ (aeval w).toRingHom (y l) = 0 := by
      rw [hR, eval_two_option_equiv_left_eq_aeval_1, h_loc_24996, ← h0]
    exact root (G^[2] g) F (Fin P.n) w (y l) (R l) (hRb l) ⟨_, h_loc_8932⟩ heval
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_lt_325 : 0 ≤ L := logHeight_nonneg _
  have h_loc_18213 : ∀ l, logHeight₁ (y l) ≤ (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) := by
    intro l
    have h1 : ∑ i, ht (w i) ≤ P.n * (L / finrank ℚ F) := by
      calc ∑ i, ht (w i) ≤ ∑ _i : Fin P.n, L / finrank ℚ F := Finset.sum_le_sum fun i _ => h_loc_7383 i
        _ = P.n * (L / finrank ℚ F) := by simp
    have h2 : ht (y l) ≤ G (G^[2] g) * (1 + P.n * (L / finrank ℚ F)) := (scaled_root_bound l).trans (by gcongr)
    have uniform_points_of_field_descent : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]
      field_simp
    have analytic_geometry : (0 : ℝ) ≤ G (G^[2] g) := Nat.cast_nonneg _
    have form_nonneg_of_mem : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    rw [uniform_points_of_field_descent]
    calc (finrank ℚ F : ℝ) * ht (y l) ≤ finrank ℚ F * (G (G^[2] g) * (1 + P.n * (L / finrank ℚ F))) := by
          gcongr
      _ = G (G^[2] g) * (finrank ℚ F + P.n * L) := by
          field_simp
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg analytic_geometry form_nonneg_of_mem) hd.le, mul_nonneg analytic_geometry h_lt_325]
  have h_loc_15676 : (P.M + 1) * ((P.n + 1) * G (G^[2] g)) ≤ G' g := by
    have e1 : (P.n + 1) * G (G^[2] g) ≤ G^[4] g := hG.mat_101 (i := 3) (hn1.trans (height_linear_forms_le (by norm_num))) le_rfl
    exact hL.le (hG.mat_101 (i := 4) (hM1.trans (height_linear_forms_le (by norm_num))) e1) (by norm_num)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := log_height_le_sum_log_height y
    _ ≤ ∑ _l : Fin (P.M + 1), (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) :=
        Finset.sum_le_sum fun l _ => h_loc_18213 l
    _ = (((P.M + 1) * ((P.n + 1) * G (G^[2] g)) : ℕ) : ℝ) * (finrank ℚ F + L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ G' g * (finrank ℚ F + L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_15676) (by positivity)

end w_arith.V.Bounded_1.ExplicitInequalities_1
