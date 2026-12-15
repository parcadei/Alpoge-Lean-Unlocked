import P.CutOutInWeight_M09808
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.IntermediateFieldPlaces

open IntermediateField Polynomial
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem one_lt_of_negative_order {x : ℝ≥0} (h : eta_100 x < 0) : 1 < x := by
  by_contra hx
  have : Real.log x ≤ 0 := Real.log_nonpos x.2 (by exact_mod_cast not_lt.1 hx)
  simp only [eta_100] at h
  linarith

theorem lt_one_of_multiplier_pos {x : ℝ≥0} (h : 0 < eta_100 x) : x < 1 := by
  by_contra hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast not_lt.1 hx)
  simp only [eta_100] at h
  linarith

theorem mem_pole_filtration_iff (N : IterateUpperBound L t) {x : Ω} (hx : x ∈ L⟮t⟯) : x ∈ N.1 :=
  N.1.algebraMap_mem ⟨x, hx⟩

theorem mem_adjoin_of_mem_bot {x : Ω} (hx : x ∈ (⊥ : IntermediateField L⟮t⟯ Ω)) : x ∈ L⟮t⟯ := by
  obtain ⟨y, rfl⟩ := mem_bot.1 hx
  exact y.2

theorem automorphism_fixes_simple_extension (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes ⟨x, hx⟩

theorem valuation_algebra_map_le_one (b : AbsoluteValueExtensionPoint L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (b.2.1 a h).le

theorem exists_integer_order_of_difference (b : AbsoluteValueExtensionPoint L t) (a : L) : ∃ n : ℤ, eta_100 (b.1 (t - algebraMap L Ω a)) = n := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨-1, ?_⟩
    have hlt : b.1 (algebraMap L Ω a) < b.1 t :=
      lt_of_le_of_lt (valuation_algebra_map_le_one b a) (one_lt_of_negative_order (by rw [h]; norm_num))
    have e : b.1 (t - algebraMap L Ω a) = b.1 t := by
      apply Valuation.map_eq_of_sub_lt
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact hlt
    rw [e, h]
    norm_num
  · by_cases hac : a = c
    · exact ⟨1, by rw [hac, hc]; norm_num⟩
    · refine ⟨0, ?_⟩
      have h1 : b.1 (algebraMap L Ω (c - a)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hac))
      have hlt : b.1 (t - algebraMap L Ω c) < 1 := lt_one_of_multiplier_pos (by rw [hc]; norm_num)
      have e : b.1 (t - algebraMap L Ω a) = b.1 (algebraMap L Ω (c - a)) := by
        apply Valuation.map_eq_of_sub_lt
        rw [h1]
        convert hlt using 2
        rw [map_sub]
        ring
      rw [e, h1, multiplier_one]
      norm_num

theorem integral_exponent_of_polynomial_eval (hB : TrivialPolynomialReduction L t) (b : AbsoluteValueExtensionPoint L t) (p : L[X]) :
    ∃ n : ℤ, eta_100 (b.1 (aeval t p)) = n := by
  have := hB.is_alg_closed_1
  have ht : ∀ a : L, t - algebraMap L Ω a ≠ 0 := fun a h =>
    hB.trans (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hp : aeval t p = algebraMap L Ω p.leadingCoeff *
      (p.roots.map fun a => t - algebraMap L Ω a).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
    simp [map_multiset_prod, Multiset.map_map]
  have hs : ∀ s : Multiset L, (s.map fun a => t - algebraMap L Ω a).prod ≠ 0 ∧
      ∃ n : ℤ, eta_100 (b.1 (s.map fun a => t - algebraMap L Ω a).prod) = n := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, 0, by simp [multiplier_one]⟩
    | cons a s ih =>
      obtain ⟨h0, n, hn⟩ := ih
      obtain ⟨k, hk⟩ := exists_integer_order_of_difference b a
      refine ⟨by simpa using mul_ne_zero (ht a) h0, k + n, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
        val_131 ((Valuation.ne_zero_iff _).2 (ht a)) ((Valuation.ne_zero_iff _).2 h0), hk, hn]
      push_cast
      ring
  obtain ⟨h0, n, hn⟩ := hs p.roots
  by_cases hl : p.leadingCoeff = 0
  · exact ⟨0, by rw [hp, hl, map_zero, zero_mul, map_zero, ratio_multiplier_zero]; simp⟩
  · refine ⟨n, ?_⟩
    rw [hp, map_mul, b.2.1 _ hl, one_mul, hn]

theorem integral_exponent_of_mem_adjoin (hB : TrivialPolynomialReduction L t) (b : AbsoluteValueExtensionPoint L t) {x : Ω} (hx : x ∈ L⟮t⟯) :
    ∃ n : ℤ, eta_100 (b.1 x) = n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff L x).1 hx
  obtain ⟨m, hm⟩ := integral_exponent_of_polynomial_eval hB b r
  obtain ⟨n, hn⟩ := integral_exponent_of_polynomial_eval hB b s
  by_cases hr : aeval t r = 0
  · exact ⟨0, by simp [hr, ratio_multiplier_zero]⟩
  by_cases hs : aeval t s = 0
  · exact ⟨0, by simp [hs, ratio_multiplier_zero]⟩
  refine ⟨m - n, ?_⟩
  rw [div_eq_mul_inv, map_mul, map_inv₀,
    val_131 ((Valuation.ne_zero_iff _).2 hr) (inv_ne_zero ((Valuation.ne_zero_iff _).2 hs)), val_102, hm, hn]
  push_cast
  ring

theorem coordinate_weight_le_one_1 (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) : b.exists_adjoin_coeffs_of_valuation_cover N ≤ 1 := by
  have ht : t ∈ L⟮t⟯ := mem_adjoin_simple_self L t
  have hmem : ∃ w ∈ N.1, eta_100 (b.1 w) = 1 := by
    rcases b.2.2 with h | ⟨c, hc⟩
    · exact ⟨t⁻¹, mem_pole_filtration_iff N (inv_mem ht), by rw [map_inv₀, val_102, h]; norm_num⟩
    · exact ⟨t - algebraMap L Ω c, mem_pole_filtration_iff N (sub_mem ht (IntermediateField.algebraMap_mem _ c)), hc⟩
  obtain ⟨w, hw, h1⟩ := hmem
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨one_pos, w, hw, h1⟩

theorem coordinate_dichotomy_congr (N : IterateUpperBound L t) {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  have e : ∀ w ∈ N.1, eta_100 (b.1 w) = eta_100 (b'.1 w) := fun w hw => by rw [h w hw]
  simp only [AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover]
  congr 1
  ext s
  exact and_congr_right fun _ =>
    ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).symm.trans hs⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).trans hs⟩⟩

theorem extension_coordinate_eq_one (hB : TrivialPolynomialReduction L t) (hM : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (hN : N.1 = ⊥)
    (b : AbsoluteValueExtensionPoint L t) : b.exists_adjoin_coeffs_of_valuation_cover N = 1 := by
  obtain ⟨hpos, ⟨w, hw, h_loc_20566⟩, -⟩ := hM.eventually_norm_sub_fderiv_le_second_variable N b
  obtain ⟨n, hn⟩ := integral_exponent_of_mem_adjoin hB b (mem_adjoin_of_mem_bot (hN ▸ hw))
  have form_nonneg_of_mem : (0 : ℝ) < n := by rw [← hn, h_loc_20566]; exact hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast form_nonneg_of_mem)
  exact le_antisymm (coordinate_weight_le_one_1 N b) (by rw [← h_loc_20566, hn]; exact hn1)

theorem torsion_free_over_simple_extension : Module.IsTorsionFree L⟮t⟯ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero _).1 h) id

theorem exists_invertible_matrix_of_composition (hB : TrivialPolynomialReduction L t) : Normal L⟮t⟯ Ω := by
  have := torsion_free_over_simple_extension (L := L) (t := t)
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hB.closed, hB.alg⟩
  exact IsAlgClosure.normal _ _

theorem automorphism_mem_of_galois (hB : TrivialPolynomialReduction L t) (M : IterateUpperBound L t) (hG : IsGalois L⟮t⟯ M.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ M.1) : σ x ∈ M.1 := by
  have := exists_invertible_matrix_of_composition hB
  exact (normal_iff_forall_map_le'.1 hG.to_normal σ) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem uniform_extension_finset_forall (hM : ValuationActionHypotheses L t) {ι : Type} (s : Finset ι) (p : ι → AbsoluteValueExtensionPoint L t → Prop)
    (h : ∀ i ∈ s, uniform_extension_property (p i)) : uniform_extension_property fun b => ∀ i ∈ s, p i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨c, hc, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(hp b hb).1, (hp b hb).2 i hi]

theorem extension_weight_eq_coordinate (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : AbsoluteValueExtensionPoint L t}
    (h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) : extension_weight_1 N σ b = b.exists_adjoin_coeffs_of_valuation_cover N := by
  classical
  rw [extension_weight_1, ite_eq_left_iff]
  exact fun hn => absurd h hn

theorem extension_weight_eq_zero_of_not_invariant (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : AbsoluteValueExtensionPoint L t}
    (h : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) : extension_weight_1 N σ b = 0 := by
  classical
  rw [extension_weight_1, ite_eq_right_iff]
  exact fun hp => absurd hp h

theorem extension_weight_uniformly_zero (hM : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : uniform_extension_property fun b => extension_weight_1 N σ b = 0 := by
  obtain ⟨c, hc, eva_108⟩ := hσ
  have hc0 : c ≠ 0 := by rintro rfl; exact eva_108 (map_zero σ)
  obtain ⟨a, ha, hp⟩ := hM.both (fun b => b.1 c ≤ 1) (fun b => b.1 (σ c - c) = 1)
    ⟨c, hc0, fun b hb => hb.le⟩ ⟨σ c - c, sub_ne_zero.mpr eva_108, fun b hb => hb⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp b hb
  refine extension_weight_eq_zero_of_not_invariant N σ fun szp_100 => ?_
  obtain ⟨l, hl⟩ := hM.residue b c h1
  have hlt : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have h3 : b.1 (σ c - algebraMap L Ω l) < 1 := by
    rw [← automorphism_fixes_simple_extension σ hlt, ← map_sub, szp_100 _ (sub_mem hc (mem_pole_filtration_iff N hlt))]
    exact hl
  have e : σ c - c = (σ c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by ring
  have h4 : b.1 (σ c - c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 hl)
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem extension_weight_eq_of_same_power_classes (hB : TrivialPolynomialReduction L t) (hM : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) :
    ∃ N' : IterateUpperBound L t, ∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses N' b b' → extension_weight_1 N σ b = extension_weight_1 N σ b' := by
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  refine ⟨M, fun b b' hs => ?_⟩
  have key : (∀ c ∈ N.1, b.1 (σ c) = b.1 c) ↔ ∀ c ∈ N.1, b'.1 (σ c) = b'.1 c :=
    forall₂_congr fun c hc => by rw [hs c (hNM hc), hs _ (automorphism_mem_of_galois hB M hG σ (hNM hc))]
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [extension_weight_eq_coordinate N σ h, extension_weight_eq_coordinate N σ (key.1 h)]
    exact coordinate_dichotomy_congr N fun a ha => hs a (hNM ha)
  · rw [extension_weight_eq_zero_of_not_invariant N σ h, extension_weight_eq_zero_of_not_invariant N σ (mt key.2 h)]

theorem extension_weight_nonsingular (hB : TrivialPolynomialReduction L t) (hM : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : Isn_100 (extension_weight_1 N σ) :=
  ⟨extension_weight_eq_of_same_power_classes hB hM N σ, extension_weight_uniformly_zero hM N σ hσ⟩

theorem extension_weight_nonneg (hM : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : AbsoluteValueExtensionPoint L t) :
    0 ≤ extension_weight_1 N σ b := by
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [extension_weight_eq_coordinate N σ h]
    exact (hM.eventually_norm_sub_fderiv_le_second_variable N b).1.le
  · rw [extension_weight_eq_zero_of_not_invariant N σ h]

end w_arith.IntermediateFieldIndependence_2.Pair.IntermediateFieldPlaces
