module
public import P.WittCoordinateRelations_M53833

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal

namespace valuation_tower_compatibility_4

def valuation_lower_set_subring {A Ψ : Type} [CommRing A] [Field Ψ] (W : Valuation Ψ ℝ≥0) (σ τ : A →+* Ψ) (I : Set ℝ≥0)
    (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I) : Subring A where
  carrier := {a | W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I}
  mul_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul]; exact mul_le_one' ha hb
    · rw [map_mul, map_mul]; exact mul_le_one' ha' hb'
    · refine hI ?_ (hmax _ he _ hd)
      rw [map_mul, map_mul, show σ a * σ b - τ a * τ b = σ a * (σ b - τ b) + (σ a - τ a) * τ b by ring]
      refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_left zero_le ha
      · rw [map_mul]; exact mul_le_of_le_one_right zero_le hb'
  one_mem' := ⟨by simp, by simp, by simpa using h0⟩
  add_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add]; exact Valuation.map_add_le _ ha hb
    · rw [map_add]; exact Valuation.map_add_le _ ha' hb'
    · refine hI ?_ (hmax _ hd _ he)
      rw [map_add, map_add, show σ a + σ b - (τ a + τ b) = (σ a - τ a) + (σ b - τ b) by ring]
      exact Valuation.map_add _ _ _
  zero_mem' := ⟨by simp, by simp, by simpa using h0⟩
  neg_mem' := by
    intro a ⟨ha, ha', hd⟩
    refine ⟨by rwa [map_neg, Valuation.map_neg], by rwa [map_neg, Valuation.map_neg], ?_⟩
    rwa [map_neg, map_neg, show -σ a - -τ a = -(σ a - τ a) by ring, Valuation.map_neg]

theorem valuation_comparison_on_set {A Ψ : Type} [Field A] [Algebra base_field A] [Field Ψ] {W : Valuation Ψ ℝ≥0}
    {σ τ : A →+* Ψ} {I : Set ℝ≥0} (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I)
    (h1 : ∀ r ∈ I, r < 1) {S : Set A} (hF : laurent_series_embedding_condition (W.comap τ) Set.univ S)
    (hS : ∀ a ∈ S, W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I) {x : A} (hx : W (τ x) ≤ 1) :
    W (σ x) ≤ 1 ∧ W (τ x) ≤ 1 ∧ W (σ x - τ x) ∈ I := by
  have mem : ∀ y ∈ Subring.closure S, W (σ y) ≤ 1 ∧ W (τ y) ≤ 1 ∧ W (σ y - τ y) ∈ I := fun y hy =>
    (Subring.closure_le (t := valuation_lower_set_subring W σ τ I hI h0 hmax)).2 hS hy
  obtain ⟨a, ha, b, hb, hb1, hab⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  obtain ⟨h_le_1893, -, eventually_det_norm_controls_sum⟩ := mem a ha
  obtain ⟨-, -, noe_100⟩ := mem b hb
  have h_loc_9138 : W (σ b) = 1 := by
    rw [show σ b = (σ b - τ b) + τ b by ring, Valuation.map_add_eq_of_lt_right, hb1]
    rw [hb1]; exact h1 _ noe_100
  have hσ : σ x * σ b = σ a := by rw [← map_mul, hab]
  have hτ : τ x * τ b = τ a := by rw [← map_mul, hab]
  refine ⟨?_, hx, hI ?_ (hmax _ noe_100 _ eventually_det_norm_controls_sum)⟩
  · have := congrArg W hσ
    rw [map_mul, h_loc_9138, mul_one] at this
    exact this ▸ h_le_1893
  · have e : (σ x - τ x) * (σ b * τ b) = σ a * (τ b - σ b) + (σ a - τ a) * σ b := by
      rw [← hσ, ← hτ]; ring
    have := congrArg W e
    rw [map_mul, map_mul, h_loc_9138, hb1, mul_one, mul_one] at this
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, Valuation.map_sub_swap]; exact mul_le_of_le_one_left zero_le h_le_1893
    · rw [map_mul, h_loc_9138, mul_one]

theorem weighted_valuation_extension_compatibility {F E Ω Ψ : Type} [Field F] [Field E] [Field Ω] [Field Ψ] [Algebra base_field F] [Algebra base_field E]
    [Algebra base_field Ω] [Algebra base_field Ψ] {s : AbsoluteValueExtensionPoint} {W : Valuation Ψ ℝ≥0} {e : Ω →ₐ[base_field] Ψ} {b : E →ₐ[base_field] Ψ}
    (h : IndependentTriple s W e b) (k : F →ₐ[base_field] Ω) : IndependentTriple s W (e.comp k) b := by
  intro n x hx y
  exact h n (k ∘ x) (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem valuation_extension_compatibility {F E Φ Ψ : Type} [Field F] [Field E] [Field Φ] [Field Ψ] [Algebra base_field F] [Algebra base_field E]
    [Algebra base_field Φ] [Algebra base_field Ψ] {s : AbsoluteValueExtensionPoint} {W : Valuation Ψ ℝ≥0} (l : Φ →ₐ[base_field] Ψ) {a : F →ₐ[base_field] Φ}
    {b : E →ₐ[base_field] Φ} (h : IndependentTriple s W (l.comp a) (l.comp b)) : IndependentTriple s (map_of_equiv_add_smul W l) a b := by
  intro n x hx y
  simpa [map_sum, map_mul] using h n x (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem valuation_compatible_comap {Φ Ψ : Type} [Field Φ] [Field Ψ] [Algebra base_field Φ] [Algebra base_field Ψ] {s : AbsoluteValueExtensionPoint}
    {W : Valuation Ψ ℝ≥0} (hW : valuation_compatible s W) (l : Φ →ₐ[base_field] Ψ) : valuation_compatible s (map_of_equiv_add_smul W l) :=
  ⟨fun c => by simpa using hW.1 c, fun x => by simpa using hW.2 (l x)⟩

theorem map_map_eq_map_comp {F Φ Ψ : Type} [Field F] [Field Φ] [Field Ψ] [Algebra base_field F] [Algebra base_field Φ] [Algebra base_field Ψ]
    (W : Valuation Ψ ℝ≥0) (l : Φ →ₐ[base_field] Ψ) (a : F →ₐ[base_field] Φ) : map_of_equiv_add_smul (map_of_equiv_add_smul W l) a = map_of_equiv_add_smul W (l.comp a) :=
  Valuation.ext fun _ => rfl

end valuation_tower_compatibility_4

open valuation_tower_compatibility_4 in
public theorem modular_rank_estimate : row_add_invariance_criterion := by
  intro _ hP hC hL hR _ hE h_finite_34 h_loc_8922 F _ _ G s g Ω _ _ w₀ u u' x hw₀ hu' hcu hcx hcong H
  obtain ⟨T, hT⟩ := id hcx
  obtain ⟨Ψ, _, _, b', e, hbe⟩ := (hP F Ω).1 g T hT.frame.basis
  obtain ⟨W, hW, h_le_6269, h_loc_4569, hme_109⟩ := hE F Ω Ψ b' e s g x w₀ hbe hcx hw₀
  have h_loc_17487 : ∀ y, W (e y) = w₀ y := fun y => by rw [← h_loc_4569]; rfl
  have hu'' : ∀ f, w₀ (u' f) = w₀ (u f) := fun f => DFunLike.congr_fun hu' f
  have h_loc_23269 : IndependentTriple s W e b' := (hL F Ω Ψ b' e s W hW hme_109).1
  have h_loc_13812 : ∀ k : F →ₐ[base_field] Ω, map_of_equiv_add_smul W (e.comp k) = map_of_equiv_add_smul w₀ k := fun k =>
    Valuation.ext fun f => h_loc_17487 (k f)
  obtain ⟨τ₁, h_loc_20612, h_loc_9278, pt₁⟩ := h_loc_8922 F G s g T Ω Ψ b' e u hT.frame.basis hbe
  obtain ⟨τ₂, h_loc_16716, -, pt₂⟩ := h_loc_8922 F G s g T Ω Ψ b' e u' hT.frame.basis hbe
  obtain ⟨c, hc⟩ : ∃ c, c = (τ₁ : Ψ →ₐ[base_field] Ψ).comp b' := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Ψ ≃ₐ[base_field] Ψ, τ = τ₁.symm.trans τ₂ := ⟨_, rfl⟩
  rw [← hc] at h_loc_9278 pt₁
  have h_loc_6168 : (τ : Ψ →ₐ[base_field] Ψ).comp c = (τ₂ : Ψ →ₐ[base_field] Ψ).comp b' := by
    ext f; subst hτ hc; simp
  have fix : ∀ y, τ (e y) = e y := fun y => by
    have h : τ₁.symm (e y) = e y := τ₁.symm_apply_eq.2 (h_loc_20612 y).symm
    rw [hτ, AlgEquiv.trans_apply, h, h_loc_16716]
  obtain ⟨Φ, _, _, i₁, i₂, h12⟩ := (hP F F).1 g T hT.frame.basis
  have lift : ∀ k : F →ₐ[base_field] Ω, map_of_equiv_add_smul w₀ k = map_of_equiv_add_smul w₀ u →
      ∃ l : Φ →ₐ[base_field] Ψ, l.comp i₁ = e.comp k ∧ l.comp i₂ = b' := by
    intro k hk
    have hd := (hL F F Ψ (e.comp k) b' s W hW (weighted_valuation_extension_compatibility h_loc_23269 k)).2.2 g (by rw [h_loc_13812, hk]; exact hcu)
    exact ((hP F F).2 Ψ (e.comp k) b').2.2 Φ i₁ i₂ h12 hd
  obtain ⟨l, hl₁, hl₂⟩ := lift u rfl
  obtain ⟨l', hl'₁, hl'₂⟩ := lift u' hu'
  obtain ⟨μ, hμ, -⟩ := G.add i₁ i₂ (((hP F F).2 Φ i₁ i₂).2.1.1 h12).1
  have h_loc_14564 : l.comp μ = c := G.injective _ _ (by
    rw [← G.map_pt l μ, hμ, map_add, G.map_pt l i₁, G.map_pt l i₂, hl₁, hl₂, pt₁, add_comm])
  have h_loc_18218 : l'.comp μ = (τ₂ : Ψ →ₐ[base_field] Ψ).comp b' := G.injective _ _ (by
    rw [← G.map_pt l' μ, hμ, map_add, G.map_pt l' i₁, G.map_pt l' i₂, hl'₁, hl'₂, pt₂, add_comm])
  have h_loc_10526 : IndependentTriple s (map_of_equiv_add_smul W l) i₁ i₂ := valuation_extension_compatibility l (by rw [hl₁, hl₂]; exact weighted_valuation_extension_compatibility h_loc_23269 u)
  have h₁ : map_of_equiv_add_smul (map_of_equiv_add_smul W l) i₁ = map_of_equiv_add_smul w₀ u := by rw [map_map_eq_map_comp, hl₁, h_loc_13812]
  have h₂ : map_of_equiv_add_smul (map_of_equiv_add_smul W l) i₂ = x := by rw [map_map_eq_map_comp, hl₂, h_le_6269]
  obtain ⟨h_arg_2298, h_loc_5752⟩ := hR F F Φ i₁ i₂ s (map_of_equiv_add_smul W l) (valuation_compatible_comap hW l) g h12 (h₁ ▸ hcu) h_loc_10526
  obtain ⟨h_arg_13109, h_arg_6960⟩ := H Φ i₁ i₂ μ h12 hμ (map_of_equiv_add_smul W l) (h_loc_5752 (by rw [h₂]; exact hT.place)) h_loc_10526 h₁ h₂
  rw [map_map_eq_map_comp, h_loc_14564] at h_arg_6960
  have h_loc_22057 : IndependentTriple s W c e := by
    have := h_finite_34 F Ω Ψ b' e s W hW g Φ i₁ i₂ μ l u h12 hl₁ hl₂ (by rw [h_le_6269]; exact hcx)
      (by rw [h_loc_14564]; exact h_arg_6960) hme_109 h_arg_13109
    rwa [h_loc_14564] at this
  have hΦ : ∀ z, W (l z) ≤ 1 → W (l' z) ≤ 1 ∧ W (l' z - l z) < 1 := by
    intro z hz
    have := valuation_comparison_on_set (σ := (l' : Φ →+* Ψ)) (τ := (l : Φ →+* Ψ)) (isLowerSet_Iio 1)
      (show (0 : ℝ≥0) < 1 from zero_lt_one) (fun r hr r' hr' => max_lt hr hr') (fun r hr => hr) h_arg_2298 ?_ hz
    · exact ⟨this.1, this.2.2⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have e₁ : l (i₁ f) = e (u f) := DFunLike.congr_fun hl₁ f
      have e₂ : l' (i₁ f) = e (u' f) := DFunLike.congr_fun hl'₁ f
      have hf' : w₀ (u f) ≤ 1 := by rw [← h_loc_17487, ← e₁]; exact hf
      show W (l' (i₁ f)) ≤ 1 ∧ W (l (i₁ f)) ≤ 1 ∧ W (l' (i₁ f) - l (i₁ f)) < 1
      rw [e₁, e₂, ← map_sub]
      simp only [h_loc_17487, hu'']
      exact ⟨hf', hf', hcong f hf'⟩
    · have e₁ : l (i₂ f) = b' f := DFunLike.congr_fun hl₂ f
      have e₂ : l' (i₂ f) = b' f := DFunLike.congr_fun hl'₂ f
      have hf' : W (b' f) ≤ 1 := by rw [← e₁]; exact hf
      show W (l' (i₂ f)) ≤ 1 ∧ W (l (i₂ f)) ≤ 1 ∧ W (l' (i₂ f) - l (i₂ f)) < 1
      rw [e₁, e₂, sub_self, map_zero]
      exact ⟨hf', hf', zero_lt_one⟩
  obtain ⟨S, hS1, h_arg_12812⟩ := (hC F s (map_of_equiv_add_smul W c)).2 g h_arg_6960
  have gen : ∀ f ∈ S, W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) < 1 := by
    intro f hf
    have h1 : τ (c f) = l' (μ f) := (DFunLike.congr_fun h_loc_6168 f).trans (DFunLike.congr_fun h_loc_18218 f).symm
    have h2 : c f = l (μ f) := (DFunLike.congr_fun h_loc_14564 f).symm
    rw [h1, h2]
    exact hΦ (μ f) (by rw [← h2]; exact hS1 f hf)
  obtain ⟨ρ, h_loc_19799⟩ : ∃ ρ, ρ = S.sup fun f => W (τ (c f) - c f) := ⟨_, rfl⟩
  have hρ : ρ < 1 := by rw [h_loc_19799]; exact (Finset.sup_lt_iff (by simp)).2 fun f hf => (gen f hf).2
  have hFs : ∀ f, W (c f) ≤ 1 → W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ := by
    intro f hf
    have := valuation_comparison_on_set (σ := (τ : Ψ →+* Ψ).comp (c : F →+* Ψ)) (τ := (c : F →+* Ψ))
      (I := Set.Iic ρ) (isLowerSet_Iic ρ) (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr')
      (fun r hr => lt_of_le_of_lt hr hρ) h_arg_12812 ?_ hf
    · exact ⟨this.1, this.2.2⟩
    rintro y (hy | ⟨q, hq, rfl⟩)
    · have hy' : y ∈ S := Finset.mem_coe.1 hy
      show W (τ (c y)) ≤ 1 ∧ W (c y) ≤ 1 ∧ W (τ (c y) - c y) ≤ ρ
      exact ⟨(gen y hy').1, hS1 y hy', by rw [h_loc_19799]; exact Finset.le_sup (f := fun f => W (τ (c f) - c f)) hy'⟩
    · show W (τ (c (algebraMap base_field F q))) ≤ 1 ∧ W (c (algebraMap base_field F q)) ≤ 1 ∧
        W (τ (c (algebraMap base_field F q)) - c (algebraMap base_field F q)) ≤ ρ
      rw [c.commutes, τ.commutes, sub_self, map_zero, hW.1 q]
      exact ⟨hq, hq, zero_le⟩
  obtain ⟨h_arg_8068, -⟩ := hR F Ω Ψ c e s W hW g h_loc_9278 h_arg_6960 h_loc_22057
  have hΨ : ∀ y, W y ≤ 1 → W (τ y - y) ≤ ρ := by
    intro y hy
    have := valuation_comparison_on_set (σ := (τ : Ψ →+* Ψ)) (τ := RingHom.id Ψ) (I := Set.Iic ρ) (isLowerSet_Iic ρ)
      (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr') (fun r hr => lt_of_le_of_lt hr hρ)
      (S := c '' {f | W (c f) ≤ 1} ∪ e '' {y | W (e y) ≤ 1}) (by rw [Valuation.comap_id]; exact h_arg_8068) ?_ hy
    · exact this.2.2
    rintro _ (⟨f, hf, rfl⟩ | ⟨z, hz, rfl⟩)
    · show W (τ (c f)) ≤ 1 ∧ W (c f) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ
      exact ⟨(hFs f hf).1, hf, (hFs f hf).2⟩
    · show W (τ (e z)) ≤ 1 ∧ W (e z) ≤ 1 ∧ W (τ (e z) - e z) ≤ ρ
      rw [fix, sub_self, map_zero]
      exact ⟨hz, hz, zero_le⟩
  refine ⟨Ψ, inferInstance, inferInstance, W, c, e, τ, ρ, hW, h_loc_4569, h_loc_22057, h_arg_6960, fix, ?_, hρ, ?_⟩
  · rw [h_loc_6168, pt₂, pt₁, map_sub, G.map_pt, G.map_pt]; abel
  · intro f
    by_cases hf : f = 0
    · simp [hf]
    obtain ⟨q, hq⟩ := hW.2 f
    have tan_101 : s.v q ≠ 0 := by rw [← hq]; exact (Valuation.ne_zero_iff W).2 hf
    have ha0 : algebraMap base_field Ψ q ≠ 0 := fun h0 => tan_101 (by rw [← hW.1 q, h0, map_zero])
    obtain ⟨y, hy⟩ : ∃ y, y = f * (algebraMap base_field Ψ q)⁻¹ := ⟨_, rfl⟩
    have hfy : f = y * algebraMap base_field Ψ q := by rw [hy, inv_mul_cancel_right₀ ha0]
    have hy1 : W y ≤ 1 := le_of_eq (by rw [hy, map_mul, map_inv₀, hq, hW.1 q, mul_inv_cancel₀ tan_101])
    calc W (τ f - f) = W (τ y - y) * s.v q := by
          rw [hfy, map_mul, τ.commutes, ← sub_mul, map_mul, hW.1 q]
      _ ≤ ρ * W f := by rw [hq]; exact mul_le_mul_of_nonneg_right (hΨ y hy1) zero_le

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
