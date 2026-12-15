module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal ENNReal

namespace extension_product_bound

theorem valuation_difference_bound_of_generators {F : Type} [Field F] [Algebra base_field F] {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0}
    (wed_100 : LocallyScaledValuation s v) {G : Set F} {α : F ≃ₐ[base_field] F} {ρ : ℝ≥0} (h_loc_7310 : ρ < 1)
    (hG : ∀ a ∈ G, v a ≤ 1 ∧ v (α a - a) ≤ ρ)
    (exists_valuation_extension_adjoin : ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure G, ∃ b ∈ Subring.closure G, v b = 1 ∧ x * b = a)
    (y : F) : v (α y - y) ≤ ρ * v y := by
  have ring : ∀ a ∈ Subring.closure G, v a ≤ 1 ∧ v (α a - a) ≤ ρ := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem x hx => exact hG x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy =>
      refine ⟨v.map_add_le hx.1 hy.1, ?_⟩
      rw [map_add, show α x + α y - (x + y) = (α x - x) + (α y - y) by ring]
      exact v.map_add_le hx.2 hy.2
    | neg x _ hx =>
      refine ⟨by rw [Valuation.map_neg]; exact hx.1, ?_⟩
      rw [map_neg, show -α x - -x = -(α x - x) by ring, Valuation.map_neg]
      exact hx.2
    | mul x y _ _ hx hy =>
      have hαx : v (α x) ≤ 1 := by
        rw [show α x = x + (α x - x) by ring]
        exact v.map_add_le hx.1 (hx.2.trans h_loc_7310.le)
      refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, ?_⟩
      rw [map_mul, show α x * α y - x * y = α x * (α y - y) + (α x - x) * y by ring]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' hαx hy.2
          _ = ρ := one_mul _
      · rw [map_mul]
        calc _ ≤ ρ * 1 := mul_le_mul' hx.2 hy.1
          _ = ρ := mul_one _
  have int : ∀ x, v x ≤ 1 → v (α x - x) ≤ ρ := fun x hx => by
    obtain ⟨a, ha, b, hb, vb, hxb⟩ := exists_valuation_extension_adjoin x hx
    have bounded_relation_complexity_of_section_coordinate := ring a ha
    have norm_leading_coeff_mul_le := ring b hb
    have h_loc_22865 : v (α b) = 1 := by
      rw [show α b = b + (α b - b) by ring, v.map_add_eq_of_lt_left (by rw [vb]; exact norm_leading_coeff_mul_le.2.trans_lt h_loc_7310), vb]
    have key : (α x - x) * (α b * b) = (α a - a) * b - a * (α b - b) := by
      have : α x * α b = α a := by rw [← map_mul, hxb]
      linear_combination b * this - α b * hxb
    have : v ((α x - x) * (α b * b)) ≤ ρ := by
      rw [key]
      refine v.map_sub_le ?_ ?_
      · rw [map_mul, vb, mul_one]
        exact bounded_relation_complexity_of_section_coordinate.2
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' bounded_relation_complexity_of_section_coordinate.1 norm_leading_coeff_mul_le.2
          _ = ρ := one_mul _
    rwa [map_mul, map_mul, h_loc_22865, vb, mul_one, mul_one] at this
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨K, π, hK, -, h_loc_21154, -, hn⟩ := wed_100.level {y}
  obtain ⟨n, hn⟩ := hn y (hK (by simp)) hy
  have valuation_nat_eq_one_of_comap_eq : v (algebraMap base_field F (π ^ (-n))) * v y = 1 := by
    rw [wed_100.const, map_zpow₀, hn, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (s.v.ne_zero_iff.2 h_loc_21154))]
  have h := int (algebraMap base_field F (π ^ (-n)) * y) (by rw [map_mul, valuation_nat_eq_one_of_comap_eq])
  rw [map_mul, AlgEquiv.commutes, ← mul_sub, map_mul] at h
  calc v (α y - y) = (v (algebraMap base_field F (π ^ (-n))) * v y) * v (α y - y) := by rw [valuation_nat_eq_one_of_comap_eq, one_mul]
    _ = v y * (v (algebraMap base_field F (π ^ (-n))) * v (α y - y)) := by ring
    _ ≤ v y * ρ := mul_le_mul' le_rfl h
    _ = ρ * v y := mul_comm _ _

theorem automorphism_of_independent_embeddings {F₁ F₂ F : Type} [Field F₁] [Field F₂] [Field F] [Algebra base_field F₁] [Algebra base_field F₂]
    [Algebra base_field F] {i₁ : F₁ →ₐ[base_field] F} {i₂ : F₂ →ₐ[base_field] F} (hP : independent_embeddings i₁ i₂) {α : F ≃ₐ[base_field] F}
    (h₁ : ∀ a, α (i₁ a) = i₁ a) (h₂ : ∀ a, α (i₂ a) = i₂ a) (y : F) : α y = y := by
  have e : Set.EqOn (α : F →+* F) (RingHom.id F) (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact h₂ a
    · exact h₁ a
  exact RingHom.eqOn_field_closure e (by rw [hP.2.2]; exact Subfield.mem_top y)

theorem triple_product_double_exp_bound {c N₁ N₂ R : ℝ≥0∞} (h : ∀ a < N₁, ∀ b < N₂, c * (a * b) ≤ R) : c * (N₁ * N₂) ≤ R := by
  rw [show c * (N₁ * N₂) = N₂ * (N₁ * c) by ring]
  refine ENNReal.mul_le_of_forall_lt fun b hb X hX => le_trans (mul_le_mul' le_rfl hX.le) ?_
  rw [show b * (N₁ * c) = N₁ * (c * b) by ring]
  refine ENNReal.mul_le_of_forall_lt fun a ha d hd => ?_
  calc a * d ≤ a * (c * b) := mul_le_mul' le_rfl hd.le
    _ = c * (a * b) := by ring
    _ ≤ R := h a ha b hb

theorem le_weighted_local_height {F : Type} [Field F] [Algebra base_field F] {g : ℕ} {s : AbsoluteValueExtensionPoint} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t) : (t : ℝ≥0∞) ≤ weighted_local_height s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field φ x) t => (t : ℝ≥0∞)) h)

end extension_product_bound

open extension_product_bound in
public theorem valuation_measure_criterion : core_condition_theta := by
  intro hconst h_loc_84 hlift h_arg_11584 E₁ F₁ _ _ _ _ _ _ E₂ F₂ _ _ _ _ _ _ F _ _ i₁ i₂ s l g φ₁ x₁ φ₂ x₂ σ₁ σ₂ σ τ y
    ζ hl d₁ d₂ hP h₁ h₂ h₃ h₄ hy hζ hrel
  have h_le_207 := ((hconst s).2.2.2 l ζ hl hζ).1
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  have h_loc_18371 : τ y ≠ 0 := (map_ne_zero τ).2 hy
  have h_loc_4598 : σ y ≠ 0 := (map_ne_zero σ).2 hy
  have ζ' : algebraMap base_field F ζ ≠ 1 := fun e => hζ1 ((algebraMap base_field F).injective (by rw [e, map_one]))
  have phi_apply_ne_zero : σ₁ ≠ 1 := fun e => by
    have fix := automorphism_of_independent_embeddings hP (α := σ) (fun a => by rw [h₁ a, e, AlgEquiv.one_apply]) h₂
    simp only [fix] at hrel
    have : (algebraMap base_field F ζ - 1) * (y * τ y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hy h_loc_18371)))
  have psi_apply_ne_zero : σ₂ ≠ 1 := fun e => by
    have fix := automorphism_of_independent_embeddings hP (α := τ) h₃ (fun a => by rw [h₄ a, e, AlgEquiv.one_apply])
    simp only [fix] at hrel
    have : (algebraMap base_field F ζ - 1) * (σ y * y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero h_loc_4598 hy)))
  have bound : ∀ (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (t₂ ρ₁ ρ₂ : ℝ≥0), LocallyScaledValuation s v₁ →
      top_form_bound s v₂ (gram_form_eq_quadratic_of_sum base_field (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)) t₂ →
      ρ₁ < 1 → (∀ y, v₁ (σ₁ y - y) ≤ ρ₁ * v₁ y) → ρ₂ < 1 → (∀ y, v₂ (σ₂ y - y) ≤ ρ₂ * v₂ y) →
      s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    intro v₁ v₂ t₂ ρ₁ ρ₂ p₁ hn₂ h_arg_4571 c₁ h_arg_662 c₂
    obtain ⟨T, -, hT, -⟩ := ((h_loc_84 F₂ s v₂ g).2 _ _ hn₂).1
    obtain ⟨v, wed_100, hv₁, hv₂, h_loc_19293⟩ := h_arg_11584 F₁ F₂ F i₁ i₂ s v₁ v₂ g T hP p₁ hT
    have hσ := valuation_difference_bound_of_generators wed_100 h_arg_4571 (α := σ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₁ b, ← map_sub, hv₁]
        exact (c₁ b).trans (mul_le_of_le_one_right' hb)
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₂ b, sub_self, map_zero]
        exact zero_le) h_loc_19293
    have hτ := valuation_difference_bound_of_generators wed_100 h_arg_662 (α := τ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₃ b, sub_self, map_zero]
        exact zero_le
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₄ b, ← map_sub, hv₂]
        exact (c₂ b).trans (mul_le_of_le_one_right' hb)) h_loc_19293
    have hu1 : v (τ y / y - 1) ≤ ρ₂ := by
      rw [show τ y / y - 1 = (τ y - y) / y by rw [sub_div, div_self hy], map_div₀,
        div_le_iff₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hy))]
      exact hτ y
    have valuation_eq_one_iff_mem_and_inv : v (τ y / y) = 1 := by
      rw [show τ y / y = 1 + (τ y / y - 1) by ring,
        v.map_add_eq_of_lt_left (by rw [map_one]; exact hu1.trans_lt h_arg_662), map_one]
    have h_loc_20974 : σ (τ y / y) = algebraMap base_field F ζ * (τ y / y) := by
      rw [map_div₀, div_eq_iff h_loc_4598]
      field_simp
      linear_combination hrel
    have key : s.v (ζ - 1) ≤ ρ₁ * ρ₂ := by
      have h := hσ (τ y / y - 1)
      rw [map_sub σ, map_one σ, h_loc_20974, show algebraMap base_field F ζ * (τ y / y) - 1 - (τ y / y - 1) =
        algebraMap base_field F (ζ - 1) * (τ y / y) by rw [map_sub (algebraMap base_field F), map_one]; ring, map_mul, valuation_eq_one_iff_mem_and_inv, mul_one,
        wed_100.const] at h
      exact h.trans (mul_le_mul' le_rfl hu1)
    rw [← h_le_207, ← mul_pow]
    exact pow_le_pow_left₀ zero_le key _
  refine triple_product_double_exp_bound fun a ha b hb => ?_
  lift a to ℝ≥0 using ha.ne_top
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v₁, t₁, ρ₁, hn₁, ht₁, hl₁, c₁⟩ := hlift E₁ F₁ s l g φ₁ x₁ σ₁ a hl d₁ phi_apply_ne_zero ha
  obtain ⟨v₂, t₂, ρ₂, hn₂, ht₂, hl₂, c₂⟩ := hlift E₂ F₂ s l g φ₂ x₂ σ₂ b hl d₂ psi_apply_ne_zero hb
  have hρ : s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    rcases c₁ with rfl | ⟨h_arg_4571, c₁⟩
    · rwa [one_pow, one_mul]
    rcases c₂ with rfl | ⟨h_arg_662, c₂⟩
    · rwa [one_pow, mul_one]
    exact bound v₁ v₂ t₂ ρ₁ ρ₂ hn₁.1 hn₂ h_arg_4571 c₁ h_arg_662 c₂
  refine le_trans ?_ (mul_le_mul' (le_weighted_local_height hn₁) (le_weighted_local_height hn₂))
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc s.v l * (a * b) ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) * (a * b) := mul_le_mul' hρ le_rfl
    _ = (a * ρ₁ ^ (l - 1)) * (b * ρ₂ ^ (l - 1)) := by ring
    _ ≤ t₁ * t₂ := mul_le_mul' ht₁ ht₂

end w_arith.AbelianHeights_1.Dual
