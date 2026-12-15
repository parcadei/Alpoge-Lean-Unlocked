import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private abbrev group_fiber (δ : Γ) : Type := {g : Γ // g ∉ Subgroup.zpowers δ}

private theorem eq_zero_at_one_of_inv_neg (hC : NormalizedGroupWeight W δ) : W 1 = 0 := by
  have h := hC.inv 1
  rw [inv_one] at h
  omega

private theorem group_form_swap (hC : NormalizedGroupWeight W δ) (g h : Γ) : exists_involution_transversal W h g = -exists_involution_transversal W g h := by
  have h1 := hC.inv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold exists_involution_transversal
  omega

private theorem group_pairing_self (hC : NormalizedGroupWeight W δ) (g : Γ) : exists_involution_transversal W g g = 0 := by
  unfold exists_involution_transversal
  rw [inv_mul_cancel, eq_zero_at_one_of_inv_neg hC]
  ring

private theorem transversal_triangle_bound (g h k : Γ) :
    exists_involution_transversal W g h + exists_involution_transversal W h k - exists_involution_transversal W g k = exists_involution_transversal W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold exists_involution_transversal
  rw [e]
  ring

private theorem ne_one_of_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ 1 :=
  fun h => hg (h ▸ one_mem _)

private theorem ne_inv_of_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ δ⁻¹ :=
  fun h => hg (h ▸ inv_mem (Subgroup.mem_zpowers δ))

private theorem weight_conjugate (hC : NormalizedGroupWeight W δ) (g : Γ) : W (δ⁻¹ * g * δ) = W g := by
  by_cases h1 : g = 1
  · subst h1; simp
  by_cases h2 : g = δ⁻¹
  · subst h2; simp
  have ha := hC.least (g * δ) (fun h => h2 (eq_inv_of_mul_eq_one_left h))
    (fun h => h1 (by simpa using h))
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold exists_involution_transversal at ha hb
  rw [← mul_assoc] at ha
  omega

private theorem group_weight_conjugation_invariant (hC : NormalizedGroupWeight W δ) (g h : Γ) :
    exists_involution_transversal W (δ⁻¹ * g * δ) (δ⁻¹ * h * δ) = exists_involution_transversal W g h := by
  have e : (δ⁻¹ * g * δ)⁻¹ * (δ⁻¹ * h * δ) = δ⁻¹ * (g⁻¹ * h) * δ := by group
  unfold exists_involution_transversal
  rw [e, weight_conjugate hC, weight_conjugate hC, weight_conjugate hC]

private theorem group_weight_right_translate_eq_one (hC : NormalizedGroupWeight W δ) {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    exists_involution_transversal W g (g * δ) = 1 := by
  have h1 := ne_one_of_not_mem_zpowers hg
  have h2 := ne_inv_of_not_mem_zpowers hg
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold exists_involution_transversal at hb ⊢
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  omega

private theorem inv_conj_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ⁻¹ * g * δ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (inv_mem (Subgroup.mem_zpowers δ))).mp
    ((mul_mem_cancel_right (Subgroup.mem_zpowers δ)).mp h))

private theorem conj_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ * g * δ⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.mem_zpowers δ)).mp
    ((mul_mem_cancel_right (inv_mem (Subgroup.mem_zpowers δ))).mp h))

private theorem pow_mul_not_mem_zpowers {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    δ ^ n * g ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n)).mp h)

private theorem not_mem_zpowers_mul_inv_pow {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    g * (δ ^ n)⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_right
    (inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n))).mp h)

private theorem strict_total_order_of_normalized_weight (hC : NormalizedGroupWeight W δ) :
    IsStrictTotalOrder (group_fiber δ) (fun a b => exists_involution_transversal W a.1 b.1 = 1) where
  trichotomous a b hab hba := by
    by_contra eva_108
    rcases hC.unit a.1 b.1 (ne_one_of_not_mem_zpowers a.2) (ne_one_of_not_mem_zpowers b.2)
      (fun h => eva_108 (Subtype.ext h)) with h | h
    · exact hab h
    · exact hba (by rw [group_form_swap hC, h]; rfl)
  irrefl a := by
    simp [group_pairing_self hC]
  trans a b e hab hbe := by
    have hcyc := transversal_triangle_bound (W := W) a.1 b.1 e.1
    have hae : a.1 ≠ e.1 := by
      intro h
      rw [← h, group_form_swap hC] at hbe
      omega
    have hab' : a.1 ≠ b.1 := by
      intro h
      rw [← h, group_pairing_self hC] at hab
      omega
    have h_loc_18397 : b.1 ≠ e.1 := by
      intro h
      rw [← h, group_pairing_self hC] at hbe
      omega
    have hu := hC.unit (a.1⁻¹ * b.1) (a.1⁻¹ * e.1)
      (fun h => hab' (inv_mul_eq_one.mp h)) (fun h => hae (inv_mul_eq_one.mp h))
      (fun h => h_loc_18397 (mul_left_cancel h))
    have wed_100 := hC.unit a.1 e.1 (ne_one_of_not_mem_zpowers a.2) (ne_one_of_not_mem_zpowers e.2) hae
    omega

theorem group_order_criterion : geometric_condition_2 := by
  intro h_loc_5865 Γ _ W δ hC
  classical
  have := strict_total_order_of_normalized_weight hC
  let _ : LinearOrder (group_fiber δ) := linearOrderOfSTO (fun a b => exists_involution_transversal W a.1 b.1 = 1)
  have hlt : ∀ a b : group_fiber δ, a < b ↔ exists_involution_transversal W a.1 b.1 = 1 := fun _ _ => Iff.rfl
  let z₀ : group_fiber δ → group_fiber δ := fun t => ⟨δ⁻¹ * t.1 * δ, inv_conj_not_mem_zpowers t.2⟩
  have hz₀ : StrictMono z₀ := fun a b h => by
    rw [hlt] at h ⊢
    exact (group_weight_conjugation_invariant hC a.1 b.1).trans h
  have hsurj : Function.Surjective z₀ := fun t =>
    ⟨⟨δ * t.1 * δ⁻¹, conj_not_mem_zpowers t.2⟩, Subtype.ext (by simp only [z₀]; group)⟩
  let z : group_fiber δ ≃o group_fiber δ := StrictMono.orderIsoOfSurjective z₀ hz₀ hsurj
  have h_loc_22553 : ∀ t, (z t).1 = δ⁻¹ * t.1 * δ := fun _ => rfl
  have h_loc_11490 : ∀ (n : ℕ) (t : group_fiber δ), ((⇑z)^[n] t).1 = (δ ^ n)⁻¹ * t.1 * δ ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_loc_22553, ih, pow_succ]
      group
  have h_loc_3218 : ∀ (x : group_fiber δ) (n : ℕ),
      (⟨x.1 * (δ ^ n)⁻¹, not_mem_zpowers_mul_inv_pow x.2 n⟩ : group_fiber δ) ≤ x := by
    intro x n
    induction n with
    | zero => exact le_of_eq (Subtype.ext (by simp))
    | succ n ih =>
      refine le_trans (le_of_lt ?_) ih
      rw [hlt]
      have e : x.1 * (δ ^ n)⁻¹ = x.1 * (δ ^ (n + 1))⁻¹ * δ := by rw [pow_succ]; group
      show exists_involution_transversal W (x.1 * (δ ^ (n + 1))⁻¹) (x.1 * (δ ^ n)⁻¹) = 1
      rw [e]
      exact group_weight_right_translate_eq_one hC (not_mem_zpowers_mul_inv_pow x.2 (n + 1))
  have h_loc_11972 : ∀ s t : group_fiber δ, ∃ n : ℕ, t < (⇑z)^[n] s := by
    intro s t
    obtain ⟨n, hn⟩ := hC.height_one_prime_tower t.1 t.2 s.1 s.2
    refine ⟨n, ?_⟩
    let v : group_fiber δ := ⟨δ ^ n * t.1, pow_mul_not_mem_zpowers t.2 n⟩
    let u : group_fiber δ := ⟨v.1 * (δ ^ n)⁻¹, not_mem_zpowers_mul_inv_pow v.2 n⟩
    have hus : u < s := lt_of_le_of_lt (h_loc_3218 v n) ((hlt v s).mpr hn)
    have hu : (⇑z)^[n] u = t := Subtype.ext (by rw [h_loc_11490]; simp only [u, v]; group)
    rw [← hu]
    exact z.strictMono.iterate n hus
  obtain ⟨c, hc, hcz, hcg⟩ := h_loc_5865 (group_fiber δ) z h_loc_11972
  refine ⟨c, hc, ?_, ?_⟩
  · intro s t t' ht
    have e : t' = z t := Subtype.ext (by rw [h_loc_22553, ht])
    rw [e, hcz]
  · intro φ h_ne_zero_1024 h_loc_13066 s t s' t' hs ht
    have hmem : ∀ u : group_fiber δ, φ u.1 ∉ Subgroup.zpowers δ := by
      intro u h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      exact u.2 (Subgroup.mem_zpowers_iff.mpr ⟨k, φ.injective (by rw [map_zpow, h_ne_zero_1024, hk])⟩)
    let f : group_fiber δ → group_fiber δ := fun u => ⟨φ u.1, hmem u⟩
    have hf : StrictMono f := by
      intro a b h
      rw [hlt] at h ⊢
      show exists_involution_transversal W (φ a.1) (φ b.1) = 1
      unfold exists_involution_transversal at h ⊢
      rw [← map_inv, ← map_mul, h_loc_13066, h_loc_13066, h_loc_13066]
      exact h
    have hfz : ∀ u, f (z u) = z (f u) := by
      intro u
      apply Subtype.ext
      show φ (δ⁻¹ * u.1 * δ) = δ⁻¹ * φ u.1 * δ
      rw [map_mul, map_mul, map_inv, h_ne_zero_1024]
    rw [show s' = f s from Subtype.ext hs, show t' = f t from Subtype.ext ht]
    exact hcg f hf hfz s t

end w_arith.PolynomialLinearAlgebra_1.Order
