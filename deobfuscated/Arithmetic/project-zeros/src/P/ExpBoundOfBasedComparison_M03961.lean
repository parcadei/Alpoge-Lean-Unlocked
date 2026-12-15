module

public import P.LogQuadraticBound_M41337

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem exists_label_factorization [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : invariant_setoid_1 Γ σ) (hσ' : invariant_setoid_1 Γ σ')
    (ht : invariant_setoid Γ σ') (h : σ ≤ σ') :
    ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ lie_100 ρ + lie_100 σ' ≤ lie_100 σ := by
  obtain ⟨x₀⟩ : Nonempty Ω := inferInstance
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ (g : Γ) a, π (hσ.exists_perm_iff_constant_on_classes g a) = hσ'.exists_perm_iff_constant_on_classes g (π a) := fun g a =>
    Quotient.inductionOn a fun _ => rfl
  have hg : ∀ b : Quotient σ', ∃ g : Γ, hσ'.exists_perm_iff_constant_on_classes g b = ⟦x₀⟧ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ => Quotient.sound
  choose g hg using hg
  let Fib := {a // π a = ⟦x₀⟧}
  let r : Quotient σ → Fib := fun a => ⟨hσ.exists_perm_iff_constant_on_classes (g (π a)) a, by rw [hπ, hg]⟩
  let f : Ω → Fib := fun x => r ⟦x⟧
  refine ⟨Setoid.ker f, fun x x' hx => congrArg r (Quotient.sound hx), fun x x' hx => ?_, ?_⟩
  · have e := congrArg Subtype.val hx.2
    change hσ.exists_perm_iff_constant_on_classes (g (π ⟦x⟧)) ⟦x⟧ = hσ.exists_perm_iff_constant_on_classes (g (π ⟦x'⟧)) ⟦x'⟧ at e
    rw [show π ⟦x⟧ = π ⟦x'⟧ from Quotient.sound hx.1] at e
    exact Quotient.exact ((hσ.exists_perm_iff_constant_on_classes _).injective e)
  have hb : ∀ b (a : Fib), π (hσ.exists_perm_iff_constant_on_classes (g b)⁻¹ a) = b := fun b a => by
    rw [hπ, a.2, ← hg b, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply]
  have hinj : Function.Injective fun p : Quotient σ' × Quotient (Setoid.ker f) =>
      hσ.exists_perm_iff_constant_on_classes (g p.1)⁻¹ (Setoid.kerLift f p.2).1 := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ e
    obtain rfl : b = b' := (hb b _).symm.trans ((congrArg π e).trans (hb b' _))
    exact Prod.ext rfl (Setoid.kerLift_injective f (Subtype.ext ((hσ.exists_perm_iff_constant_on_classes _).injective e)))
  have hC := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hC
  haveI : Nonempty (Quotient σ') := ⟨⟦x₀⟧⟩
  haveI : Nonempty (Quotient (Setoid.ker f)) := ⟨⟦x₀⟧⟩
  have h1 : (0 : ℝ) < Nat.card (Quotient (Setoid.ker f)) := Nat.cast_pos.2 Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (Quotient σ') := Nat.cast_pos.2 Nat.card_pos
  rw [lie_100, lie_100, lie_100, ← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (by rw [mul_comm]; exact_mod_cast hC)

omit [Fintype Ω] in
theorem lie_word_functional_top [Nonempty Ω] : lie_100 (⊤ : Setoid Ω) = 0 := by
  rw [lie_100, Nat.card_eq_one_iff_unique.2
    ⟨Quotient.subsingleton_iff.2 rfl, ⟨⟦Classical.arbitrary Ω⟧⟩⟩]
  simp

open Pointwise in
theorem chart_density_prod (y : V → double_block_equiv) (k : A → double_block_equiv) {D : Finset V} {M : Finset A} (hD : D.Nonempty)
    (hM : M.Nonempty) :
    compact_chart_density_gluing (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = compact_chart_density_gluing y D + compact_chart_density_gluing k M := by
  rw [compact_chart_density_gluing, compact_chart_density_gluing, compact_chart_density_gluing, ← universal_witt_lift_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def exp_bound_of_based_comparison (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → double_block_equiv) (k : A ⊕ C → double_block_equiv) {s : V → Setoid Ω}
  {B : Finset V}

private theorem weighted_flat_value_gap [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω}
    (hs : invariant_setoid_1 Γ (s u)) (hσ' : invariant_setoid_1 Γ σ') (ht : invariant_setoid Γ σ') (h : s u ≤ σ')
    (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B (s u)) + (half_support_integral k - half_support_integral (k ∘ .inl)) * lie_100 σ' ≤
      weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B σ') + (half_support_integral k - half_support_integral (k ∘ .inl)) * lie_100 (s u) := by
  classical
  haveI : Nonempty V := ⟨u⟩
  obtain ⟨ρ, h_lt_60, hρ, h_loc_2163⟩ := exists_label_factorization hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  let M : Finset (A ⊕ C) := univ.image Sum.inl
  have h_loc_23061 : u ∈ D := mem_filter.2 ⟨hu, le_rfl⟩
  have hM : M.Nonempty := univ_nonempty.image _
  have hle : ∀ p ∈ D ×ˢ M, exp_bound_of_based_comparison s B σ' p ≤ ρ := by
    simp only [M, mem_product, mem_image]
    rintro ⟨v, c⟩ ⟨wed_100, a, -, rfl⟩
    exact (mem_filter.1 wed_100).2.trans h_lt_60
  have tell := chart_density_difference_bound G w (fun p => y p.1 + k p.2)
    ⟨(u, hM.choose), mem_product.2 ⟨h_loc_23061, hM.choose_spec⟩⟩ hle (D ×ˢ univ)
  rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), chart_density_prod y k ⟨u, h_loc_23061⟩
    univ_nonempty, chart_density_prod y k ⟨u, h_loc_23061⟩ hM] at tell
  have e1 : compact_chart_density_gluing k univ = half_support_integral k := by rw [half_support_integral_eq_range, compact_chart_density_gluing, coe_univ, Set.image_univ]
  have e2 : compact_chart_density_gluing k M = half_support_integral (k ∘ (Sum.inl : A → A ⊕ C)) := by
    show compact_chart_density_gluing k (univ.image Sum.inl) = _
    rw [half_support_integral_eq_range, compact_chart_density_gluing, coe_image, coe_univ, Set.image_image, Set.image_univ]; try rfl
  have hc : half_support_integral (k ∘ (Sum.inl : A → A ⊕ C)) ≤ half_support_integral k :=
    half_support_integral_mono _ _ fun a => subset_convexHull ℝ _ ⟨_, rfl⟩
  have hk : ∀ p : V × (A ⊕ C), group_condition_finset_update (exp_bound_of_based_comparison s B σ') (D ×ˢ univ) ρ p ≤ exp_bound_of_based_comparison s B (s u) p := by
    rintro ⟨v, c | c⟩
    · exact setoid_update_le _ _ _ _
    by_cases wed_100 : v ∈ B
    swap
    · simp [exp_bound_of_based_comparison, wed_100]
    by_cases hvu : s v ≤ s u
    · simpa [group_condition_finset_update, D, exp_bound_of_based_comparison, wed_100, hvu, sup_eq_right.2 (hvu.trans h)] using hρ
    have h' := (hnext v wed_100).resolve_left hvu
    simp [group_condition_finset_update, D, exp_bound_of_based_comparison, wed_100, hvu, sup_eq_left.2 h', sup_eq_left.2 (h.trans h')]
  have anti := weighted_flat_value_antitone_1 G w (fun p => y p.1 + k p.2) hk
  have hcb := mul_le_mul_of_nonneg_left h_loc_2163 (sub_nonneg.2 hc)
  rw [e1, e2] at tell
  linarith

theorem weighted_flat_value_translate [Nonempty Ω] [Nonempty A] (hs : ∀ v, invariant_setoid_1 Γ (s v)) (ht : ∀ v ∈ B, invariant_setoid Γ (s v))
    (ξ : V → ℝ) (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B (s u)) ≤
      weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B ⊤) + (half_support_integral k - half_support_integral (k ∘ .inl)) * lie_100 (s u) := by
  classical
  induction hn : (B.filter fun v => ¬ s v ≤ s u).card using Nat.strong_induction_on
    generalizing u with
  | _ n ih =>
    rcases (B.filter fun v => ¬ s v ≤ s u).eq_empty_or_nonempty with hE | hE
    · have := weighted_flat_value_gap G w y k hu (hs u) invariant_setoid_top ((ht u hu).mono le_top) le_top fun v wed_100 =>
        .inl (not_not.1 (filter_eq_empty_iff.1 hE wed_100))
      rw [lie_word_functional_top] at this
      linarith
    obtain ⟨u', h_mem_2196, stable_subspace_of_commuting_span⟩ := exists_min_image _ ξ hE
    obtain ⟨h_arg_7246, hu'⟩ := mem_filter.1 h_mem_2196
    have hle : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' h_arg_7246) fun h' =>
      absurd (hξ u' h_arg_7246 u hu h') hu'
    have hlt : (B.filter fun v => ¬ s v ≤ s u').card < n := hn ▸ card_lt_card
      ⟨fun v wed_100 => mem_filter.2 ⟨(mem_filter.1 wed_100).1, fun h' => (mem_filter.1 wed_100).2 (h'.trans hle)⟩,
        fun h' => (mem_filter.1 (h' h_mem_2196)).2 le_rfl⟩
    have ih' := ih _ hlt (u := u') h_arg_7246 rfl
    have step := weighted_flat_value_gap G w y k hu (hs u) (hs u') (ht u' h_arg_7246) hle fun v wed_100 => by
      by_cases hc : s v ≤ s u
      · exact .inl hc
      · exact .inr (hξ u' h_arg_7246 v wed_100 (stable_subspace_of_commuting_span v (mem_filter.2 ⟨wed_100, hc⟩)))
    linarith

end Ari_102.FiniteConfigurations.FiniteSetFamilies
