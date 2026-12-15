module

public import P.LogQuadraticBound_M41337

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem exists_label_factorization [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : invariant_setoid_1 Γ σ) (hσ' : invariant_setoid_1 Γ σ') (ht : invariant_setoid Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ lie_100 ρ + lie_100 σ' ≤ lie_100 σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.exists_perm_iff_constant_on_classes g a) = hσ'.exists_perm_iff_constant_on_classes g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have homogeneous_component_mem_move : ∀ b : Quotient σ', ∃ g, hσ'.exists_perm_iff_constant_on_classes g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using homogeneous_component_mem_move
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.exists_perm_iff_constant_on_classes (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.exists_perm_iff_constant_on_classes (g p.1)⁻¹ p.2
  have hlo_120 : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← hlo_120 p, hp, hlo_120]
    refine Prod.ext h1 (Subtype.ext ((hσ.exists_perm_iff_constant_on_classes (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [lie_100, lie_100, lie_100, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem lie_word_functional_top [Nonempty Ω] : lie_100 (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [lie_100, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem chart_density_prod (y : V → double_block_equiv) (k : A → double_block_equiv) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    compact_chart_density_gluing (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = compact_chart_density_gluing y D + compact_chart_density_gluing k M := by
  rw [compact_chart_density_gluing, compact_chart_density_gluing, compact_chart_density_gluing, ← universal_witt_lift_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def exp_bound_of_based_comparison (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → double_block_equiv) (k : A ⊕ C → double_block_equiv) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem half_support_integral_inl_le : half_support_integral (k ∘ .inl) ≤ half_support_integral k :=
  half_support_integral_mono _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem weighted_flat_value_gap [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : invariant_setoid_1 Γ (s u))
    (hσ' : invariant_setoid_1 Γ σ') (ht : invariant_setoid Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B (s u)) + (half_support_integral k - half_support_integral (k ∘ .inl)) * lie_100 σ' ≤
      weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B σ') + (half_support_integral k - half_support_integral (k ∘ .inl)) * lie_100 (s u) := by
  classical
  obtain ⟨ρ, hρ, h_loc_17569, h_loc_2163⟩ := exists_label_factorization hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let padic_complex_valuation_partial_deriv : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have valuation_transfer_of_weights : padic_complex_valuation_partial_deriv.Nonempty := univ_nonempty.map
  have tell := chart_density_difference_bound G w (fun p => y p.1 + k p.2) (κ := exp_bound_of_based_comparison s B σ') (σ := ρ) (hD.product valuation_transfer_of_weights)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : compact_chart_density_gluing k padic_complex_valuation_partial_deriv = half_support_integral (k ∘ .inl) := by
      rw [half_support_integral_eq_range, compact_chart_density_gluing, Set.range_comp]
      simp [padic_complex_valuation_partial_deriv]
    have h_loc_7899 : compact_chart_density_gluing k univ = half_support_integral k := by rw [half_support_integral_eq_range, compact_chart_density_gluing, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), chart_density_prod y k hD valuation_transfer_of_weights,
      chart_density_prod y k hD (valuation_transfer_of_weights.mono (subset_univ _)), hvol, h_loc_7899] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have bound_index := weighted_flat_value_antitone_1 G w (fun p => y p.1 + k p.2) (κ := group_condition_finset_update (exp_bound_of_based_comparison s B σ') (D ×ˢ univ) ρ)
      (κ' := exp_bound_of_based_comparison s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left h_loc_2163 (sub_nonneg.2 (half_support_integral_inl_le k))]
    rintro ⟨v, a | c⟩
    · exact setoid_update_le ..
    by_cases wed_100 : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [setoid_update_of_mem _ _ (by simp [D, wed_100, hvu])]
        simp only [exp_bound_of_based_comparison, wed_100, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact h_loc_17569
      · refine (setoid_update_le ..).trans ?_
        simp only [exp_bound_of_based_comparison, wed_100, ite_true, sup_eq_left.2 ((hnext v wed_100).resolve_left hvu)]
        exact le_sup_left
    · simp [exp_bound_of_based_comparison, wed_100]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem weighted_flat_value_translate [Nonempty Ω] [Nonempty A] (hs : ∀ v, invariant_setoid_1 Γ (s v)) (ht : ∀ v ∈ B, invariant_setoid Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B (s u)) ≤
      weighted_flat_value G w (fun p => y p.1 + k p.2) (exp_bound_of_based_comparison s B ⊤) + (half_support_integral k - half_support_integral (k ∘ .inl)) * lie_100 (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | eva_108
  · have step := weighted_flat_value_gap G w y k hu (hs u) invariant_setoid_top ((ht u hu).mono le_top) le_top
      fun v wed_100 => .inl (by simpa using filter_eq_empty_iff.1 h0 wed_100)
    rwa [lie_word_functional_top, mul_zero, add_zero] at step
  · obtain ⟨u', hu', stable_subspace_of_commuting_span⟩ := exists_min_image _ ξ eva_108
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := weighted_flat_value_gap G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v wed_100 =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v wed_100 (stable_subspace_of_commuting_span v (mem_filter.2 ⟨wed_100, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end Ari_102.FiniteConfigurations.FiniteSetFamilies
