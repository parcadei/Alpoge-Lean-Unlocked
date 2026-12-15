module
public import P.UpdateEquivariantDomainMap_M03559

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueDistributions_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

section intermediate_field_polynomial_condition_10

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

theorem card_fibre_eq_card_kernel (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (y : Y) :
    (Finset.univ.filter fun x => π x = y).card = (Finset.univ.filter fun x => π x = 0).card := by
  symm
  refine Finset.card_bij' (fun x _ => T y x) (fun x _ => T (-y) x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, zero_add]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hπ, hx, add_neg_cancel]
  · intro x _
    exact hT y x
  · intro x _
    have h := hT (-y) x
    rwa [neg_neg] at h

theorem card_eq_mul_card_zero_fiber (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) :
    Fintype.card X = Fintype.card Y * (Finset.univ.filter fun x => π x = 0).card := by
  rw [← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (by intro x _; simp),
    Finset.sum_congr rfl (fun y _ => card_fibre_eq_card_kernel π T hπ hT y), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

theorem card_preimage_eq_mul_card_zero_fiber (π : X → Y) (T : Y → X → X) (hπ : ∀ y x, π (T y x) = π x + y)
    (hT : ∀ y x, T (-y) (T y x) = x) (S : Finset Y) :
    (Finset.univ.filter fun x => π x ∈ S).card =
      S.card * (Finset.univ.filter fun x => π x = 0).card := by
  have h : ∀ y ∈ S, ((Finset.univ.filter fun x => π x ∈ S).filter fun x => π x = y).card =
      (Finset.univ.filter fun x => π x = 0).card := by
    intro y hy
    rw [← card_fibre_eq_card_kernel π T hπ hT y, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hy, h⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := S) (by intro x hx; simpa using hx),
    Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

end intermediate_field_polynomial_condition_10

def equivariant_residue_encoding {G : Type} {κ m N N₁ : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (q : residue_family G κ m → ℕ) (α : residue_family G κ m)
    (p : (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁)) : ZMod N × ZMod N₁ :=
  ((p.2.1 α.1.1).2 (α.1.2, α.2), p.2.2 α)

def residue_parameter_map {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (q : residue_family G κ m → ℕ)
    (α : residue_family G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁)) :
    (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁) :=
  (p.1, fun h => ((p.2.1 h).1, (p.2.1 h).2 +
      if h = α.1.1 then (Pi.single (α.1.2, α.2) y.1 : NormalizedWeightCoordinates κ m → ZMod N) else 0),
    p.2.2 + (Pi.single α y.2 : residue_family G κ m → ZMod N₁))

theorem residue_family_product_bound {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    (q : residue_family G κ m → ℕ) (α : residue_family G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁)) :
    equivariant_residue_encoding 𝓔 q α (residue_parameter_map 𝓔 q α y p) = equivariant_residue_encoding 𝓔 q α p + y := by
  rcases y with ⟨t, s⟩
  simp [equivariant_residue_encoding, residue_parameter_map]

theorem residue_family_product_estimate {G : Type} [DecidableEq G] {κ m N N₁ : ℕ} (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    (q : residue_family G κ m → ℕ) (α : residue_family G κ m) (y : ZMod N × ZMod N₁)
    (p : (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁)) :
    residue_parameter_map 𝓔 q α (-y) (residue_parameter_map 𝓔 q α y p) = p := by
  rcases y with ⟨t, s⟩
  rcases p with ⟨Z, γ, D⟩
  simp only [residue_parameter_map, Prod.fst_neg, Prod.snd_neg]
  refine Prod.ext rfl (Prod.ext (funext fun h => ?_) ?_)
  · by_cases hh : h = α.1.1
    · subst hh
      simp [Pi.single_neg]
    · simp [hh]
  · simp [Pi.single_neg]

theorem card_carry_pairs_le_sq {N N₁ : ℕ} [NeZero N] [NeZero N₁] :
    (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card ≤ N₁ * N₁ := by
  calc (Finset.univ.filter fun y : ZMod N × ZMod N₁ => N ≤ y.1.val + y.2.val).card
      ≤ ((Finset.univ : Finset (ZMod N₁)) ×ˢ Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y.2, N - 1 - y.1.val)) ?_ ?_
        · intro y hy
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_setOf_eq] at hy
          have h2 := ZMod.val_lt y.2
          simp only [Finset.coe_product, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_range, Set.mem_prod, Set.mem_univ, Finset.coe_range, Set.mem_Iio]
          omega
        · intro mixed_anticommutator_eq_scaled_delta _ y2 _ h
          simp only [Prod.mk.injEq] at h
          have h1 := ZMod.val_lt mixed_anticommutator_eq_scaled_delta.1
          have h2 := ZMod.val_lt y2.1
          exact Prod.ext (ZMod.val_injective N (by omega)) h.1
    _ = N₁ * N₁ := by simp [ZMod.card]

theorem equivariant_residue_carry_bound {G : Type} {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    {q : residue_family G κ m → ℕ} (Z : ∀ α : residue_family G κ m, ZMod (q α)) (γ : G → EquivariantDomainMap 𝓔 N) (D : residue_family G κ m → ZMod N₁)
    (h : ∀ α : residue_family G κ m, ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val < N) :
    equivariant_residue_action 𝓔 N (combine_residue_families_1 (q := fun _ => N₁) Z D) γ = equivariant_residue_action 𝓔 N Z (update_equivariant_domain_map 𝓔 N N₁ γ D) := by
  funext α
  have wed_100 : ((γ α.1.1).2 (α.1.2, α.2) + (((D α).val : ℕ) : ZMod N)).val =
      ((γ α.1.1).2 (α.1.2, α.2)).val + (D α).val := by
    rw [ZMod.val_add, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show (D α).val < N by have := h α; omega), Nat.mod_eq_of_lt (h α)]
  simp only [equivariant_residue_action, update_equivariant_domain_map, complex_period_condition.residue_translate, combine_residue_families_1, twist_equivariant_map, domain_weight_vector, Prod.mk.eta]
  rw [wed_100]
  push_cast
  ring

theorem residue_shift_assoc_exception_card {G : Type} [Fintype G] [DecidableEq G] {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁]
    (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (q : residue_family G κ m → ℕ) [∀ α, NeZero (q α)] {τ : ℝ}
    (hτ : ((Fintype.card (residue_family G κ m) * N₁ : ℕ) : ℝ) ≤ τ * N) :
    ((Finset.univ.filter fun p : (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁) =>
        equivariant_residue_action 𝓔 N (combine_residue_families_1 (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          equivariant_residue_action 𝓔 N p.1 (update_equivariant_domain_map 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (∀ α : residue_family G κ m, ZMod (q α)) * Fintype.card (G → EquivariantDomainMap 𝓔 N) *
        Fintype.card (residue_family G κ m → ZMod N₁)) := by
  letI : DecidableEq ((∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁)) :=
    Classical.decEq _
  set S : Finset (ZMod N × ZMod N₁) := Finset.univ.filter fun y => N ≤ y.1.val + y.2.val with hS
  have hsub : (Finset.univ.filter fun p : (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) ×
        (residue_family G κ m → ZMod N₁) =>
        equivariant_residue_action 𝓔 N (combine_residue_families_1 (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          equivariant_residue_action 𝓔 N p.1 (update_equivariant_domain_map 𝓔 N N₁ p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun α : residue_family G κ m => Finset.univ.filter fun p => equivariant_residue_encoding 𝓔 q α p ∈ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra eva_108
    push_neg at eva_108
    apply hp
    apply equivariant_residue_carry_bound
    intro α
    have h := eva_108 α
    simpa [hS, equivariant_residue_encoding] using h
  have hY : Fintype.card (ZMod N × ZMod N₁) = N * N₁ := by simp [ZMod.card]
  have hF : ∀ α : residue_family G κ m, (Finset.univ.filter fun p => equivariant_residue_encoding 𝓔 q α p ∈ S).card * N ≤
      N₁ * Fintype.card ((∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁)) := by
    intro α
    have h1 := card_preimage_eq_mul_card_zero_fiber (equivariant_residue_encoding (N := N) (N₁ := N₁) 𝓔 q α) (residue_parameter_map 𝓔 q α)
      (residue_family_product_bound 𝓔 q α) (residue_family_product_estimate 𝓔 q α) S
    have h2 := card_eq_mul_card_zero_fiber (equivariant_residue_encoding (N := N) (N₁ := N₁) 𝓔 q α) (residue_parameter_map 𝓔 q α)
      (residue_family_product_bound 𝓔 q α) (residue_family_product_estimate 𝓔 q α)
    have h3 : S.card ≤ N₁ * N₁ := card_carry_pairs_le_sq
    rw [hY] at h2
    rw [h1, h2]
    set F := (Finset.univ.filter fun p => equivariant_residue_encoding (N := N) (N₁ := N₁) 𝓔 q α p = 0).card
    calc S.card * F * N ≤ N₁ * N₁ * F * N := by gcongr
      _ = N₁ * (N * N₁ * F) := by ring
  have hU := Finset.card_biUnion_le (s := Finset.univ)
    (t := fun α : residue_family G κ m => Finset.univ.filter fun p => equivariant_residue_encoding 𝓔 q α p ∈ S)
  have hsum : (∑ α : residue_family G κ m, (Finset.univ.filter fun p => equivariant_residue_encoding 𝓔 q α p ∈ S).card) * N ≤
      Fintype.card (residue_family G κ m) * (N₁ * Fintype.card ((∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) ×
        (residue_family G κ m → ZMod N₁))) := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ _α : residue_family G κ m, N₁ * Fintype.card ((∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) ×
          (residue_family G κ m → ZMod N₁)) := Finset.sum_le_sum fun α _ => hF α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hb := (Nat.mul_le_mul_right N ((Finset.card_le_card hsub).trans hU)).trans hsum
  have hX : (Fintype.card ((∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁)) : ℝ) =
      Fintype.card (∀ α : residue_family G κ m, ZMod (q α)) * Fintype.card (G → EquivariantDomainMap 𝓔 N) *
        Fintype.card (residue_family G κ m → ZMod N₁) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  rw [← hX]
  have hR : ((Finset.univ.filter fun p : (∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) ×
        (residue_family G κ m → ZMod N₁) =>
        equivariant_residue_action 𝓔 N (combine_residue_families_1 (q := fun _ => N₁) p.1 p.2.2) p.2.1 ≠
          equivariant_residue_action 𝓔 N p.1 (update_equivariant_domain_map 𝓔 N N₁ p.2.1 p.2.2)).card : ℝ) * N ≤
      (Fintype.card (residue_family G κ m) : ℝ) * (N₁ * Fintype.card ((∀ α : residue_family G κ m, ZMod (q α)) ×
        (G → EquivariantDomainMap 𝓔 N) × (residue_family G κ m → ZMod N₁))) := by
    exact_mod_cast hb
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcx : (0 : ℝ) ≤ Fintype.card ((∀ α : residue_family G κ m, ZMod (q α)) × (G → EquivariantDomainMap 𝓔 N) ×
      (residue_family G κ m → ZMod N₁)) := Nat.cast_nonneg _
  push_cast at hτ
  have h_le_367 := mul_le_mul_of_nonneg_right hτ hcx
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end ResidueDistributions_1

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
