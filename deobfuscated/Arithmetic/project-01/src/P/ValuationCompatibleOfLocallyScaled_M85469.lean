module
public import P.WittCoordinateRelations_M53833

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra base_field F] {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} {K K' : Subfield F} {π : base_field}

public theorem PrimePowerFiberScaling.mono (h : PrimePowerFiberScaling s v K π) (le : K' ≤ K) (hπ : algebraMap base_field F π ∈ K') : PrimePowerFiberScaling s v K' π :=
  ⟨hπ, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (le hx)⟩

public theorem valuation_compatible_of_locally_scaled (h : LocallyScaledValuation s v) : valuation_compatible s v := ⟨h.const, fun x => by
  obtain rfl | x₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨K, π, h₁, -, -, -, h₂⟩ := h.level {x}
  obtain ⟨n, e⟩ := h₂ x (h₁ (by simp)) x₀
  exact ⟨π ^ n, by rw [map_zpow₀, e]⟩⟩

public theorem independent_triple_id (h : valuation_compatible s v) : IndependentTriple s v (AlgHom.id base_field F) (Algebra.ofId base_field F) := fun n x hx e => by
  simpa [Algebra.smul_def, mul_comm, h.1] using hx e

public theorem extended_valuation_ring_condition : ring_coefficient_condition := by
  classical
  intro K₀ hC hU F _ _ s v v' S C wed_100 hv'
  obtain ⟨L₀, full, un⟩ := hU s
  obtain ⟨K₁, π₁, s₁, l₁⟩ := wed_100.level S
  obtain ⟨K₂, π₂, s₂, l₂⟩ := hv'.level S
  obtain ⟨L₁, π, s₃, l₃⟩ := (K₀.dual_valuation_criterion s).1.level (insert π₁ (insert π₂ C))
  have lv := un base_field s.v L₁ π (fun _ => rfl) l₃
  generalize hL : Subfield.closure ((L₁ : Set base_field) ∪ algebraMap base_field base_field '' L₀) = L at lv
  have h_le_7118 : L₀ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inr ⟨c, hc, rfl⟩)
  have le₁ : L₁ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inl hc)
  have key : ∀ {u : Valuation F ℝ≥0} {K : Subfield F} {ρ}, LocallyScaledValuation s u → (S : Set F) ⊆ K → PrimePowerFiberScaling s u K ρ → ρ ∈ L →
      PrimePowerFiberScaling s u (Subfield.closure (S ∪ algebraMap base_field F '' L)) π := fun {u K ρ} hu sub l hρ => by
    have l' := un F u K ρ hu.const l
    have w := valuation_compatible_of_locally_scaled hu
    have e : map_of_equiv_add_smul u (Algebra.ofId base_field F) = s.v := Valuation.ext hu.const
    refine (hC F base_field F (AlgHom.id _ _) (Algebra.ofId _ _) s u w (L ⊓ Subfield.comap (algebraMap base_field F)
      (Subfield.closure (K ∪ algebraMap base_field F '' L₀))) _ L ρ π
      (independent_triple_id w) (fun c hc => (full c hc).imp fun d hd => ⟨⟨h_le_7118 hd.1, Subfield.subset_closure (.inr ⟨d, hd.1, rfl⟩)⟩,
        hd.2⟩) ⟨hρ, l'.1⟩ (fun _ h => h.2) (fun _ h => h.1) l' (e ▸ lv)).1.mono (Subfield.closure_mono
        (Set.union_subset_union (fun x hx => ⟨x, Subfield.subset_closure (.inl (sub hx)), rfl⟩) subset_rfl))
      (Subfield.subset_closure (.inr ⟨π, lv.1, rfl⟩))
  exact ⟨L, π, fun c hc => (full c hc).imp fun d hd => ⟨h_le_7118 hd.1, hd.2⟩, lv.1, fun c hc => le₁ (s₃ (by simp [show c ∈ C from hc])),
    key wed_100 s₁ l₁ (le₁ (s₃ (by simp))), key hv' s₂ l₂ (le₁ (s₃ (by simp)))⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
