import P.TendstoOfFlatValuationTransfer_M08963

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

theorem intermediate_field_norm_criterion : valuation_extension_property_16 := by
  intro F M _ _ _ r I h A B hA hB
  obtain ⟨c, hc⟩ := h.low A hA
  refine ⟨c, fun n => ?_⟩
  have h0 : ∀ j : ℕ, (n + c) • is_algebraic_of_mem_adjoin_1 id A - j • is_algebraic_of_mem_adjoin_1 id B ≤ (n + c) • is_algebraic_of_mem_adjoin_1 id A := fun j =>
    sub_le_self _ (nsmul_nonneg (matrix_intertwining_size_nonneg id B) j)
  have h1 : ∀ j d : ℕ, ring_prime_ideal_condition F (EquivariantPeriodMap F ((n + c) • is_algebraic_of_mem_adjoin_1 id A - j • is_algebraic_of_mem_adjoin_1 id B)) d →
      ring_prime_ideal_condition F (EquivariantPeriodMap F ((n + c) • is_algebraic_of_mem_adjoin_1 id A)) (d + j * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro d hd
      rw [succ_nsmul, ← sub_sub] at hd
      exact (ih _ (h.cut A B hA hB (n + c) _ d (h0 j) hd)).mono subset_rfl (le_of_eq (by ring))
  obtain ⟨d, h2, h3⟩ := ((h.upper A hA (n + c)).mono (EquivariantPeriodMap.mono (h0 (n + c))) le_rfl).exists_point_of_homogeneous_zero
  exact ⟨d, by rwa [smul_sub], h1 _ d h3 _ (hc n)⟩

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
