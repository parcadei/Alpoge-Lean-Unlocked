import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.RelativelyClosedPullbackField
open Matrix
open Fintype (card)
open SiegelGeometry (DifferentialHeightData)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem differential_height_block_diagonal {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : DifferentialHeightData c Q w) (h' : DifferentialHeightData c Q' w') : DifferentialHeightData c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
  obtain ⟨s, p, e, q⟩ := h
  obtain ⟨s', p', e', q'⟩ := h'
  refine ⟨s.fromBlocks (by simp) s', ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i) (j | j)
    · simpa using e i j
    · simpa using (p i).le
    · simpa using (p' i).le
    · simpa using e' i j
  · intro m
    have hm := q (m ∘ Sum.inl)
    have hm' := q' (m ∘ Sum.inr)
    have key : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      simp only [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
        add_zero, zero_add, Function.comp_apply]
    rw [key, Fintype.sum_sum_type, mul_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hm hm'

theorem lower_left_block_intertwines {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem from_blocks_intertwines {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {Δ : Subgroup Γ}

theorem local_parameter_lower_left {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : local_parameter R b.toBlocks₂₁ = (local_parameter R b).toBlocks₂₁ := by
  ext; rfl

theorem local_parameter_from_blocks {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    local_parameter R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (local_parameter R a) 0 := by
  simp [local_parameter, fromBlocks_map]

theorem lower_left_block_mem_hom {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.pol_100 L') (L.pol_100 L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [local_parameter_lower_left]; exact lower_left_block_intertwines (local_parameter ℝ b) hb.1
  · rw [local_parameter_lower_left]; exact lower_left_block_intertwines (local_parameter compatible_residues b) (hb.2 s hs)

theorem block_matrix_mem_hom {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.pol_100 L') (L.pol_100 L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [local_parameter_from_blocks]; exact from_blocks_intertwines (local_parameter ℝ a) ha.1
  · rw [local_parameter_from_blocks]; exact from_blocks_intertwines (local_parameter compatible_residues a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem transpose_mul_block_diagonal (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.pol_100 L').jᵀ * local_parameter ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * local_parameter ℝ E) 0 0 (L'.jᵀ * local_parameter ℝ E') := by
  simp [DerivationEmbeddingInvariance.pol_100, local_parameter, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end TorsionPoints_1.P.RelativelyClosedPullbackField

open TorsionPoints_1 Matrix in
theorem TorsionPoints_1.P.analytic_bound_of_arithmetic_data (h_arg_7413 : TorsionPoints_1.residue_matrix_condition_6) (torsion_matrix_condition_1 : TorsionPoints_1.residue_ring_matrix_condition) (torsion_matrix_condition_3 : TorsionPoints_1.modular_residue_matrix_condition) : TorsionPoints_1.number_field_absolute_value_condition_17 := by
  unfold number_field_absolute_value_condition_17 LieFactorIsomorphism
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE hle_121 hw hw' hP
  have h_mem_2178 := (h_arg_7413 Γ ι κ L L').2.2.2.2 χ E E' hE hle_121
  have hA := (torsion_matrix_condition_1 Γ (ι ⊕ κ) (L.pol_100 L') χ _ Δ h_mem_2178).1
  have hS := torsion_matrix_condition_3 (ι ⊕ κ) R N c ((L.pol_100 L').jᵀ * local_parameter ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.pol_100 L') (L.pol_100 L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [TorsionPoints_1.P.RelativelyClosedPullbackField.transpose_mul_block_diagonal]; exact TorsionPoints_1.P.RelativelyClosedPullbackField.differential_height_block_diagonal hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem TorsionPoints_1.P.RelativelyClosedPullbackField.low (hS (TorsionPoints_1.P.RelativelyClosedPullbackField.block_matrix_mem_hom ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : TorsionPoints_1.P.RelativelyClosedPullbackField.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨TorsionPoints_1.P.RelativelyClosedPullbackField.lower_left_block_mem_hom hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
