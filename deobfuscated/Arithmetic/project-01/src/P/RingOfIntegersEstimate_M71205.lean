import P.ValuationPatchCover_M49207
import P.LocalLogHeightSumBound_M37283

namespace w_arith.AllDegreesForm_1
open InnerProductSpace Module Submodule

theorem ring_of_integers_estimate : integral_local_model_of_linear_independence := by
  intro exists_unimodular_congr_lower_bound_of_diag upper lower _ E _ _ n b ρ ρ' hb stable_subspace_of_commuting_span h_loc_16134
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hlo_136, h_loc_22265⟩ := exists_unimodular_congr_lower_bound_of_diag E n b hb
  have h_loc_21557 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hlo_136, span_span_of_tower]
  have height_linear_forms_le : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_loc_22265 fun y hy hy0 hy' => h_loc_16134 y (h_loc_21557 ▸ hy) hy0 (hlo_136 ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_lt_1291 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact stable_subspace_of_commuting_span _ (hlo_136 ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hei_109 : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_loc_22265 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, height_bihomogeneous_le, h_loc_18213⟩ := exists_normalizing_integer_matrix b₁ (by positivity) height_linear_forms_le hei_109
  set L := span ℤ (Set.range b₁)
  have int_109 : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := lattice_bound_of_linear_independent L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span int_109) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply int_109 i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hlo_136]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := height_bihomogeneous_le j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := h_loc_18213 c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end w_arith.AllDegreesForm_1
