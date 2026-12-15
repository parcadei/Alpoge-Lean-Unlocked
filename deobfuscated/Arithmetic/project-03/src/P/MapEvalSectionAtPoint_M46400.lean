module
public import P.EvalSectionAtPoint_M88671

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial IntermediateField Corollaries_1.Curves_1

private theorem map_eval_section_at_point {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (φ : k[X][X]) (t y : K) :
    algebraMap K E (eval_section_at_point φ t y) = eval_section_at_point φ (algebraMap K E t) (algebraMap K E y) := by
  unfold eval_section_at_point
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => (aeval_algebraMap_apply E t p).symm

private theorem mem_span_of_mul_mem_span {k E : Type} [Field k] [Field E] [Algebra k E] {t b c : E}
    {s : Set E} (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) (hb : c * b ∈ Submodule.span k⟮t⟯ s) :
    b ∈ Submodule.span k⟮t⟯ s := by
  have := Submodule.smul_mem _ ((⟨c, hc⟩ : k⟮t⟯)⁻¹) hb
  rwa [Algebra.smul_def, map_inv₀, IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ hc0]
    at this

theorem simple_extension_valuation_property : number_field_valuation_condition_94 := by
  intro hlo_136 hint hgen n k K E _ _ _ _ _ _ _ _ G φ t y r hG h_le_7775 h_loc_12324 hr rea_104
  obtain ⟨trace_bound_of_entry_bounds, commuting_matrix_polynomial_relation⟩ := hlo_136 k K E G t y _ r n hG h_le_7775.1 hr rea_104
  set t' := algebraMap K E t
  set y' := algebraMap K E y
  set ℓ := aeval t' G.leadingCoeff
  have hne_106 : G ≠ 0 := ne_zero_of_natDegree_gt hG.natDegree_pos
  have hℓ : ℓ ≠ 0 := fun h => trace_bound_of_entry_bounds ⟨_, leadingCoeff_ne_zero.2 hne_106, h⟩
  have ht : t' ≠ 0 := fun h => trace_bound_of_entry_bounds (by rw [h]; exact isAlgebraic_zero)
  have h_mem_2261 : ℓ ∈ k⟮t'⟯ := by
    have : ℓ = algebraMap k⟮t'⟯ E (aeval (AdjoinSimple.gen k t') G.leadingCoeff) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this]
    exact Subtype.mem _
  have scaled_root_bound : eval_section_at_point G t' y' = 0 := by
    rw [← map_eval_section_at_point, show eval_section_at_point G t y = 0 from hG.root, map_zero]
  rw [map_eval_section_at_point] at rea_104
  have h := hgen k E t' (Fin n × Fin 2)
    (fun p => (ℓ * y') ^ (p.1 : ℕ) * (ℓ ^ n * r) ^ (p.2 : ℕ)) (2 * n ^ 2) trace_bound_of_entry_bounds
    (eq_top_iff.2 <| commuting_matrix_polynomial_relation ▸ Submodule.span_le.2 ?_)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht hne_106 h_le_7775 h_loc_12324 scaled_root_bound rea_104 p.1.2 p.2.2).1)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht hne_106 h_le_7775 h_loc_12324 scaled_root_bound rea_104 p.1.2 p.2.2).2)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  · rintro _ ⟨p, rfl⟩
    refine mem_span_of_mul_mem_span (pow_mem h_mem_2261 ((p.1 : ℕ) + n * p.2))
      (pow_ne_zero _ hℓ) (Submodule.subset_span ⟨p, ?_⟩)
    simp only [mul_pow, pow_add, pow_mul]
    ring

end Corollaries_1.ArithmeticHeights_1
