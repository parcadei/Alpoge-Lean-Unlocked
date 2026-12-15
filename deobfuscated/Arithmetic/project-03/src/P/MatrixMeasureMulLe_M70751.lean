module
public import P.ExistsBoundAfterMatrixMap_M19511

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {E F : Type} [Field E] [Field F] [Algebra base_field E] [Algebra base_field F] {g : ℕ} {s : AbsoluteValueExtensionPoint}

public theorem gram_sum_zero_base_change.eq (h : gram_sum_zero_base_change) (j : E →ₐ[base_field] F) {φ ψ : E} {x T : Fin g → E}
    (e : gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ T) : gram_form_eq_quadratic_of_sum base_field (j φ) (j ∘ x) = gram_form_eq_quadratic_of_sum base_field (j ψ) (j ∘ T) := by
  have := (h base_field E base_field F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).1 (by
    simpa [gram_form_eq_quadratic_of_sum, add_neg_eq_zero] using e)
  simpa [gram_form_eq_quadratic_of_sum, add_neg_eq_zero] using this

private theorem lifted_field_basis_comp (j : E ≃ₐ[base_field] F) {v : Valuation E ℝ≥0} {T : Fin g → E} (h : IntegralDifferentialBasis v T) :
    IntegralDifferentialBasis (v.comap (j.symm : F →+* E)) (j ∘ T) := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := base_field) (S := E) (A := F) fun c => (j.commutes c).symm
  refine ⟨⟨h.basis.1.map' (f := (j : E →ₐ[base_field] F)) j.injective, ?_⟩, fun i => by simpa using h.mem i, fun f hf => ?_⟩
  · have := h.basis.2
    have e : (adjoin base_field (Set.range T)).map (j : E →ₐ[base_field] F) = adjoin base_field (Set.range (j ∘ T)) := by
      rw [adjoin_map, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin base_field (Set.range T)).equivMap (j : E →ₐ[base_field] F)).trans
      (equivOfEq e)).toRingEquiv j.toRingEquiv (RingHom.ext fun _ => rfl)
  · obtain ⟨a, ha, hd⟩ := h.span (j.symm f) hf
    refine ⟨j ∘ a, fun i => by simpa using ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map base_field base_field E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [show algebraMap E F (j.symm f) = f from j.apply_symm_apply f] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul F (a i) _).symm

private theorem weighted_local_height_le_map (h : gram_sum_zero_base_change) (j : E ≃ₐ[base_field] F) (φ : E) (x : Fin g → E) :
    weighted_local_height s φ x ≤ weighted_local_height s (j φ) (j ∘ x) :=
  iSup₂_le fun _ _ => iSup_le fun ⟨wed_100, T, ψ, hT, e, ht⟩ => le_weighted_local_height ⟨wed_100.exi_108 (j.symm : F →ₐ[base_field] E), j ∘ T, j ψ,
    lifted_field_basis_comp j hT, h.eq (j : E →ₐ[base_field] F) e, by simpa using ht⟩

private theorem mat_101 (c : base_field) (φ : E) (x : Fin g → E) :
    s.v c * weighted_local_height s φ x ≤ weighted_local_height s (algebraMap base_field E c * φ) x := by
  simp only [weighted_local_height.eq_1 s φ, ENNReal.mul_iSup]
  refine iSup₂_le fun _ _ => iSup_le fun ⟨wed_100, T, ψ, hT, e, ht⟩ => ?_
  rw [← ENNReal.coe_mul]
  refine le_weighted_local_height ⟨wed_100, T, algebraMap base_field E c * ψ, hT, ?_, by rw [map_mul, wed_100.const, ht]⟩
  simp only [gram_form_eq_quadratic_of_sum, mul_smul] at e ⊢
  rw [e]

public theorem valued_field_condition_14 : core_condition_iota := by
  intro h E F _ _ _ _ s g φ x
  refine ⟨fun c hc => le_antisymm ?_ (mat_101 c φ x), fun j => le_antisymm ?_ (weighted_local_height_le_map h j φ x)⟩
  · have := mul_le_mul_right (mat_101 (s := s) c⁻¹ (algebraMap base_field E c * φ) x) (s.v c)
    rwa [← mul_assoc, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, ENNReal.coe_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · simpa [Function.comp_def] using weighted_local_height_le_map (s := s) h j.symm (j φ) (j ∘ x)

end w_arith.AbelianHeights_1.Dual
