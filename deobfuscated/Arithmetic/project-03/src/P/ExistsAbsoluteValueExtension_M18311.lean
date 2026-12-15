module
public import P.WittCoordinateRelations_M53833
public import P.ExistsAnalyticInverseAdd_M04009

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open NumberField Neron_1 IntermediateField
open scoped TensorProduct

private theorem exists_absolute_value_extension {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra base_field F] {a : L →+* base_field} {ψ : K →+* F} (h : ProperFlatModel a ψ) (φ : K →ₐ[L] K) :
    ∃ ν : F →ₐ[base_field] F, ∀ y, ν (ψ y) = ψ (φ y) := by
  let _ := a.toAlgebra
  let _ := (ψ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L base_field F := .of_algebraMap_eq fun y => RingHom.congr_fun h.1 y
  have := valuation_realizes_local_ring.number_field_embedding_property a
  let ψ' : K →ₐ[L] F := ⟨ψ, fun _ => rfl⟩
  let μ : ∀ _ : K →ₐ[L] F, base_field ⊗[L] K →ₐ[base_field] F := fun k => Algebra.TensorProduct.lift (Algebra.ofId _ _) k
    fun _ _ => .all _ _
  have inj : Function.Injective (μ ψ') := by
    let b := Module.Basis.ofVectorSpace L K
    have li := h.2.1
    rw [show (algebraMap L K).toAlgebra = ‹Algebra L K› from Algebra.algebra_ext _ _ fun _ => rfl,
      show (algebraMap base_field F).toAlgebra = ‹Algebra base_field F› from Algebra.algebra_ext _ _ fun _ => rfl] at li
    refine (μ ψ').toLinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis base_field b).span_eq ?_
    rw [show (μ ψ').toLinearMap ∘ Algebra.TensorProduct.basis base_field b = ψ ∘ b from funext fun i => by simp [μ, ψ'],
      linearIndependent_iff_finset_linearIndependent]
    exact fun t => (linearIndependent_equiv t.equivFin.symm).1
      (li _ _ (b.linearIndependent.comp _ (Subtype.val_injective.comp t.equivFin.symm.injective)))
  have : IsDomain (base_field ⊗[L] K) := inj.isDomain (μ ψ').toRingHom
  have exists_bounded_conjugate_fields : IsField (base_field ⊗[L] K) := Algebra.TensorProduct.isField_of_isAlgebraic L base_field K (.inl inferInstance)
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective (μ ψ') := fun y => by
    let _ := exists_bounded_conjugate_fields.toField
    refine (Subfield.closure_le (t := (μ ψ').toRingHom.fieldRange)).2 ?_ (h.2.2 ▸ Subfield.mem_top y)
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, (μ ψ').commutes c⟩, ⟨1 ⊗ₜ x, by simp [μ, ψ']⟩]
  refine ⟨(μ (ψ'.comp φ)).comp (AlgEquiv.ofBijective _ ⟨inj, exists_theta_mem_mul_with_smul_identity⟩).symm, fun y => ?_⟩
  have e : (AlgEquiv.ofBijective _ ⟨inj, exists_theta_mem_mul_with_smul_identity⟩).symm (ψ y) = 1 ⊗ₜ y :=
    (AlgEquiv.symm_apply_eq _).2 (show ψ y = μ ψ' (1 ⊗ₜ y) by simp [μ, ψ'])
  exact (congrArg (μ (ψ'.comp φ)) e).trans (by simp [μ, ψ'])

public theorem ring_property_2 : ring_hypothesis_2 := by
  intro K₀ hA hF L K F _ _ _ _ _ _ a ψ hψ g s w O T φ hs hT hb fix
  obtain ⟨ν, hν⟩ := exists_absolute_value_extension hψ φ
  obtain ⟨v, wed_100, fr, cut⟩ := K₀.dual_dedekind_condition L K F a ψ hψ g s w O T hs hT hb
  have h_loc_14781 : ∀ (n : ℕ) x, x ∈ O ↔ map_of_equiv_add_smul v (ν ^ n) (ψ x) ≤ 1 := fun n => by
    induction n with
    | zero => exact cut
    | succ n ih => exact fun x => by rw [← fix, ih, ← hν, pow_succ]; rfl
  have pl := fun n : ℕ => hA L K F a ψ hψ g s w O T (map_of_equiv_add_smul v (ν ^ n)) hs hT hb
    (fun c => (congrArg v ((ν ^ n).commutes c)).trans (wed_100.const c)) (h_loc_14781 n)
  have := fr.basis.2
  obtain ⟨i, j, lt, e⟩ := (hF (adjoin base_field (Set.range (ψ ∘ T))) F 
    (v.comap (algebraMap (adjoin base_field (Set.range (ψ ∘ T))) F))).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => map_of_equiv_add_smul v (ν ^ n)) fun n => by
      refine Valuation.ext (R := adjoin base_field (Set.range (ψ ∘ T))) fun ⟨x, hx⟩ => ?_
      obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 hx
      change map_of_equiv_add_smul v (ν ^ n) (_ / _) = v (_ / _)
      rw [map_div₀, map_div₀, K₀.dual_valuation_property_1 F s _ g _ (pl n).1 (pl n).2 P, K₀.dual_valuation_property_1 F s _ g _ (pl n).1 (pl n).2 Q,
        K₀.dual_valuation_property_1 F s _ g _ wed_100 fr P, K₀.dual_valuation_property_1 F s _ g _ wed_100 fr Q]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact ⟨ν, _, m + 1, hν, m.succ_pos, .trans (by rw [add_assoc, pow_add ν i]; rfl) e.symm, (pl i).1, (pl i).2, h_loc_14781 i⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
