module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.FieldEmbeddingOfRelativeAlgebraicClosu_M99488

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.fractional_ideal_condition_3

theorem integral_extension_map {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
    (a : L →+* base_field) (ψ : K →+* F) (hK : ∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K))
    (hψ : ψ.comp (algebraMap L K) = (algebraMap base_field F).comp a) {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent L x) : LinearIndependent base_field (ψ ∘ x) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  letI : Algebra L base_field := a.toAlgebra
  haveI : IsScalarTower ℚ L base_field := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ base_field) ((algebraMap L base_field).comp (algebraMap ℚ L))) r
  let L₁ : IntermediateField L base_field := IntermediateField.adjoin L (Set.range g)
  haveI : FiniteDimensional L L₁ := IntermediateField.finiteDimensional_adjoin fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).tower_top
  let j₁ : L₁ →+* F := (algebraMap base_field F).comp L₁.val.toRingHom
  let S₃ : Subfield F := Subfield.closure (Set.range j₁ ∪ Set.range ψ)
  let p : L₁ →+* S₃ := j₁.codRestrict S₃ fun l => Subfield.subset_closure (Or.inl ⟨l, rfl⟩)
  let q : K →+* S₃ := ψ.codRestrict S₃ fun k => Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
  have hpq : p.comp (algebraMap L L₁) = q.comp (algebraMap L K) := by
    ext l
    show algebraMap base_field F (L₁.val (algebraMap L L₁ l)) = ψ (algebraMap L K l)
    rw [AlgHom.commutes]
    exact (RingHom.congr_fun hψ l).symm
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range p ∪ Set.range q) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    let T : Subfield F := (Subfield.closure (Set.range p ∪ Set.range q)).map S₃.subtype
    have hT : S₃ ≤ T := by
      show Subfield.closure _ ≤ T
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨p l, Subfield.subset_closure (Or.inl ⟨l, rfl⟩), rfl⟩
      · exact ⟨q k, Subfield.subset_closure (Or.inr ⟨k, rfl⟩), rfl⟩
    obtain ⟨w, hw, hwz⟩ := hT z.2
    rwa [show w = z from Subtype.ext hwz] at hw
  have hcomp := w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.place_bound_under_extension.field_embedding_of_relative_algebraic_closure (L := L) (K := K) p q
    (fun y hy => hK y hy.isIntegral) hpq nonvanishing_on_closed_ball_of_frequently
  have e1 : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
  letI : Algebra L₁ S₃ := p.toAlgebra
  obtain ⟨-, h2, -⟩ := hcomp
  rw [e1] at h2
  have h_loc_6367 := h2 n x hx
  let l : Fin n → L₁ := fun i => ⟨g i, IntermediateField.subset_adjoin L _ ⟨i, rfl⟩⟩
  have hcoe : ((∑ i ∈ s, l i • q (x i) : S₃) : F) = ∑ i ∈ s, g i • (ψ ∘ x) i := by
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hsum : ∑ i ∈ s, l i • q (x i) = 0 := Subtype.ext (hcoe.trans hg)
  exact congrArg Subtype.val (linearIndependent_iff'.1 h_loc_6367 s l hsum i hi)

end w_arith.AbelianHeights_1.Dual.fractional_ideal_condition_3

namespace w_arith.AbelianHeights_1.Dual

public theorem integral_field_condition_3 : auxiliary_condition := by
  intro L K F _ _ _ _ _ _ a ψ hK hψ htop
  refine ⟨hψ, ?_, ?_⟩
  · have e1 : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have e2 : (algebraMap base_field F).toAlgebra = ‹Algebra base_field F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [e1, e2]
    intro n x hx
    exact fractional_ideal_condition_3.integral_extension_map a ψ hK hψ x hx
  · have h := congrArg IntermediateField.toSubfield htop
    rwa [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] at h

end w_arith.AbelianHeights_1.Dual
