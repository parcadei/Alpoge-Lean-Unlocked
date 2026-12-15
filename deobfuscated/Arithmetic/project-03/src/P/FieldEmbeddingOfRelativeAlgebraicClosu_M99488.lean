module
public import P.DedekindIntegralExtensionCondition_M89971
public import P.IntegralExtensionComparison_M32284

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.place_bound_under_extension
open Module
open scoped TensorProduct

theorem intermediate_field_integrality_11 : dedekind_number_field_condition_55 := by
  intro L K L₂ K₂ _ _ _ _ _ _ _ _ _ q hK hcomp htop x hx
  letI : Algebra L K₂ := ((algebraMap L₂ K₂).comp (algebraMap L L₂)).toAlgebra
  haveI : IsScalarTower L L₂ K₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra K K₂ := q.toAlgebra
  haveI : IsScalarTower L K K₂ := IsScalarTower.of_algebraMap_eq fun l => RingHom.congr_fun hcomp l
  have hint : ∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K) :=
    fun y hy => hK y hy.isAlgebraic
  set E₁ : IntermediateField L K₂ := (IsScalarTower.toAlgHom L L₂ K₂).fieldRange with h_arg_12875
  have e₀ := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom L L₂ K₂)
  haveI : FiniteDimensional L E₁ := e₀.toLinearEquiv.finiteDimensional
  have h_loc_9427 : finrank L E₁ = finrank L L₂ := e₀.toLinearEquiv.finrank_eq.symm
  have hxL : IsIntegral L x := isIntegral_trans (R := L) (A := L₂) x hx.isIntegral
  haveI : FiniteDimensional L (IntermediateField.adjoin L {x}) :=
    IntermediateField.adjoin.finiteDimensional hxL
  set E₂ : IntermediateField L K₂ := E₁ ⊔ IntermediateField.adjoin L {x} with h_arg_2288
  haveI : FiniteDimensional L E₂ := IntermediateField.finiteDimensional_sup _ _
  have hF₁ : IsField (TensorProduct L K L₂) := AbelianHeightPlaces.is_field_tensor_of_relatively_closed hint
  have hF₂ : IsField (TensorProduct L K E₂) := AbelianHeightPlaces.is_field_tensor_of_relatively_closed hint
  set P₁ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K K₂)
    (IsScalarTower.toAlgHom L L₂ K₂) with h_arg_6274
  set P₂ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K K₂) E₂.val with h_arg_14277
  have h_inj_17 : Function.Injective P₁ := AbelianHeightPlaces.injective_of_is_field hF₁ P₁.toRingHom
  have h_inj_88 : Function.Injective P₂ := AbelianHeightPlaces.injective_of_is_field hF₂ P₂.toRingHom
  have h_surj_35 : Function.Surjective P₁ := by
    let S : Subfield K₂ :=
      { P₁.range.toSubring with
        inv_mem' := by
          rintro _ ⟨t, rfl⟩
          by_cases ht : t = 0
          · exact ⟨0, by simp [ht]⟩
          obtain ⟨s, hs⟩ := hF₁.mul_inv_cancel ht
          refine ⟨s, ?_⟩
          change P₁ s = (P₁ t)⁻¹
          exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, hs, map_one]) }
    have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range (algebraMap L₂ K₂) ∪ Set.range q) = ⊤ := by
      have := congrArg IntermediateField.toSubfield htop
      rwa [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] at this
    have hS : Subfield.closure (Set.range (algebraMap L₂ K₂) ∪ Set.range q) ≤ S := by
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨l, rfl⟩
        exact ⟨1 ⊗ₜ l, by simp [P₁]⟩
      · rintro _ ⟨k, rfl⟩
        exact ⟨k ⊗ₜ 1, by simp [P₁]; rfl⟩
    rw [nonvanishing_on_closed_ball_of_frequently] at hS
    intro z
    exact hS (Subfield.mem_top z)
  let e₁ := LinearEquiv.ofBijective P₁.toLinearMap ⟨h_inj_17, h_surj_35⟩
  haveI : FiniteDimensional K K₂ := e₁.finiteDimensional
  have h1 : finrank K K₂ = finrank L L₂ := by
    rw [← e₁.finrank_eq, Module.finrank_baseChange]
  have h2 : finrank L E₂ ≤ finrank K K₂ := by
    rw [← Module.finrank_baseChange (R := K) (S := L) (M' := E₂)]
    exact LinearMap.finrank_le_finrank_of_injective (f := P₂.toLinearMap) h_inj_88
  have heq : E₁ = E₂ :=
    IntermediateField.eq_of_le_of_finrank_le le_sup_left (by rw [h_loc_9427, ← h1]; exact h2)
  have h_mem_2165 : x ∈ E₂ := (le_sup_right : IntermediateField.adjoin L {x} ≤ E₂)
    (IntermediateField.mem_adjoin_simple_self L x)
  rw [← heq] at h_mem_2165
  obtain ⟨l, hl⟩ := h_mem_2165
  exact ⟨l, hl⟩

theorem field_embedding_of_relative_algebraic_closure {L K L₃ K₃ : Type} [Field L] [CharZero L] [Field K] [Algebra L K]
    [Field L₃] [Algebra L L₃] [FiniteDimensional L L₃] [Field K₃] (p : L₃ →+* K₃) (q : K →+* K₃)
    (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K))
    (hpq : p.comp (algebraMap L L₃) = q.comp (algebraMap L K))
    (nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range p ∪ Set.range q) = ⊤) :
    IsCompositum_1 (algebraMap L L₃) (algebraMap L K) p q := by
  letI : Algebra L₃ K₃ := p.toAlgebra
  letI : Algebra L K₃ := (p.comp (algebraMap L L₃)).toAlgebra
  haveI : IsScalarTower L L₃ K₃ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q' : K →ₐ[L] K₃ := { q with commutes' := fun l => (RingHom.congr_fun hpq l).symm }
  have hF : IsField (K ⊗[L] L₃) :=
    AbelianHeightPlaces.is_field_tensor_of_relatively_closed fun y hy => hK y hy.isAlgebraic
  have hA : IsField (q'.fieldRange ⊗[L] L₃) :=
    (Algebra.TensorProduct.congr (AlgEquiv.ofInjectiveField q').symm AlgEquiv.refl).toMulEquiv.isField
      hF
  have h_le_986 : q'.fieldRange.LinearDisjoint L₃ := IntermediateField.LinearDisjoint.of_isField hA
  refine ⟨hpq.symm, fun n x hx => ?_, nonvanishing_on_closed_ball_of_frequently⟩
  have hinst : ‹Algebra L K› = (algebraMap L K).toAlgebra := Algebra.algebra_ext _ _ fun _ => rfl
  have hx' : LinearIndependent L x := by
    rw [hinst]
    exact hx
  let a : Fin n → q'.fieldRange := fun i => ⟨q (x i), x i, rfl⟩
  have ha : LinearIndependent L a := by
    refine linearIndependent_iff'.2 fun s g hg i hi => linearIndependent_iff'.1 hx' s g ?_ i hi
    have hg' : ∑ k ∈ s, g k • (a k : K₃) = 0 := by simpa using congrArg Subtype.val hg
    have key : q (∑ k ∈ s, g k • x k) = ∑ k ∈ s, g k • (a k : K₃) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * q (x k)) (RingHom.congr_fun hpq (g k)).symm
    apply q.injective
    rw [key, map_zero, hg']
  exact h_le_986.linearIndependent_left ha

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.place_bound_under_extension
