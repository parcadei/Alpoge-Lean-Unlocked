module
public import P.GeometricIndependenceCondition_M22121

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry

private lemma section_value_restrict_2 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {W U : Y.Opens} (hWU : W ≤ U) (hP : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    AbelianVariety_1.sectionValue_1 P W (Y.presheaf.map (homOfLE hWU).op s) =
      AbelianVariety_1.sectionValue_1 P U s := by
  have h_loc_16544 : ⊤ ≤ P ⁻¹ᵁ U := fun y hy => hWU (hP hy)
  unfold AbelianVariety_1.sectionValue_1
  simp only [hP, h_loc_16544, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma germ_to_function_field_restrict_1 {Y : Scheme} [IrreducibleSpace Y] {W U : Y.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U) (s : Γ(Y, U)) :
    (Y.germToFunctionField W).hom (Y.presheaf.map (homOfLE hWU).op s) =
      (Y.germToFunctionField U).hom s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem geometric_linear_independence : geometric_span_condition := by
  intro h_loc_9143 F _ A σ U t u N M hM hu hN n c f h V hV h_ne_zero_681 hf com_102 hsum
  choose PolynomialLocusMeasures h_loc_10156 s hs intermediate_field_valuation_condition_holds_3 using com_102
  obtain ⟨z0, h_loc_8439⟩ := h_ne_zero_681
  let pt : Spec (.of ℂ) := default
  let x0 : A.toOver.left := (Additive.toMul (A.matrix_period_point u N M z0)).left.base pt
  have hx0 : ∀ k, x0 ∈ PolynomialLocusMeasures k := fun k =>
    (intermediate_field_valuation_condition_holds_3 k z0 h_loc_8439).1 (show pt ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  let S : A.toOver.left.Opens :=
    ⟨⋂ k, (PolynomialLocusMeasures k : Set A.toOver.left), isOpen_iInter_of_finite fun k => (PolynomialLocusMeasures k).isOpen⟩
  obtain ⟨W, h_analytic_53, h_arg_12461, h_loc_8291⟩ := exists_isAffineOpen_mem_and_subset (U := S) (Set.mem_iInter.2 hx0)
  have hWU : ∀ k, W ≤ PolynomialLocusMeasures k := fun k x hx => Set.mem_iInter.1 (h_loc_8291 hx) k
  have h_loc_8593 : Nonempty W := ⟨⟨x0, h_arg_12461⟩⟩
  let s' : Fin n → Γ(A.toOver.left, W) := fun k =>
    A.toOver.left.presheaf.map (homOfLE (hWU k)).op (s k)
  let V' := V ∩ {z | ⊤ ≤ (Additive.toMul (A.matrix_period_point u N M z)).left ⁻¹ᵁ W}
  have hcont : Continuous fun z : Fin A.dim → ℂ => N.mulVec (((M : ℂ)⁻¹) • z) :=
    Continuous.matrix_mulVec continuous_const (continuous_const_smul _)
  have h_loc_2616 : IsOpen V' := hV.inter ((hu.analytic_ball_subalgebra W 0).1.preimage hcont)
  have h_loc_8973 : z0 ∈ V' := by
    refine ⟨h_loc_8439, ?_⟩
    intro y _
    obtain rfl : y = pt := Subsingleton.elim (α := ↥(Spec (CommRingCat.of ℂ))) y pt
    exact h_arg_12461
  refine h_loc_9143 F A σ U t u N M hM hu hN W h_loc_8593 h_analytic_53 V' h_loc_2616 ⟨z0, h_loc_8973⟩ (fun z hz => hz.2) n c s'
    ?_ ?_
  · have h_loc_18476 : (fun k => (A.toOver.left.germToFunctionField W).hom (s' k)) = f :=
      funext fun k => (germ_to_function_field_restrict_1 (hWU k) (s k)).trans (hs k)
    rw [h_loc_18476]
    exact hf
  · intro z hz
    calc ∑ k, c k * AbelianVariety_1.sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W (s' k)
        = ∑ k, c k * h k z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(intermediate_field_valuation_condition_holds_3 k z hz.1).2]
          exact congrArg (c k * ·) (section_value_restrict_2 _ (hWU k) hz.2 (s k))
      _ = 0 := hsum z hz.1

end w_arith.AbelianHeights_1
