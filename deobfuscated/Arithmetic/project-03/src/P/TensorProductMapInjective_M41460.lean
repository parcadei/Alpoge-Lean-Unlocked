module
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem tensor_product_map_injective :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K) = (Algebra.TensorProduct.rid L L K).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b => by
      simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
  rw [h]
  exact (Algebra.TensorProduct.rid L L K).injective

private theorem adjoin_identity_range_eq_top :
    IntermediateField.adjoin L (Set.range (algebraMap K K)) = ⊤ := by
  simp [Algebra.algebraMap_self, IntermediateField.adjoin_univ]

variable [NumberField L]

private theorem place_above_self (w : HeightOneSpectrum (𝓞 L)) : IsAbovePlace_1 w w :=
  fun _ => Iff.rfl

theorem height_one_dimension_condition : arithmetic_height_hypothesis_1 (g := g) := by
  intro L K _ _ _ _ m hU
  obtain ⟨c, hc, h_loc_3002⟩ := hU
  refine ⟨c, hc, fun w => ?_⟩
  have hsup : (⨆ (O : ValuationSubring K)
      (_ : ∀ c' : L, algebraMap L K c' ∈ O ↔ w.valuation L c' ≤ 1)
      (_ : ∀ a : K, ∃ k : ℕ, algebraMap L K ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.relative_place_values (L' := L) (K' := K) w w O)) ≤
      ((normalizedLogAbs_1 w w c : ℝ) : EReal) := by
    refine iSup₂_le fun O hO => iSup_le fun _ => sInf_le ⟨normalizedLogAbs_1 w w c, ?_, rfl⟩
    refine ⟨c, hc, ?_, rfl⟩
    exact h_loc_3002 L K w O fun c' h => (hO c').2 h
  unfold local_height_contribution
  refine le_trans ?_ hsup
  refine iInf_le_of_le L (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
    (iInf_le_of_le (Algebra.id L) (iInf_le_of_le K (iInf_le_of_le inferInstance
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (Algebra.id K)
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le w
    (iInf_le_of_le tensor_product_map_injective (iInf_le_of_le adjoin_identity_range_eq_top
    (iInf_le_of_le (place_above_self w) le_rfl))))))))))))))

end AffineFunctionFieldModel

end w_arith.AbelianHeights_1
