import P.DifferentialCoordinateSystem_M76024

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def exists_universal_chart_overlap : Subfield F where
  carrier := {f | ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f}
  mul_mem' ha hb j σ h := by rw [map_mul, ha j σ h, hb j σ h]
  add_mem' ha hb j σ h := by rw [map_add, ha j σ h, hb j σ h]
  one_mem' j _ _ := map_one j
  zero_mem' j _ _ := map_zero j
  neg_mem' ha j σ h := by rw [map_neg, ha j σ h]
  inv_mem' a ha j σ h := by rw [map_inv₀, ha j σ h]

def SubobjectReindexing (g n : ℕ) (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  ∃ (i : derivation_vanishes_on_generated_field Ω F →ₐ[ℂ] K) (p : Fin n → exists_universal_chart_overlap Ω F →+* K),
    (∀ l (μ : derivation_vanishes_on_generated_field Ω F) (f : exists_universal_chart_overlap Ω F), f.1 = algebraMap Ω F μ.1 → p l f = i μ) ∧
    IntermediateField.adjoin ℂ (Set.range i ∪ ⋃ l, Set.range (p l)) = ⊤ ∧ Algebra.trdeg ℂ K = (3 * g - 3 + n : ℕ)

def intermediate_integrality_condition_1 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ μ ∈ derivation_vanishes_on_generated_field Ω F, σ μ = μ) ↔
    ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) ∧
  (∀ j : F ≃ₐ[Ω] F, j = 1) ∧ (∀ c, algebraMap Ω F c ∈ exists_universal_chart_overlap Ω F ↔ c ∈ derivation_vanishes_on_generated_field Ω F) ∧
  IntermediateField.adjoin Ω (exists_universal_chart_overlap Ω F : Set F) = ⊤ ∧
  ∀ n, ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), SubobjectReindexing Ω F g n K

end w_arith.IntermediateFieldIndependence_2
