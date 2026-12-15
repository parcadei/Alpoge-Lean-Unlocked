import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace relative_polynomial_of_valuation_extension

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def exists_valuation_adapted_coordinates {p : ℕ} (τ : Fin p → K) : IntermediateField L K :=
  (algebraicClosure (IntermediateField.adjoin L (Set.range τ)) K).restrictScalars L

theorem mem_adapted_coordinates {p : ℕ} (τ : Fin p → K) (x : K) :
    x ∈ exists_valuation_adapted_coordinates (L := L) τ ↔ IsAlgebraic (IntermediateField.adjoin L (Set.range τ)) x := by
  rw [exists_valuation_adapted_coordinates, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem ofl_100 {p : ℕ} (τ : Fin p → K) (x : K) (hx : IsAlgebraic (exists_valuation_adapted_coordinates (L := L) τ) x) :
    x ∈ exists_valuation_adapted_coordinates (L := L) τ := by
  set F' := IntermediateField.adjoin L (Set.range τ)
  have h1 : IsAlgebraic (algebraicClosure F' K) x := hx
  have h2 : x ∈ algebraicClosure (algebraicClosure F' K) K := mem_algebraicClosure_iff.2 h1
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h2
  obtain ⟨a, rfl⟩ := h2
  exact a.2

theorem coordinate_mem_adapted_coordinates {p : ℕ} (τ : Fin p → K) (a : Fin p) : τ a ∈ exists_valuation_adapted_coordinates (L := L) τ :=
  (mem_adapted_coordinates τ _).2 (isAlgebraic_algebraMap (R := IntermediateField.adjoin L (Set.range τ))
    (⟨τ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ :
      IntermediateField.adjoin L (Set.range τ)))

theorem is_transcendence_basis_of_independent {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent L τ) :
    IsTranscendenceBasis L (fun a => (⟨τ a, coordinate_mem_adapted_coordinates τ a⟩ : exists_valuation_adapted_coordinates (L := L) τ)) := by
  set E := exists_valuation_adapted_coordinates (L := L) τ
  set τ₀ : Fin p → E := fun a => ⟨τ a, coordinate_mem_adapted_coordinates τ a⟩
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨AlgebraicIndependent.of_comp E.val hτ, ⟨fun e => ?_⟩⟩
  set Rx := Algebra.adjoin L (Set.range τ₀)
  have is_unit_of_matrix_base_change : Rx.map E.val = Algebra.adjoin L (Set.range τ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  let φ : Rx ≃+* Algebra.adjoin L (Set.range τ) :=
    (Rx.equivMapOfInjective E.val Subtype.val_injective).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ is_unit_of_matrix_base_change).toRingEquiv
  have he : IsAlgebraic (Algebra.adjoin L (Set.range τ)) (E.val e) :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 ((mem_adapted_coordinates τ _).1 e.2)
  exact (isAlgebraic_ringHom_iff_of_comp_eq φ E.val.toRingHom Subtype.val_injective
    (by ext r; rfl)).1 he

end relative_polynomial_of_valuation_extension

theorem relative_polynomial_of_valuation_extension : number_field_extension_condition_37 := by
  intro h_loc_13832 hSub L K _ _ _ _ X Δ p m τ f hlo_133
  obtain ⟨hτ, hf, -⟩ := h_loc_13832 L K X Δ p m τ f hlo_133
  exact ⟨relative_polynomial_of_valuation_extension.exists_valuation_adapted_coordinates τ, fun a => ⟨τ a, relative_polynomial_of_valuation_extension.coordinate_mem_adapted_coordinates τ a⟩,
    fun i => ⟨f i, (relative_polynomial_of_valuation_extension.mem_adapted_coordinates τ _).2 (hf i)⟩, hSub L K _ ⟨X⟩,
    relative_polynomial_of_valuation_extension.ofl_100 τ, relative_polynomial_of_valuation_extension.is_transcendence_basis_of_independent τ hτ, fun _ => rfl,
    fun _ => rfl⟩

end w_arith.ValuedFieldExtensions_1
