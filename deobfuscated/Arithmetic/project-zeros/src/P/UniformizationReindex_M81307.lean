module
public import P.PairCoordinateInjective_M82874

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)

theorem padic_condition_of_surjective {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    (φ : G →+ K) (hφ : Function.Surjective φ) : padic_coefficient_condition φ := by
  intro c
  obtain ⟨a₀, rfl⟩ := hφ c
  have e1 : {a // φ a = φ a₀} ≃ φ.ker :=
    { toFun := fun a => ⟨a.1 - a₀, by simp [AddMonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨k.1 + a₀, by
        have hk : φ k.1 = 0 := k.2
        simp [hk]⟩
      left_inv := fun a => by simp
      right_inv := fun k => by simp }
  have e2 := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [Nat.card_congr e1, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_congr e2, mul_comm,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card]

theorem pair_coordinate_surjective (π : Pl) {Q : σ → ℕ} :
    Function.Surjective fun (x : Box Q) (i : Fin 2) => x (pair_coordinate e π i) := by
  classical
  intro y
  let p : σ → Prop := fun α => α ∈ Set.range (pair_coordinate e π)
  let g : ∀ a : Subtype p, ZMod (Q a) :=
    Equiv.piCongrLeft (fun b : Subtype p => ZMod (Q b)) (Equiv.ofInjective _ (pair_coordinate_injective e π)) y
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun α => ZMod (Q α))).symm (g, 0), ?_⟩
  funext i
  have hi : p (pair_coordinate e π i) := ⟨i, rfl⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, g]
  exact Equiv.piCongrLeft_apply_apply (fun b : Subtype p => ZMod (Q b))
    (Equiv.ofInjective _ (pair_coordinate_injective e π)) y i

theorem uniformization_reindex_1 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] {B' : characteristic_locus → Box Q} {Z : characteristic_locus → Box N}
    (h : siegel_uniformization_1 (exi_114 B' Z)) (π : Pl) :
    siegel_uniformization_1 (exi_114 (fun o i => B' o (pair_coordinate e π i)) (fun o i => Z o (pair_coordinate e π i))) := by
  let φ : Box Q × Box N →+ (∀ i : Fin 2, ZMod (Q (pair_coordinate e π i))) × (∀ i : Fin 2, ZMod (N (pair_coordinate e π i))) :=
    { toFun := fun x => (fun i => x.1 (pair_coordinate e π i), fun i => x.2 (pair_coordinate e π i))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := pair_coordinate_surjective e π (Q := Q) y.1
    obtain ⟨b, hb⟩ := pair_coordinate_surjective e π (Q := N) y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact FiniteIndexData.uniformization_comp_1 (padic_condition_of_surjective φ hφ) _ h

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12
