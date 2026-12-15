module

public import P.FiniteTypeOfOpenFiberPoint_M62123
public import P.UniformPairOfNe_M85602

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasureSpace
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def translate_selected_coordinates {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, mem_of_coordinate_extension D (q i)) :
    ∀ i, mem_of_coordinate_extension D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def subtract_base_residue {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, mem_of_coordinate_extension D (q i)) :
    ∀ i, mem_of_coordinate_extension D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def optional_coordinate_equiv (D : Type) {μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) :
    (∀ i, mem_of_coordinate_extension D (q i)) ≃ (∀ i, mem_of_coordinate_extension D (q i)) where
  toFun := translate_selected_coordinates S q
  invFun := subtract_base_residue S q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [translate_selected_coordinates, subtract_base_residue, hk]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [translate_selected_coordinates, subtract_base_residue, hk]

theorem encoding_coordinate_bound_1 (E : BlowupSequenceOpenCover L) {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → galois_weight_type L)
    (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (hF : ∀ i, E.EncodingSizeBounds m (a i) (q i))
    (hU : E.coordinate_extension_condition X) : PrimeMeasureTheory_1.finite_family_measure_condition Finset.univ fun i => E.ℛ.pow_100 (a i) (q i) (X i) := by
  have := E.w.is_dense_of_hypotheses
  obtain ⟨h_loc_24473, h_loc_10636⟩ := (joint_iff_marginals_and_independence (E := fun i => X i)).1 hU
  have hN : ∀ i, mem_polar_cone_1 (E.ℛ.pow_100 (a i) (q i) (X i)) ∧ bou_100 (X i) (E.ℛ.pow_100 (a i) (q i) (X i)) := fun i =>
    ⟨E.ℛ.preserved_under_nonneg_shift _ (ArithmeticMeasure_1.uniformization_of_encoding_bounds E (hF i)) (hF i).2.2.2.2 (h_loc_24473 i),
      E.ℛ.fix _ (ArithmeticMeasure_1.uniformization_of_encoding_bounds E (hF i)) (hF i).2.2.2.2 (h_loc_24473 i)⟩
  let Z : ν → characteristic_locus → (Σ i, mem_of_coordinate_extension E.w.D (q i)) := fun i ω => ⟨i, X i ω⟩
  have hfix : ∀ i, bou_100 (Z i) (E.ℛ.pow_100 (a i) (q i) (X i)) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_loc_13232 : joint_observable_condition fun i : (Finset.univ : Finset ν) => X i.1 := by
    refine ⟨fun i => h_loc_10636.1 i.1, fun cc => ?_⟩
    have h1 := h_loc_10636.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset ν), X α.1 ω = cc α) =
        fun ω => ∀ i, X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => thi_100 fun ω => X α.1 ω = cc α) _ (fun α => rfl)).symm
  have int_109 : joint_observable_condition fun i : (Finset.univ : Finset ν) => Z i :=
    com_125.characteristic_family_postcomp h_loc_13232 (fun α x => (⟨α.1, x⟩ : Σ i, mem_of_coordinate_extension E.w.D (q i)))
  exact PrimeMeasureTheory_1.polar_family_of_bounded_parameters int_109 (fun i _ => ⟨(hN i).1, hfix i⟩)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasureSpace

end
