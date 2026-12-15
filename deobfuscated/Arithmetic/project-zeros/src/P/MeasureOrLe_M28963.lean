module

public import P.ExistsAnnihilatorModPrincipal_M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def add_base_coordinate {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, mem_of_coordinate_extension D (q i)) : ∀ i, mem_of_coordinate_extension D (q i)
  | none => v none
  | some k => v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def sub_base_coordinate {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, mem_of_coordinate_extension D (q i)) : ∀ i, mem_of_coordinate_extension D (q i)
  | none => v none
  | some k => v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def coordinate_triple_equiv (D : Type) {μ : Type} (q : Option μ → ℕ) : (∀ i, mem_of_coordinate_extension D (q i)) ≃ (∀ i, mem_of_coordinate_extension D (q i)) where
  toFun := add_base_coordinate q
  invFun := sub_base_coordinate q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [add_base_coordinate, sub_base_coordinate]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [add_base_coordinate, sub_base_coordinate]

def translate_residue_representatives (E : BlowupSequenceOpenCover L) {μ : Type} {q : Option μ → ℕ} (V : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) :
    ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)
  | none => V none
  | some k => E.add_residue_representatives (V (some k)) (V none)

theorem coordinate_extension_augmented (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] {V : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)} (hV : E.coordinate_extension_condition V) : E.coordinate_extension_condition (translate_residue_representatives E V) := by
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hV (coordinate_triple_equiv E.w.D q)
  have he : (fun o i => translate_residue_representatives E V i o) = fun o => coordinate_triple_equiv E.w.D q (fun i => V i o) := by
    funext o i
    cases i with
    | none => rfl
    | some k => rfl
  unfold BlowupSequenceOpenCover.coordinate_extension_condition
  rw [he]
  exact h

theorem residue_specialization_apply_1 (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family]
  rw [com_125.Field.exists_uniform_adjoint_residual_bound, Module.Basis.repr_sum_self, Int.cast_natCast]

theorem specialization_augmented_some (E : BlowupSequenceOpenCover L) {μ : Type} {q : Option μ → ℕ} [∀ i, NeZero (q i)]
    (V : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (r : ℕ) (k : μ) (hq : E.P ^ r ∣ q (some k)) (o : characteristic_locus) :
    E.exists_residue_specialization r (translate_residue_representatives E V (some k)) o = E.exists_residue_specialization r (V (some k)) o + E.exists_residue_specialization r (V none) o := by
  funext j
  simp only [residue_specialization_apply_1, Pi.add_apply]
  have hc : ∀ a : ZMod (q (some k)), ((a.val : ℕ) : ZMod (E.P ^ r)) = ZMod.castHom hq (ZMod (E.P ^ r)) a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hc, hc, show translate_residue_representatives E V (some k) o j = V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))
    from rfl, map_add, map_natCast]

theorem augmented_coordinates_none (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (r : ℕ) (o : characteristic_locus) :
    E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X none o = E.exists_residue_specialization r (X none) o := by
  simp only [BlowupSequenceOpenCover.matrix_prime_power_coordinates, BlowupSequenceOpenCover.augmented_integer_matrix_1]
  rw [Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem augmented_coordinates_some (E : BlowupSequenceOpenCover L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (r : ℕ) (k : μ) (o : characteristic_locus) :
    E.matrix_prime_power_coordinates (augmented_integer_matrix_1 μ) r X (some k) o = E.exists_residue_specialization r (X (some k)) o + E.exists_residue_specialization r (X none) o := by
  simp only [BlowupSequenceOpenCover.matrix_prime_power_coordinates, BlowupSequenceOpenCover.augmented_integer_matrix_1]
  rw [Fintype.sum_option]
  simp only [reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and, ite_true, one_smul, Option.some.injEq]
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono (fun o ho => h o ho)

theorem measure_or_le (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le _ _

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceDistributions

end
