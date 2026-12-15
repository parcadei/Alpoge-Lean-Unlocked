module
public import P.ExistsMultipleOfEigenvalueMem_M35189

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

namespace ArithmeticMatrices

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : DenseRationalPlaceSystem)

def rel {κ : Type} [Fintype κ] (S T : (standard_subspace_system b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (expand_subspace b A S) (expand_subspace b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem ennreal_card_ne_zero : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

theorem subspace_distance_axioms_1 : SubobjectDistanceAxioms (standard_subspace_system b A) (rel b A) where
  ree_100 h := by
    rw [rel, A.M.ree_100 (expand_subspace_le_iff.2 h), ENNReal.zero_div]
  rel_inf_right S T := by
    rw [rel, rel, expand_subspace_inf, A.M.rel_inf_right]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (expand_subspace_le_iff.2 hCB) (expand_subspace_le_iff.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, expand_subspace_sup, expand_subspace_map, expand_subspace_map_1, A.M.rel_map]

def relative_submodule_measure_2 : RelativeSubmoduleMeasure.{0} L := RelativeSubmoduleMeasure.reindex_bounded_family (standard_subspace_system b A) (rel b A) (subspace_distance_axioms_1 b A)

variable {b A}

theorem expanded_relation_zero_iff {κ : Type} [Fintype κ] {S T : (standard_subspace_system b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (expand_subspace b A S) (expand_subspace b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem expanded_relation_sup_ne_top {κ : Type} [Fintype κ] (f g : ℕ → (standard_subspace_system b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (expand_subspace b A (f n)) (expand_subspace b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (expand_subspace b A (f n)) (expand_subspace b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (ennreal_card_ne_zero b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem subspace_of_vanishing_rel_error {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (standard_subspace_system b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (expand_subspace b A (X n)) + A.M.rel (expand_subspace b A (X n)) B ≤ u n) : UniformTestBounds b A B := by
  intro a
  have hX : ∀ n, (expand_subspace b A (X n)).map (derivation_frame_base_change b (a • (1 : Matrix κ κ L))) ≤ expand_subspace b A (X n) := fun n => by
    rw [← expand_subspace_map]; exact expand_subspace_le_iff.2 (map_scalar_matrix_le_1 a (X n))
  have hb : ∀ n, A.M.rel (B.map (derivation_frame_base_change b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := derivation_frame_base_change b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((expand_subspace b A (X n)).map t) + A.M.rel ((expand_subspace b A (X n)).map t) B :=
          RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
      _ ≤ A.M.rel B (expand_subspace b A (X n)) + (A.M.rel ((expand_subspace b A (X n)).map t) (expand_subspace b A (X n)) +
            A.M.rel (expand_subspace b A (X n)) B) := by
          gcongr
          · exact RelativeSubmoduleMeasure.rel_map_le _ _ _ _
          · exact RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
      _ = A.M.rel B (expand_subspace b A (X n)) + A.M.rel (expand_subspace b A (X n)) B := by
          rw [A.M.ree_100 (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem tendsto_div_card_zero_iff {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (ennreal_card_ne_zero b))
  rwa [ENNReal.zero_div] at h

theorem monotone_chain_completeness : (relative_submodule_measure_2 b A).MonotoneChainCompleteness where
  up := by
    intro κ _ X hX noe_100
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => expand_subspace b A (X n))
      (fun m n h => expand_subspace_le_iff.2 (hX h)) (expanded_relation_sup_ne_top X (fun _ => X 0) noe_100)
    have hs : UniformTestBounds b A B := subspace_of_vanishing_rel_error B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨standard_test_subspace B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (standard_test_subspace B hs) = 0
      refine expanded_relation_zero_iff.2 ?_
      rw [expand_subspace_reconstruction]; exact hB0 n
    · show Tendsto (fun n => rel b A (standard_test_subspace B hs) (X n)) atTop (𝓝 0)
      simp only [rel, expand_subspace_reconstruction]
      exact tendsto_div_card_zero_iff (b := b) hBt
  down := by
    intro κ _ X hX noe_100
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => expand_subspace b A (X n))
      (fun m n h => expand_subspace_le_iff.2 (hX h)) (expanded_relation_sup_ne_top (fun _ => X 0) X noe_100)
    have hs : UniformTestBounds b A B := subspace_of_vanishing_rel_error B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨standard_test_subspace B hs, fun n => ?_, ?_⟩
    · show rel b A (standard_test_subspace B hs) (X n) = 0
      refine expanded_relation_zero_iff.2 ?_
      rw [expand_subspace_reconstruction]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (standard_test_subspace B hs)) atTop (𝓝 0)
      simp only [rel, expand_subspace_reconstruction]
      exact tendsto_div_card_zero_iff (b := b) hBt

theorem strict_complete_relative_measure : StrictCompleteRelativeMeasure (relative_submodule_measure_2 b A) where
  strict h := expand_subspace_le_iff.1 (A.M.strict (expanded_relation_zero_iff.1 h))
  complete := monotone_chain_completeness
  fin := (ENNReal.div_lt_top (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (ennreal_card_ne_zero b)).ne

variable (b A) in
def field_rank_measure_1 : Fin_101.{0} L := Fin_101.reindex_bounded_family (relative_submodule_measure_2 b A) strict_complete_relative_measure

def subspace_product_lattice_hom (κ : Type) [Fintype κ] : BoundedLatticeHom ((field_rank_measure_1 b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := expand_subspace b A
  map_sup' := expand_subspace_sup
  map_inf' := expand_subspace_inf
  map_top' := expand_subspace_top
  map_bot' := expand_subspace_bot

include b in
theorem card_cast_ne_zero_1 : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem expanded_measure_eq_card_mul {κ : Type} [Fintype κ] (S : (field_rank_measure_1 b A).Sub κ) :
    Fin_101.eta_100 (expand_subspace b A S) = Fintype.card D * Fin_101.eta_100 S := by
  show (A.M.rel (expand_subspace b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (expand_subspace b A S) (expand_subspace b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [expand_subspace_bot, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (card_cast_ne_zero_1 (b := b))]

theorem paired_integrals_eq_one : (field_rank_measure_1 b A).paired_integrals_eq_diagonal = 1 := by
  have h := expanded_measure_eq_card_mul (⊤ : (field_rank_measure_1 b A).Sub Unit)
  have ht : expand_subspace b A (⊤ : (field_rank_measure_1 b A).Sub Unit) = ⊤ := expand_subspace_top
  rw [ht, Fin_101.rank_top_eq_card, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (card_cast_ne_zero_1 (b := b)) h).symm

end ArithmeticMatrices

end com_125.Field
