module
public import P.ExpandSubmoduleLeIff_M30771

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

attribute [local instance 2000] Pi.Function.module int_102.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed_1)
  {κ : Type} [Fintype κ]

def subspace_distance_2 (f : ℕ) {κ : Type} [Fintype κ] (A B : (integer_intertwining_data ω T).Sub κ) : ℝ≥0∞ :=
  T.rel (expand_submodule ω T κ A) (expand_submodule ω T κ B) / f

theorem matrix_distance_axioms (f : ℕ) : SubobjectDistanceAxioms (integer_intertwining_data ω T) (subspace_distance_2 ω T f) where
  ree_100 h := by
    rw [subspace_distance_2, T.ree_100 ((expand_submodule_le_iff ω T).mpr h), ENNReal.zero_div]
  rel_inf_right A B := by
    rw [subspace_distance_2, subspace_distance_2, expand_submodule_inf, T.rel_inf_right]
  rel_add hCB hBA := by
    rw [subspace_distance_2, subspace_distance_2, subspace_distance_2, T.rel_add ((expand_submodule_le_iff ω T).mpr hCB) ((expand_submodule_le_iff ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [subspace_distance_2, subspace_distance_2, expand_submodule_sup, expand_submodule_map, expand_submodule_comap, block_matrix_image, subspace_pullback, T.rel_map]

def integer_relative_submodule_measure (f : ℕ) : RelativeSubmoduleMeasure ℤ := RelativeSubmoduleMeasure.reindex_bounded_family (integer_intertwining_data ω T) (subspace_distance_2 ω T f) (matrix_distance_axioms ω T f)

theorem subspace_of_vanishing_rel_error [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, indexed_submodule_condition T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : indexed_submodule_condition T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (zero_le)
  calc T.rel (scalar_subobject_transform T ω a S) S
      ≤ T.rel (scalar_subobject_transform T ω a S) (scalar_subobject_transform T ω a (A n)) + T.rel (scalar_subobject_transform T ω a (A n)) S :=
        RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (scalar_subobject_transform T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (RelativeSubmoduleMeasure.rel_map_le _ _ _ _) (RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.ree_100 (hA n a), zero_add]

theorem expanded_relative_rank {f : ℕ} (hf : 0 < f) (A B : (integer_intertwining_data ω T).Sub κ) :
    T.rel (expand_submodule ω T κ A) (expand_submodule ω T κ B) = f * subspace_distance_2 ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

theorem le_of_rank_distance_eq_zero {f : ℕ} (hf : 0 < f) {A B : (integer_intertwining_data ω T).Sub κ} (h : subspace_distance_2 ω T f A B = 0) : A ≤ B := by
  rw [subspace_distance_2, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (expand_submodule_le_iff ω T).mp (T.strict h)
  · exact absurd h (ENNReal.natCast_ne_top f)

theorem rank_monotone_chain_completeness {f : ℕ} (hf : 0 < f) : (integer_relative_submodule_measure ω T f).MonotoneChainCompleteness where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => expand_submodule ω T κ (A n))
      (fun m n h => (expand_submodule_le_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => expanded_relative_rank ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (mem_range_expand_submodule_iff ω T S).mpr (subspace_of_vanishing_rel_error ω T _
      (fun n => (mem_range_expand_submodule_iff ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => expand_submodule ω T κ (A n))
      (fun m n h => (expand_submodule_le_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => expanded_relative_rank ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (mem_range_expand_submodule_iff ω T S).mpr (subspace_of_vanishing_rel_error ω T _
      (fun n => (mem_range_expand_submodule_iff ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this

def complete_strict_rank_int (f : ℕ) (hf : 0 < f) : CompleteStrictRank.{0} ℤ where
  toRelativeSubmoduleMeasure := integer_relative_submodule_measure ω T f
  strict h := le_of_rank_distance_eq_zero ω T hf h
  complete := rank_monotone_chain_completeness ω T hf

end com_125.Field
