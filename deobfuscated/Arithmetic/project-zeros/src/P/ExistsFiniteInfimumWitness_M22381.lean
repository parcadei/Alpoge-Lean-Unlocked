module

public import P.SquareCornerBounds_M24769

@[expose] public section

open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousMatrixOperators

variable (M : CompleteStrictRank.{0} ℚ) {ι : Type} [Fintype ι]

theorem exists_finite_infimum_witness (s : Set (M.toint_102.Sub ι)) (B A₀ : M.toint_102.Sub ι) (h₀ : A₀ ∈ s)
    (hB : ∀ A ∈ s, B ≤ A) (hfin : M.rel A₀ B ≠ ∞) :
    ∃ G, IsGLB s G ∧ ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (M.toint_102.Sub ι),
      (t : Set _) ⊆ s ∧ M.rel (t.inf id) G ≤ ε := by
  classical
  set S : Set ℝ≥0∞ := {x | ∃ t : Finset (M.toint_102.Sub ι), (t : Set _) ⊆ s ∧ M.rel (t.inf id) B = x}
  have hS (t : Finset (M.toint_102.Sub ι)) (ht : (t : Set _) ⊆ s) : sInf S ≤ M.rel (t.inf id) B :=
    sInf_le ⟨t, ht, rfl⟩
  have h₀' : (({A₀} : Finset _) : Set (M.toint_102.Sub ι)) ⊆ s := by simpa using h₀
  have hm : sInf S ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using hS _ h₀')
  obtain ⟨u, -, hu, h_subset_95⟩ := exists_seq_tendsto_sInf (S := S) ⟨_, _, h₀', rfl⟩ (OrderBot.bddBelow S)
  have h_mem_230 : ∀ n, ∃ t : Finset (M.toint_102.Sub ι), (t : Set _) ⊆ s ∧ M.rel (t.inf id) B = u n := h_subset_95
  choose t polynomial_criterion_of_level_bounds htu using h_mem_230
  let T (n : ℕ) : Finset (M.toint_102.Sub ι) := insert A₀ ((range (n + 1)).biUnion t)
  have hTs (n : ℕ) : (T n : Set _) ⊆ s := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact h₀
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hx
      exact polynomial_criterion_of_level_bounds k hk
  have h_le_5528 (n : ℕ) : B ≤ (T n).inf id := Finset.le_inf fun A hA => hB A (hTs n hA)
  have h_loc_23 (n : ℕ) : M.rel ((T n).inf id) B ≤ u n :=
    (M.rel_monotone_left (Finset.inf_mono ((subset_biUnion_of_mem t (self_mem_range_succ n)).trans
      (subset_insert _ _))) B).trans (htu n).le
  have hanti : Antitone fun n => (T n).inf id := fun a b hab =>
    Finset.inf_mono (insert_subset_insert _ (biUnion_subset_biUnion_of_subset_left _
      (range_mono (Nat.succ_le_succ hab))))
  obtain ⟨G, hne_106, h_loc_2815⟩ := M.complete.down _ hanti (ne_top_of_le_ne_top hfin (iSup_le fun n =>
    (M.rel_antitone_right_1 _ (h_le_5528 n)).trans (M.rel_monotone_left (Finset.inf_le (mem_insert_self _ _)) B)))
  have h_loc_5913 (n : ℕ) : G ≤ (T n).inf id := M.strict (hne_106 n)
  refine ⟨G, ⟨fun A hA => M.strict ?_, fun H hH => M.strict ?_⟩, fun ε hε => ?_⟩
  · have key (n : ℕ) : M.rel G A + sInf S ≤ u n := by
      have h1 := hS (insert A (T n)) (by rw [coe_insert]; exact Set.insert_subset hA (hTs n))
      simp only [Finset.inf_insert, id_eq] at h1
      calc M.rel G A + sInf S
          ≤ M.rel ((T n).inf id) (A ⊓ (T n).inf id) + M.rel (A ⊓ (T n).inf id) B := by
            refine add_le_add ?_ h1
            rw [inf_comm, M.rel_inf_right]
            exact M.rel_monotone_left (h_loc_5913 n) A
        _ = M.rel ((T n).inf id) B :=
            (M.rel_add (_root_.le_inf (hB A hA) (h_le_5528 n)) inf_le_right).symm
        _ ≤ u n := h_loc_23 n
    exact le_zero_iff.1 (ENNReal.le_of_add_le_add_right hm (by
      rw [zero_add]; exact ge_of_tendsto' hu key))
  · exact le_zero_iff.1 (ge_of_tendsto' h_loc_2815 fun n =>
      M.rel_monotone_left (Finset.le_inf fun A hA => hH (hTs n hA)) G)
  · obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h_loc_2815 ε hε).exists
    exact ⟨T n, hTs n, hn⟩

end Ari_102.FiniteConfigurations.ContinuousMatrixOperators
