import P.SupFinAdd_M26227

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

theorem bounded_pair_coordinates (hG : WeightedRingFiltration) (hf : valued_family_condition b ν f) (hf' : valued_family_condition b ν' f') (hw0 : w ≠ 0)
    {A : Set (V × V')} (hA₁ : ∀ k, splitting_coordinates f f' w k ∈ A)
    (h_loc_3071 : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    valued_family_condition b (affine_relation_bifiltration_transfer b A) (splitting_coordinates f f' w) := by
  refine (hG Ω (V × V') (V × V') (V × V') b A).2.1 (r + r) _ (splitting_coordinates_independent hf hf' hw0) hA₁ ?_
  intro p hp
  obtain ⟨a, x, rfl, hx⟩ := h_loc_3071 p hp
  refine ⟨_, fun k => ?_, paired_linear_combination_identity f f' hw0 a x⟩
  induction k using Fin.addCases with
  | left i => simpa using (hx i).1
  | right i =>
    simp only [Fin.append_right, Valuation.map_div]
    exact div_le_one_of_le₀ (hx i).2 (by positivity)

theorem span_splitting_coordinates (f : Fin r → V) (f' : Fin r → V') (hw0 : w ≠ 0) :
    Submodule.span Ω (Set.range (splitting_coordinates f f' w)) =
      (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left i =>
      simp only [splitting_coordinates, Fin.append_left]
      exact Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
    | right i =>
      simp only [splitting_coordinates, Fin.append_right]
      exact Submodule.mem_prod.mpr ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.zero_mem _⟩
  · rintro ⟨p₁, p₂⟩ hp
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
    rw [paired_linear_combination_identity f f' hw0 a x]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem splitting_coordinates_norm_bound {μ : V × V' → ℝ≥0} (h_loc_1051 : valued_family_condition b μ (splitting_coordinates f f' w)) (hf : valued_family_condition b ν f)
    (hf' : valued_family_condition b ν' f') (hw : b w ≤ 1) (c : Fin (r + r) → Ω) :
    ν (∑ k, c k • splitting_coordinates f f' w k).1 ⊔ ν' (∑ k, c k • splitting_coordinates f f' w k).2 ≤
        μ (∑ k, c k • splitting_coordinates f f' w k) ∧
      b w * μ (∑ k, c k • splitting_coordinates f f' w k) ≤
        ν (∑ k, c k • splitting_coordinates f f' w k).1 ⊔ ν' (∑ k, c k • splitting_coordinates f f' w k).2 := by
  rw [h_loc_1051 c, sum_smul_block_pair]
  dsimp only
  rw [hf, hf', sup_fin_add (fun k => b (c k))]
  constructor
  · refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_left
    refine (b.map_add _ _).trans (max_le ?_ ?_)
    · exact le_sup_of_le_left (Finset.le_sup (f := fun i => b (c (Fin.castAdd r i))) (Finset.mem_univ i))
    · rw [map_mul]
      exact le_sup_of_le_right ((mul_le_of_le_one_right (by positivity) hw).trans
        (Finset.le_sup (f := fun i => b (c (Fin.natAdd r i))) (Finset.mem_univ i)))
  · have h1 : b w * (Finset.univ.sup fun i => b (c (Fin.castAdd r i))) ≤
        (Finset.univ.sup fun i => b (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w)) ⊔
          Finset.univ.sup fun i => b (c (Fin.castAdd r i)) :=
      le_sup_of_le_right (mul_le_of_le_one_left (by positivity) hw)
    have h2 : b w * (Finset.univ.sup fun i => b (c (Fin.natAdd r i))) ≤
        (Finset.univ.sup fun i => b (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w)) ⊔
          Finset.univ.sup fun i => b (c (Fin.castAdd r i)) := by
      rw [NNReal.mul_finset_sup]
      refine Finset.sup_le fun i _ => ?_
      have h : b w * b (c (Fin.natAdd r i)) =
          b ((c (Fin.castAdd r i) + c (Fin.natAdd r i) * w) - c (Fin.castAdd r i)) := by
        rw [add_sub_cancel_left, map_mul, mul_comm]
      rw [h]
      refine (b.map_sub _ _).trans (max_le ?_ ?_)
      · exact le_sup_of_le_left (Finset.le_sup
          (f := fun i => b (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w)) (Finset.mem_univ i))
      · exact le_sup_of_le_right (Finset.le_sup (f := fun i => b (c (Fin.castAdd r i))) (Finset.mem_univ i))
    rcases max_choice (Finset.univ.sup fun i => b (c (Fin.castAdd r i)))
      (Finset.univ.sup fun i => b (c (Fin.natAdd r i))) with h | h <;> rw [h]
    · exact h1
    · exact h2

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1
