import P.CutOutInWeight_M09808
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ}

theorem sup_fin_add {m n : ℕ} (g : Fin (m + n) → ℝ≥0) :
    Finset.univ.sup g = (Finset.univ.sup fun i => g (Fin.castAdd n i)) ⊔
      Finset.univ.sup fun i => g (Fin.natAdd m i) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => g (Fin.castAdd n i)) (Finset.mem_univ i))
    | right i => exact le_sup_of_le_right (Finset.le_sup (f := fun i => g (Fin.natAdd m i)) (Finset.mem_univ i))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))

def splitting_coordinates (f : Fin r → V) (f' : Fin r → V') (w : Ω) : Fin (r + r) → V × V' :=
  Fin.append (fun i => (f i, f' i)) fun i => (w • f i, 0)

def paired_vector_family (f : Fin r → V) (f' : Fin r → V') : Fin (r + r) → V × V' :=
  Fin.append (fun i => ((0 : V), f' i)) fun i => (f i, 0)

theorem sum_smul_block_pair (f : Fin r → V) (f' : Fin r → V') (w : Ω) (c : Fin (r + r) → Ω) :
    ∑ k, c k • splitting_coordinates f f' w k =
      (∑ i, (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [splitting_coordinates, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  · simp [Prod.snd_sum]

theorem sum_smul_prod_family (f : Fin r → V) (f' : Fin r → V') (c : Fin (r + r) → Ω) :
    ∑ k, c k • paired_vector_family f f' k = (∑ i, c (Fin.natAdd r i) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [paired_vector_family, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem valuation_condition_prod_sup {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    (hf : valued_family_condition b ν f) (hf' : valued_family_condition b ν' f') :
    valued_family_condition b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (paired_vector_family f f') := by
  intro c
  simp only [sum_smul_prod_family]
  rw [hf, hf', sup_fin_add (fun k => b (c k)), sup_comm]

theorem paired_linear_combination_identity (f : Fin r → V) (f' : Fin r → V') {w : Ω} (hw0 : w ≠ 0) (a x : Fin r → Ω) :
    ((∑ i, a i • f i, ∑ i, x i • f' i) : V × V') =
      ∑ k, Fin.append x (fun i => (a i - x i) / w) k • splitting_coordinates f f' w k := by
  rw [sum_smul_block_pair]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_cancel₀ _ hw0, add_sub_cancel]

theorem splitting_coordinates_independent {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    {w : Ω} (hf : valued_family_condition b ν f) (hf' : valued_family_condition b ν' f') (hw0 : w ≠ 0) :
    LinearIndependent Ω (splitting_coordinates f f' w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [sum_smul_block_pair, Prod.mk_eq_zero] at hc
  have hx := Fintype.linearIndependent_iff.mp hf'.integral_extension_map _ hc.2
  have hy := Fintype.linearIndependent_iff.mp hf.integral_extension_map _ hc.1
  intro k
  induction k using Fin.addCases with
  | left i => exact hx i
  | right i =>
    have := hy i
    rw [hx i, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hw0

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1
