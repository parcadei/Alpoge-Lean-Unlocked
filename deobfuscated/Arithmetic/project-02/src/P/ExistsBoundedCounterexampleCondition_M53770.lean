import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ValuationNormMeanHypotheses_M70465

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.IndependentSpans

open w_arith.IntermediateFieldIndependence_2
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {v : Valuation Ω ℝ≥0} {μ : V → ℝ≥0}
  {W : Submodule Ω V}

structure UltrametricSubmoduleNorm (v : Valuation Ω ℝ≥0) (μ : V → ℝ≥0) (W : Submodule Ω V) : Prop where
  add_le : ∀ x ∈ W, ∀ y ∈ W, μ (x + y) ≤ max (μ x) (μ y)
  smul : ∀ (c : Ω), ∀ x ∈ W, μ (c • x) = v c * μ x
  eq_zero : ∀ x ∈ W, μ x = 0 → x = 0

theorem UltrametricSubmoduleNorm.ultrametric_of_period_pair (h : PeriodPairCorrespondence v μ W) : UltrametricSubmoduleNorm v μ W := by
  obtain ⟨r, f, rfl, hf⟩ := h
  refine ⟨fun x hx y hy => hf.lev_100 hx hy, fun c x hx => hf.smul c hx, fun x hx h0 => ?_⟩
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests x hx
  rw [hf] at h0
  have ha : ∀ i, a i = 0 := by
    intro i
    have hle := Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff v).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem UltrametricSubmoduleNorm.map_zero_1 (h : UltrametricSubmoduleNorm v μ W) : μ 0 = 0 := by
  simpa using h.smul 0 0 W.zero_mem

theorem UltrametricSubmoduleNorm.exi_106 (h : UltrametricSubmoduleNorm v μ W) {x : V} (hx : x ∈ W) : μ (-x) = μ x := by
  simpa using h.smul (-1) x hx

theorem UltrametricSubmoduleNorm.bound_of_disjoint_prime_supports (h : UltrametricSubmoduleNorm v μ W) {ι : Type} (s : Finset ι) (z : ι → V) (hz : ∀ i, z i ∈ W) :
    μ (∑ i ∈ s, z i) ≤ s.sup fun i => μ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero_1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (h.add_le _ (hz a) _ (Submodule.sum_mem _ fun i _ => hz i)).trans (max_le_max le_rfl ih)

theorem UltrametricSubmoduleNorm.norm_add_eq_max_of_minimal (h : UltrametricSubmoduleNorm v μ W) {U : Submodule Ω V} (hU : U ≤ W) {x : V} (hx : x ∈ W)
    (hd : ∀ u ∈ U, μ x ≤ μ (x + u)) {u : V} (hu : u ∈ U) : μ (x + u) = max (μ x) (μ u) := by
  refine le_antisymm (h.add_le x hx u (hU hu)) (max_le (hd u hu) ?_)
  have h1 := h.add_le (x + u) (W.add_mem hx (hU hu)) (-x) (W.neg_mem hx)
  have hs : x + u + -x = u := by abel
  rw [hs, h.exi_106 hx, max_eq_left (hd u hu)] at h1
  exact h1

theorem exists_local_reconstruction_chart (hS : ValuedSubspaceAxioms Ω V V v) (hW : PeriodPairCorrespondence v μ W) {U : Submodule Ω V} (hU : U ≤ W) {y : V}
    (hy : y ∈ W) : ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u') := by
  obtain ⟨r, s, e, e', h_mem_1269, h_loc_4569, h_loc_1051⟩ := hS.sub μ W U hW hU
  rw [← h_loc_4569] at hy
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests y hy
  have key : ∀ d : Fin r → Ω, ∑ l, a l • Fin.append e e' l - ∑ i, d i • e i =
      ∑ l, (Fin.append (fun i => a (Fin.castAdd s i) - d i) fun i => a (Fin.natAdd r i)) l •
        Fin.append e e' l := by
    intro d
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sub_smul, Finset.sum_sub_distrib]
    abel
  refine ⟨∑ i, a (Fin.castAdd s i) • e i, ?_, fun u' hu' => ?_⟩
  · rw [← h_mem_1269]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← h_mem_1269] at hu'
  obtain ⟨c, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests u' hu'
  have shifted_commutator_sandwich_eq_zero := key fun i => a (Fin.castAdd s i)
  beta_reduce at shifted_commutator_sandwich_eq_zero
  rw [shifted_commutator_sandwich_eq_zero, key c, h_loc_1051, h_loc_1051]
  apply Finset.sup_le
  intro l _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · simp
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ (Fin.natAdd r i)))
    simp

end w_arith.IntermediateFieldIndependence_2.IndependentSpans
