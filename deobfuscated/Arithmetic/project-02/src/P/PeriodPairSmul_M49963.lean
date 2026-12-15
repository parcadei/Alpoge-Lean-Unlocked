import P.FgAdjoinAndIsTranscendenceBasis_M12484
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section Norm

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] {b : Valuation Ω ℝ≥0} {ν : Y → ℝ≥0}
  {U : Submodule Ω Y}

theorem lattice_embedding_zero (h : PeriodPairCorrespondence b ν U) : ν 0 = 0 := let ⟨_, _, _, h⟩ := h; h.map_zero_1

theorem period_pair_smul_1 (h : PeriodPairCorrespondence b ν U) (c : Ω) {φ : Y} (hφ : φ ∈ U) : ν (c • φ) = b c * ν φ := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact h.smul c hφ

theorem weierstrass_p_add (h : PeriodPairCorrespondence b ν U) {φ ψ : Y} (hφ : φ ∈ U) (hψ : ψ ∈ U) {r : ℝ≥0} (h1 : ν φ ≤ r) (h2 : ν ψ ≤ r) :
    ν (φ + ψ) ≤ r := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact (h.lev_100 hφ hψ).trans (sup_le h1 h2)

theorem valuation_sum_le_2 (h : PeriodPairCorrespondence b ν U) {ι : Type} (s : Finset ι) {φ : ι → Y} {r : ℝ≥0} (hφ : ∀ i ∈ s, φ i ∈ U ∧ ν (φ i) ≤ r) :
    ν (∑ i ∈ s, φ i) ≤ r :=
  (Finset.sum_induction φ (fun z => z ∈ U ∧ ν z ≤ r) (fun _ _ a c => ⟨add_mem a.1 c.1, weierstrass_p_add h a.1 c.1 a.2 c.2⟩)
    ⟨zero_mem _, by simp [lattice_embedding_zero h]⟩ hφ).2

theorem exists_nonzero_period_preimage (h : PeriodPairCorrespondence b ν U) {φ : Y} (hφ : φ ∈ U) (h0 : φ ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ b c = ν φ := by
  obtain ⟨r, e, rfl, h⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hφ
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (by simp [hn])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => b (a i)
  refine ⟨a j, fun e0 => hi ?_, by rw [h, hj]⟩
  have := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [hj, e0] at this
  simpa using this

theorem derivation_valuation_div_le {Y' : Type} [AddCommGroup Y'] [Module Ω Y'] (f : Y →ₗ[Ω] Y') {φ : Y} (hφ : φ ∈ U) :
    exists_factor_cyclic_quotient ν f U (f φ) ≤ ν φ :=
  csInf_le' ⟨φ, hφ, rfl, rfl⟩

end Norm

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]

theorem index_precedes.index_precedes_irrefl (o : valuation_index_type σ) (i : σ) : ¬index_precedes o i i := lt_irrefl _

theorem index_precedes.trans {o : valuation_index_type σ} {i j k : σ} (h : index_precedes o i j) (h' : index_precedes o j k) : index_precedes o i k := lt_trans h h'

theorem index_precedes.lie_word_functional_of_graph_condition (o : valuation_index_type σ) {i j : σ} (h : i ≠ j) : index_precedes o i j ∨ index_precedes o j i :=
  lt_or_gt_of_ne fun e => h (Finsupp.single_left_injective one_ne_zero (o.toSyn.injective e))

theorem span_union_smul_basis [IsAlgClosed K] [Fintype σ] (o : valuation_index_type σ) (e : Basis σ K W) (S : σ → Finset K) (h : ∀ i, polynomial_family_relation (S i)) :
    ProjectiveKobayashiChain L Ω o (Finset.univ.biUnion fun i => (S i).image (· • e i)) e fun i => is_algebraic_of_mem_adjoin_1 K (S i) := fun i => by
  have k : ∀ z ∈ Submodule.span K (e '' {j | index_precedes o j i}), e.coord i z = 0 := fun z hz => by
    have := (e.mem_span_image).mp hz
    by_contra hn
    exact index_precedes.index_precedes_irrefl o i (this (Finsupp.mem_support_iff.mpr hn))
  refine ⟨fun hi => by simpa using k _ hi, fun V _ a => ⟨fun ⟨z, hz, hm⟩ => ?_, fun ha => ⟨0, zero_mem _, ?_⟩⟩⟩
  · have := valuation_le_of_relation (γ' := hom_100 (is_algebraic_of_mem_adjoin_1 K (S i)) V) ?_ (variable_pow_eq_sum_iff_map (e.coord i) hm)
    · rw [map_add, k z hz] at this
      simpa using this
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ S j, s • e j = g := by simpa using hg
      by_cases hj : j = i
      · subst hj; simpa using matrix_lift_vanishing_bound (h j) V hs
      · simp [hj]
  · obtain ⟨s, hs, eval_sum_smul_basis⟩ := exists_valuation_maximizer (K := K) (h i) V
    have es' : V.valuation s = hom_100 (is_algebraic_of_mem_adjoin_1 K (S i)) V := eval_sum_smul_basis
    have s0 : s ≠ 0 := fun e0 => vanishing_bound_ne_zero _ V (by rw [← es', e0, map_zero])
    have : a • e i + 0 = (a / s) • s • e i := by rw [smul_smul, div_mul_cancel₀ _ s0, add_zero]
    rw [this]
    refine smul_mem_of_valuation_le (by simpa using ⟨i, s, hs, rfl⟩) ?_
    rwa [map_div₀, es', div_le_one₀ (homogeneous_vanishing_bound_pos _ V)]

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
