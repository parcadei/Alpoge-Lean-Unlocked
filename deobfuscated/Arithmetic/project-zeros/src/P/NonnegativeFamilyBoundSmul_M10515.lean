module
public import P.LatticePointHeightEstimate_M82320
public import P.UniformizationIntSmul_M00099
public import P.InvFunApplyProjectiveLift_M51185

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LocalPrimeMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.complex_period_condition Classical

variable {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem nonnegative_family_bound_smul_4 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) : com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem smul_marked_fiber_observable_1 (P : Nat.Primes) (n : ℕ) (a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, nonnegative_function_family_bound n (a' α))
    (c : ℝ≥0) (v : marked_geometric_fiber) :
    Eqv fun E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => c • marked_fiber_observable (w := w) P n (fun φ l => a' (φ, l)) E v := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ c]
  congr 1
  by_cases h7 : 7 ≤ (P : ℕ)
  · exact PrimeMeasureFilter.smul_fiber_residue_weight P n h7 (fun φ l => a' (φ, l)) (fun φ i => ha (φ, i)) v hE γ
  · unfold marked_fiber_observable
    simp only [h7, ↓reduceDIte]
    exact Ari_102.PrimeLocalAnalysis.pri_109 γ

theorem pointwise_family_equivalence (P : Nat.Primes) (n : ℕ) {k : ℕ} (ν : Fin k → ℤ) (nd : Fin k → marked_geometric_fiber) (t : ℝ≥0)
    (c ρ₀ : Fin k → ℝ≥0) (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hst : ∀ i α, nonnegative_function_family_bound n (g i α))
    (C : ℝ≥0) (pt : ℤ × ℤ) :
    Eqv fun E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) =>
      C • real_place_factor (P : ℕ) (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν i))) (extended_residue_parameter (w := w) P n ν nd t c ρ₀ g E)
        (projective_reduction_1 (P : ℕ) pt) := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ C, smul_real_place_factor]
  congr 2
  funext u
  unfold extended_residue_parameter
  split_ifs with h
  · exact smul_marked_fiber_observable_1 P n (fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ h.choose) • g h.choose α)
      (fun α => nonnegative_family_bound_smul_4 (hst _ α) _) (t * c h.choose) (nd h.choose) γ E hE
  · exact Ari_102.PrimeLocalAnalysis.pri_109 γ

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LocalPrimeMeasure
