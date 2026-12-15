import P.AdmissibleScale_M54950

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step)

namespace residue_class_bound_1

section Field
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem interpolate_filtration_of_two_terms {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    int_109 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have scaled_pair_sum : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold int_109
  rw [finite_point_modification_stable (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (scaled_pair_sum 0) (scaled_pair_sum 1))
    convert finite_modification_pair p _ _ ne
  · intro v wed_100
    rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 wed_100]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v wed_100 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 wed_100
    rw [scaled_pair_sum]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end residue_class_bound_1

open residue_class_bound_1 in
theorem residue_class_estimate : residue_class_bound_1 := by
  intro p _ _ V k z r σ hk hz
  have hc := polynomial_point_condition.fin_three_cast_injective_1 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : int_109 p (prime_ideal_extension_step _) z' σ = z 0 ⊞₂ z 1 := by
    rw [interpolate_filtration_of_two_terms p hc z' (fun v wed_100 => ite_eq_left_iff.2 fun h => absurd wed_100 h) σ]
    simp [z']
  rw [← two]
  refine (dist_interpolate_int_le_sum p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have nonproportional_of_distinct_unit_residues : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nonproportional_of_distinct_unit_residues i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self, zero_add]
  exact sum

end w_arith.E.PrimeResidueEstimates
