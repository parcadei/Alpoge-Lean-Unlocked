import P.ResidueDistLeSqrt_M44601

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

private theorem perfect_field_interpolant_injective_case {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    perfect_field_interpolant p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have hei_103 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold perfect_field_interpolant
  refine (PrimeLocalAnalysis.finite_point_modification_stable p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (PrimeLocalAnalysis.finite_modification_pair p _ s hei_103).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem dist_interpolant_le_sum {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (perfect_field_interpolant p N z s) (perfect_field_interpolant p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold perfect_field_interpolant
  refine (PrimeLocalAnalysis.dist_finite_modification_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem dist_perfect_field_interpolant_le_tail_sum : modular_prime_condition_9 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => residue_point_over_closure (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_loc_7251 := perfect_field_interpolant_injective_case W hK (u 0) (u 1) (witt_to_projective_point s)
  calc dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s)) (u 0 ⊞₂ u 1)
      = dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s))
          (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u' (witt_to_projective_point s)) := by rw [h_loc_7251]
    _ ≤ ∑ v, dist (u v) (u' v) := dist_interpolant_le_sum W hK u u' _
    _ = ∑ v : Fin k, MetricCone.isi_100 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', MetricCone.isi_100]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
