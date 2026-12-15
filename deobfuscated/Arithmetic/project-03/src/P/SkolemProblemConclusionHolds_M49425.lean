module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

private lemma rec_step_succ (N : ℕ) (c v : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (j : Fin N) :
    recStep_1 (N + 1) c v j.succ = recStep_1 N (fun i => c i.castSucc) (fun i => v i.succ) j := by
  unfold recStep_1
  by_cases h : j.val + 1 < N
  · have h' : j.succ.val + 1 < N + 1 := by simp only [Fin.val_succ]; omega
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
  · have h' : ¬ (j.succ.val + 1 < N + 1) := by simp only [Fin.val_succ]; omega
    rw [dite_eq_right h', dite_eq_right h, Fin.sum_univ_castSucc, hc, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]

private lemma iterate_rec_step_succ (N : ℕ) (c u0 : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (k : ℕ) (j : Fin N) :
    (recStep_1 (N + 1) c)^[k] u0 j.succ =
      (recStep_1 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h_loc_24996 : (recStep_1 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) =
        fun i => (recStep_1 (N + 1) c)^[k] u0 i.succ := funext fun i => (ih i).symm
    rw [h_loc_24996]
    exact rec_step_succ N c _ hc j

theorem skolem_problem_conclusion_holds : skolem_problem_conclusion := by
  intro N c u0 hc k
  cases N with
  | zero =>
    have h0 : c 0 = 0 := hc
    simp [recSeq_1, Function.iterate_succ_apply', recStep_1, h0]
  | succ n =>
    have hpos : 0 < n + 1 + 1 := by omega
    have h_lt_1150 : 0 < n + 1 := by omega
    rw [recSeq_1, recSeq_1, dite_eq_left hpos, dite_eq_left h_lt_1150, Function.iterate_succ_apply',
      ← iterate_rec_step_succ (n + 1) c u0 hc k ⟨0, h_lt_1150⟩]
    unfold recStep_1
    split_ifs with h
    · rfl
    · simp at h

end w_arith.Roth_1.Subspace_1
