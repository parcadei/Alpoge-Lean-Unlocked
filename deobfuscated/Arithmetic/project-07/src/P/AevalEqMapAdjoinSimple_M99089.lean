module
public import P.ExtensionDegreeBound_M03397

@[expose] public section

noncomputable section

namespace Corollaries_1.Curves_1

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma aeval_eq_map_adjoin_simple (𝓑 : Med_100 k K) (p : k[X]) :
    aeval 𝓑.t p = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private lemma trace_period_basis (𝓑 : Med_100 k K) (a : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω a) = if a = 0 then ((𝓑.m : k⟮𝓑.t⟯) + 1) else 0 := by
  split_ifs with h
  · subst h
    have : Module.Finite k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    rw [𝓑.pow_zero_eq, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.trace_power_specialization a h

private lemma period_table_evaluation (𝓑 : Med_100 k K) (l c : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω c) =
      ((𝓑.m : k⟮𝓑.t⟯) + 1) * aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l c 0) := by
  rw [𝓑.mul_eq, map_sum]
  simp_rw [aeval_eq_map_adjoin_simple, ← Algebra.smul_def, map_smul, trace_period_basis, smul_eq_mul]
  simp [mul_comm]

private lemma differential_weighted_expansion (𝓑 : Med_100 k K) (l' : Fin (𝓑.m + 1)) :
    𝓑.dual l' = ∑ c, algebraMap k⟮𝓑.t⟯ K (𝓑.ω.repr (𝓑.dual l') c) * 𝓑.ω c := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  simp_rw [Algebra.smul_def]

private def reduced_period_matrix (𝓑 : Med_100 k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  (aeval (AdjoinSimple.gen k 𝓑.t)).mapMatrix (Matrix.of fun l l' => 𝓑.table l l' 0)

private def period_matrix_over_subfield (𝓑 : Med_100 k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  Matrix.of fun c l' => 𝓑.ω.repr (𝓑.dual l') c

private lemma period_matrix_mul_scaled_dual (𝓑 : Med_100 k K) :
    reduced_period_matrix 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • period_matrix_over_subfield 𝓑) = 1 := by
  ext l l'
  have h := 𝓑.trace_dual_basis_mul l l'
  rw [differential_weighted_expansion 𝓑 l', Finset.mul_sum, map_sum] at h
  simp_rw [mul_left_comm (𝓑.ω l), ← Algebra.smul_def, map_smul, period_table_evaluation,
    smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [reduced_period_matrix, period_matrix_over_subfield]
  ring

private lemma period_rank_ne_zero (𝓑 : Med_100 k K) [CharZero k] : ((𝓑.m : k⟮𝓑.t⟯) + 1) ≠ 0 := by
  have h : ((𝓑.m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 𝓑.m
  have := (algebraMap k k⟮𝓑.t⟯).injective.ne h
  simpa using this

public theorem field_matrix_condition_4 : extension_degree_condition_3 := by
  intro k K _ _ _ _ 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] := Matrix.of fun l l' => 𝓑.table l l' 0
    with hT
  have hmul := period_matrix_mul_scaled_dual 𝓑
  have h_loc_22966 : (reduced_period_matrix 𝓑).det = aeval (AdjoinSimple.gen k 𝓑.t) T.det := by
    rw [AlgHom.map_det]; rfl
  have dif_105 : (reduced_period_matrix 𝓑).det ≠ 0 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨fun h => dif_105 (by rw [h_loc_22966, h, map_zero]), fun l' => ?_⟩
  have hadj : (reduced_period_matrix 𝓑).adjugate =
      (reduced_period_matrix 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • period_matrix_over_subfield 𝓑) := by
    calc (reduced_period_matrix 𝓑).adjugate
        = (reduced_period_matrix 𝓑).adjugate * (reduced_period_matrix 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • period_matrix_over_subfield 𝓑)) := by
          rw [hmul, Matrix.mul_one]
      _ = (reduced_period_matrix 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • period_matrix_over_subfield 𝓑) := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ c, aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') =
      (reduced_period_matrix 𝓑).det * (((𝓑.m : k⟮𝓑.t⟯) + 1) * 𝓑.ω.repr (𝓑.dual l') c) := by
    intro c
    have h1 : (reduced_period_matrix 𝓑).adjugate c l' = aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') := by
      rw [reduced_period_matrix, ← hT, ← AlgHom.map_adjugate]; rfl
    rw [← h1, hadj]
    simp [period_matrix_over_subfield]
  have hm := period_rank_ne_zero 𝓑
  rw [differential_weighted_expansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, aeval_eq_map_adjoin_simple, aeval_eq_map_adjoin_simple, ← map_mul, map_mul (aeval _),
    aeval_C, hentry, ← h_loc_22966]
  congr 2
  rw [map_inv₀, map_add, map_natCast, map_one]
  field_simp

end Corollaries_1.Curves_1
