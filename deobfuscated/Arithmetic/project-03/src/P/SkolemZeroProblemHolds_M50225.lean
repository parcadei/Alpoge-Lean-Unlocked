module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

private theorem recurrence_polynomial_monic_degree (N : ℕ) (c : Fin N → ℤ) :
    (recurrence_polynomial N c).Monic ∧ (recurrence_polynomial N c).natDegree = N := by
  have h : (∑ i : Fin N, C (c i) * X ^ (Fin.rev i : ℕ) : ℤ[X]).degree < (X ^ N : ℤ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).2 fun i _ => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 (Fin.rev i).2)
  refine ⟨(monic_X_pow N).sub_of_left h, ?_⟩
  unfold recurrence_polynomial
  rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt h), natDegree_X_pow]

theorem skolem_zero_problem_holds : skolem_zero_problem_1 := by
  classical
  intro A C hCF h_le_1259 N M c u0 hlast hc hu
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation⟩ := recurrence_polynomial_monic_degree (N + 1) c
  set f : ℚ[X] := (recurrence_polynomial (N + 1) c).map (Int.castRingHom ℚ) with hf
  have hfm : f.Monic := h_monic_17.map _
  have hfd : f.natDegree = N + 1 := by rw [hf, h_monic_17.natDegree_map, exists_weighted_homogeneous_monic_relation]
  let K := f.SplittingField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : NumberField K := { to_finiteDimensional := by convert (inferInstance : FiniteDimensional ℚ f.SplittingField) }
  have is_unit_of_matrix_base_change : (recurrence_polynomial (N + 1) c).map (Int.castRingHom K) = f.map (algebraMap ℚ K) := by
    change _ = ((recurrence_polynomial (N + 1) c).map (Int.castRingHom ℚ)).map (algebraMap ℚ K)
    rw [Polynomial.map_map]; congr 1
  have h_loc_18939 : (f.map (algebraMap ℚ K)).Splits := SplittingField.splits f
  have hcard : Multiset.card ((recurrence_polynomial (N + 1) c).map (Int.castRingHom K)).roots = N + 1 := by
    rw [is_unit_of_matrix_base_change, ← h_loc_18939.natDegree_eq_card_roots, natDegree_map, hfd]
  obtain ⟨n, α, D, P, hn, hinj, eva_108, hα, hroots, hD, -, h_loc_13041, hPc, hu'⟩ := hCF K N M c u0 hlast hc hu hcard
  have hfin : Module.finrank ℚ K ≤ (N + 1).factorial := by
    have : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨h_loc_18939⟩
    have : IsGalois ℚ K := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ K := IsGalois.card_aut_eq_finrank ℚ K
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet K)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f K)
      _ = (Nat.card (f.rootSet K)).factorial := Nat.card_perm
      _ ≤ (N + 1).factorial := Nat.factorial_le (by
          rw [← hfd, Nat.card_coe_set_eq]; exact ncard_rootSet_le f K)
  have hgen : IntermediateField.adjoin ℚ (Set.range α) = ⊤ := by
    have hsub : f.rootSet K ⊆ Set.range α := by
      intro x hx
      have hx' := (mem_rootSet.1 hx).2
      refine hroots x ?_
      rw [← eval_map_algebraMap, ← is_unit_of_matrix_base_change] at hx'
      rw [← eval_map_algebraMap]
      exact hx'
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ Algebra.adjoin ℚ (f.rootSet K) := by
      rw [SplittingField.adjoin_rootSet f]; exact Algebra.mem_top
    exact IntermediateField.adjoin.mono _ _ _ hsub (IntermediateField.algebra_adjoin_le_adjoin ℚ _ hx)
  intro k k' hk hk' hm
  have hL : 0 < skolemPeriod_1 (N + 1) := Nat.factorial_pos _
  have key : ∀ a b, skolemPeriod_1 (N + 1) * (skolem_bound_2 A C (N + 1) M + 1) < a →
      a % skolemPeriod_1 (N + 1) = b % skolemPeriod_1 (N + 1) → recSeq_1 (N + 1) c u0 a = 0 →
      recSeq_1 (N + 1) c u0 b = 0 := by
    intro a b ha hab h0
    have hq : skolem_bound_2 A C (N + 1) M < a / skolemPeriod_1 (N + 1) :=
      (Nat.le_div_iff_mul_le hL).2 (by rw [mul_comm]; exact ha.le)
    have := h_le_1259 K (N + 1) M n α P hfin hn hinj eva_108 hα hgen h_loc_13041 hPc (a % skolemPeriod_1 (N + 1)) _
      (Nat.mod_lt _ hL) hq (by rw [Nat.div_add_mod, ← hu', h0]; simp) (b / skolemPeriod_1 (N + 1))
    rw [hab, Nat.div_add_mod, ← hu'] at this
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hD
  exact ⟨key k k' hk hm, key k' k hk' hm.symm⟩

end w_arith.Roth_1.Subspace_1
