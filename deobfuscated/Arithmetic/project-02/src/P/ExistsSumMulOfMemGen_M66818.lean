module
public import P.Jump_M35996

@[expose] public section

namespace Corollaries_1.LogCotangent_1.finite_place_condition_of_bounded_valuations
open MvPolynomial w_arith.V.EffectiveForm_1

private noncomputable def exists_sum_mul_of_mem_gen (N : ℕ) (H : MvPolynomial Unit ℤ) : Fin (N + 1) → ℤ :=
  fun v => H.coeff (Finsupp.single () v)

private def box (N : ℕ) : Finset (Fin (N + 1) → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(2 ^ N : ℤ)) (2 ^ N)

private theorem coefficient_vector_mem_box {N : ℕ} {H : MvPolynomial Unit ℤ} (hH : Bounded_1 N H) :
    exists_sum_mul_of_mem_gen N H ∈ box N := by
  refine Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 (abs_le.1 ?_)
  have : (H.coeff (Finsupp.single () (v : ℕ))).natAbs ≤ 2 ^ N := by
    by_cases ha : Finsupp.single () (v : ℕ) ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  rw [exists_sum_mul_of_mem_gen, Int.abs_eq_natAbs]
  exact_mod_cast this

private theorem coefficient_vector_inj_on (N : ℕ) : Set.InjOn (exists_sum_mul_of_mem_gen N) {H | Bounded_1 N H} := by
  have key : ∀ P : MvPolynomial Unit ℤ, Bounded_1 N P → ∀ a ∈ P.support,
      ∃ v : Fin (N + 1), Finsupp.single () (v : ℕ) = a := fun P hP a ha =>
    ⟨⟨a (), Nat.lt_succ_of_le ((Finsupp.le_degree () a).trans ((le_totalDegree ha).trans hP.1))⟩,
      (Finsupp.unique_single a).symm⟩
  intro H hH H' h_le_7456 h
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := key H hH a ha
    exact congrFun h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := key H' h_le_7456 a ha'
    exact congrFun h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem integer_box_card (N : ℕ) : (box N).card = (2 ^ (N + 1) + 1) ^ (N + 1) := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  have h : (2 : ℤ) ^ N = ((2 ^ N : ℕ) : ℤ) := by push_cast; rfl
  rw [h, pow_succ]
  omega

private theorem minpoly_nat_degree_le_of_size {N : ℕ} {H : MvPolynomial Unit ℤ} (hH : Bounded_1 N H) :
    (uniqueAlgEquiv ℤ Unit H).natDegree ≤ N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  have := (le_totalDegree (mem_support_iff.2 h)).trans hH.1
  simp at this
  omega

private noncomputable def integer_matrix_to_field (E : Type) [Field E] (H : MvPolynomial Unit ℤ) : Polynomial E :=
  (uniqueAlgEquiv ℤ Unit H).map (algebraMap ℤ E)

private theorem aeval_option_equiv_left {E : Type} [Field E] (H : MvPolynomial Unit ℤ) (t : E) :
    aeval (fun _ : Unit => t) H = (integer_matrix_to_field E H).eval t := by
  rw [integer_matrix_to_field, Polynomial.eval_map, eval₂_const_uniqueAlgEquiv, aeval_def]

private theorem integer_polynomial_map_eq_zero {E : Type} [Field E] [CharZero E] (H : MvPolynomial Unit ℤ) :
    integer_matrix_to_field E H = 0 ↔ H = 0 := by
  rw [integer_matrix_to_field, Polynomial.map_eq_zero_iff (RingHom.injective_int _),
    map_eq_zero_iff _ (uniqueAlgEquiv ℤ Unit).injective]

private theorem period_series_relation {G : ℕ → ℕ} (hG : Num_100 G) (N : ℕ) :
    (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ G^[2] N := by
  have h1 : (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ 2 ^ ((N + 2) ^ 2) := by
    calc (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ (2 ^ (N + 2)) ^ (N + 1) * 2 ^ (N + 2) := by
          gcongr
          · have := Nat.one_le_two_pow (n := N + 1)
            rw [pow_succ 2 (N + 1)]
            omega
          · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ ((N + 2) ^ 2) := by
          rw [← pow_mul, ← pow_add]
          ring_nf
  have h2 : (N + 2) ^ 2 ≤ G^[1] N :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 N)
  exact h1.trans (hG.two_pow_succ_le_of_scale_separation h2)

theorem exists_finset_exceptional_scalars {G : ℕ → ℕ} (hG : Num_100 G) (N : ℕ) (E : Type) [Field E]
    [CharZero E] :
    ∃ V : Finset E, V.card ≤ G^[2] N ∧ ∀ t, t ∈ V ↔ Exceptional_1 N fun _ : Unit => t := by
  classical
  have hfin : {H : MvPolynomial Unit ℤ | Bounded_1 N H}.Finite :=
    Set.Finite.of_injOn (f := exists_sum_mul_of_mem_gen N) (t := ↑(box N)) (fun _ hH => coefficient_vector_mem_box hH)
      (coefficient_vector_inj_on N) (box N).finite_toSet
  have hcard : hfin.toFinset.card ≤ (2 ^ (N + 1) + 1) ^ (N + 1) := integer_box_card N ▸
    Finset.card_le_card_of_injOn (exists_sum_mul_of_mem_gen N) (fun _ hH => coefficient_vector_mem_box (hfin.mem_toFinset.1 hH))
      fun _ hH _ h_le_7456 h => coefficient_vector_inj_on N (hfin.mem_toFinset.1 hH) (hfin.mem_toFinset.1 h_le_7456) h
  refine ⟨hfin.toFinset.biUnion fun H => (integer_matrix_to_field E H).roots.toFinset, ?_, fun t => ?_⟩
  · calc _ ≤ ∑ H ∈ hfin.toFinset, (integer_matrix_to_field E H).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ hfin.toFinset, N := Finset.sum_le_sum fun H hH =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (minpoly_nat_degree_le_of_size (hfin.mem_toFinset.1 hH))))
      _ = hfin.toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 ^ (N + 1) + 1) ^ (N + 1) * N := Nat.mul_le_mul_right _ hcard
      _ ≤ G^[2] N := period_series_relation hG N
  · simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, integer_polynomial_map_eq_zero,
      Polynomial.IsRoot.def, ← aeval_option_equiv_left]
    exact ⟨fun ⟨H, hH, eva_108, ht⟩ => ⟨H, eva_108, hH, ht⟩, fun ⟨H, eva_108, hH, ht⟩ => ⟨H, hH, eva_108, ht⟩⟩

end Corollaries_1.LogCotangent_1.finite_place_condition_of_bounded_valuations
