import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem boa_100 (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {c c' : ℝ} (hc : c ≤ c') {a : WittVector p S}
    (ha : bounded_adjoin_representation p K n w c a) : bounded_adjoin_representation p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem bounded_adjoin_int_cast (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) (c : ℕ) (k : ℤ) :
    bounded_adjoin_representation p K n w (c : ℝ) (k : WittVector p S) :=
  boa_100 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem bounded_adjoin_sum (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, bounded_adjoin_representation p K n w (c : ℝ) (f i)) : bounded_adjoin_representation p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using bounded_adjoin_int_cast (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))).1

private theorem bounded_adjoin_prod (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, bounded_adjoin_representation p K n w (c : ℝ) (f i)) :
    bounded_adjoin_representation p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using bounded_adjoin_int_cast (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c = c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))

private theorem bounded_adjoin_det (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, bounded_adjoin_representation p K n w (c : ℝ) (A a b)) :
    bounded_adjoin_representation p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine bounded_adjoin_sum h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (bounded_adjoin_int_cast h 0 (Equiv.Perm.sign σ : ℤ))
    (bounded_adjoin_prod h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem bounded_adjoin_matrix_entry (h : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, bounded_adjoin_representation p K n w (c : ℝ) (A a b)) (i l : ι) :
    bounded_adjoin_representation p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine bounded_adjoin_det h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) h c 1
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) h c 0
  · exact hA a b
end

theorem polynomial_separation_criterion : polynomial_degree_condition_48 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, dif_105⟩ := hc.units
  obtain ⟨h_le_2620, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.valuation_comparison_of_linear_forms z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, h_mem_15⟩ := (dif_105 j).1
  choose x' hx' h_arg_2616 using fun l => (hx l).2
  have hC : P.indexed_block_matrix z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [SplitIndexSystem.indexed_block_matrix, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have h_monic_44 : ∀ a b, bounded_adjoin_representation p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, SplitIndexSystem.valuation_comparison_of_linear_forms]
    split_ifs
    · exact (h_le_2620 _).2 _
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) (n := m + 1) h g 1
    · simpa using bounded_adjoin_int_cast (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'), Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := bounded_adjoin_matrix_entry (n := m + 1) h F g h_monic_44 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ h_mem_15 hadj) (h_arg_2616 l)
    refine boa_100 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end w_arith.FixedDegree_1
