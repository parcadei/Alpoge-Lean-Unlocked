import P.GaloisDimensionEq_M04669

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem core_hypothesis_holds_5 : admissibility_hypothesis := by
  intro cl co la en commuting_span_involution_bound k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd eva_108
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.valuation_pow_degree_le_of_total_degree_le (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, exists_finite_valuation_test X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (derivation_smul_constant ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := commuting_span_involution_bound k F X f _ _ _ (eva_108.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', lie_bracket_eq_zero_of_ne, h'⟩ => ?_⟩
  have chart_linear_comp_eq_transition : ∀ P ∈ D ∪ D', LocalGermData X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, lie_bracket_eq_zero_of_ne P (by simpa [c] using hP)]
  have map_mod_principal : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, dot_product_singleton_words⟩ := e1 n e _ r q τ (fun P h => if_pos h) chart_linear_comp_eq_transition map_mod_principal h
  obtain ⟨m', h_loc_5042, h_loc_23591⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) chart_linear_comp_eq_transition map_mod_principal h'
  have ap : ∀ g, exists_finite_valuation_test X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, exists_simple_lie_retract X n (exists_finite_valuation_test X f) g = exists_simple_lie_retract X n a' g + (-u) • exists_simple_lie_retract X n a g := fun g => by
    simp only [exists_simple_lie_retract, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, eval_two_relation_of_algebraic_coefficients X n (if P ∈ D then z P else z' P) P i (exists_simple_lie_retract X n (exists_finite_valuation_test X f) g) = _ :=
    fun P hP i g => by rw [li, ← galois_dimension_eq X co (hz P hP), map_add, map_smul, galois_dimension_eq, galois_dimension_eq, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, chart_linear_comp_eq_transition, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (h_loc_5042 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [dot_product_singleton_words, h_loc_23591, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
