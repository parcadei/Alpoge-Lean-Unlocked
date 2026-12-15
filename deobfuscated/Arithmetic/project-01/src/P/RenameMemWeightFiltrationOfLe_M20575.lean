import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1.polynomial_degree_condition_115
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.FixedDegree_1

variable {p : ℕ} [Fact p.Prime]

def map_relation_term_1 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : RelationTerm fun _ : κ' => n) : RelationTerm fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem weight_rename_of_proportional {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : Mat_100 fun _ : κ' => n) :
    finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) (Finsupp.mapDomain (map_relation_term_1 n f) a) = finrank_adjoin_le_card_of_galois_labels p 1 a := by
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h := fun (i : RelationTerm fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * exists_monic_division_degree_bound p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem rename_mem_weight_filtration_of_le {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : Pol_101 R fun _ : κ' => n} (hP : P ∈ weight_filtration_1 p (fun _ : κ' => n) R 1 γ) :
    rename (map_relation_term_1 n f) P ∈ weight_filtration_1 p (fun _ : κ => n) R 1 γ' := by
  rw [mem_iff_support_weight_le] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [weight_rename_of_proportional]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem rename_mem_weighted_submodule_1 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ} {P : Pol_101 R fun _ : κ' => n}
    (hP : P ∈ weighted_polynomial_submodule_1 p (fun _ : κ' => n) R 1 γ) : rename (map_relation_term_1 n f) P ∈ weighted_polynomial_submodule_1 p (fun _ : κ => n) R 1 γ := by
  rw [mem_filtration_iff_support] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [weight_rename_of_proportional]
  exact hP u (mem_support_iff.2 hu)

end polynomial_degree_condition_115

open MvPolynomial

theorem weight_filtration_le_of_reindex : polynomial_degree_condition_115 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (polynomial_degree_condition_115.map_relation_term_1 n e) P,
    ⟨polynomial_degree_condition_115.rename_mem_weighted_submodule_1 e hP.1, polynomial_degree_condition_115.rename_mem_weight_filtration_of_le e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end w_arith.FixedDegree_1
