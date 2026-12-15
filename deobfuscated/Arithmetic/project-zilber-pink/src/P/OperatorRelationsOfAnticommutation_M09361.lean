module
public import P.ComplexCoordinateComponents_M00010

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : MonomialParameters}

def branched_fiber_values (e : Fin (2 ^ l) ≃ modular_matrix_space l) (a : analytic_ideal_condition_1 → BoundedLatticePairs l) :
    Fin (2 ^ l) ⊕ BranchedFiberData 4 (2 ^ l) ⊕ Bool × BranchedFiberData (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_lattice_pairs_equiv (e : Fin (2 ^ l) ≃ modular_matrix_space l) (f : (Fin (2 ^ l) → F) → DifferentialHeightData) :
    ∑ θ, f θ = ∑ θ : BoundedLatticePairs l, f fun k => θ (e k) := by
  exact ((Equiv.arrowCongr e (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_reindex_lattice_pairs (e : Fin (2 ^ l) ≃ modular_matrix_space l) (f : (Fin 4 → BranchedFiberData (4 + 1) (2 ^ l) → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → BoundedLatticePairs l, f fun v q => u v q.1 (e q.2) := by
  exact (Equiv.sum_comp
    { toFun := fun u v q => u v q.1 (e q.2), invFun := fun u v a b => u v (a, e.symm b)
      left_inv := fun u => by ext; simp, right_inv := fun u => by ext; simp } f).symm

variable [Val]

lemma height_data_matrix_bound (h : admissible_support_index D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (analytic_ideal_condition_1 → BoundedLatticePairs l) → DifferentialHeightData) (G : Bool → (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData),
      (∀ c v, height_data_bound D j s (A c v)) ∧ (∀ b, height_data_bound D j s fun a : Fin 4 × Fin 4 → BoundedLatticePairs l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, IndicatorDecomposition D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, determinant_complexity_bound (A c) x) fun b => G b x := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ l) ≃ modular_matrix_space l) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨A, G, hA, hG, hAn, h_le_7775, hu, hz, ht⟩ := h
  refine ⟨fun c v a => A c v (branched_fiber_values e a), fun b x => G b fun z => x z.1 z.2.1 (e z.2.2), fun c v => ⟨?_, fun a => hAn c v _⟩,
    fun b => ⟨joint_weight_filtration_reindex (hG b) fun z => ((z.1, z.2.1), e z.2.2), fun a => ⟨(ht fun z => a (z.1, z.2.1) (e z.2.2)).f670928 (some b), h_le_7775 b _⟩⟩,
    fun c c' v v' y y' h1 h2 h3 => hu c c' v v' _ _ h1 h2 fun k => congrFun h3 (e k),
    fun c v y hy b q hq => funext fun w => by simpa [branched_fiber_values] using hz c v _ hy b (q, e.symm w) hq, fun x => ?_⟩
  · exact joint_weight_filtration_congr (joint_weight_filtration_reindex (hA c v) (Sum.elim (fun k => (none, e k)) (Sum.elim (fun q => (some (.inl q.1), e q.2))
      fun q => (some (.inr (q.1, q.2.1)), e q.2.2)))) fun x => congrArg (A c v) (funext fun i => by rcases i with k | q | q <;> rfl)
  · convert ht (fun z => x z.1 z.2.1 (e z.2.2)) using 2
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    rename_i st
    rcases st with _ | b
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [determinant_complexity_bound, sum_lattice_pairs_equiv e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [sum_reindex_lattice_pairs e]
      rfl
    · rfl

def operator_relations_of_anticommutation (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_binary_row_fiber (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, operator_relations_of_anticommutation hi p.2} = card (Fin (binary_row_index hi (.inl hi))) := by
  rw [Fintype.card_fin]
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [operator_relations_of_anticommutation, binary_row_index]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [operator_relations_of_anticommutation, binary_row_index]

lemma height_data_binary_bound (h : admissible_support_index D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (analytic_ideal_condition_1 → BoundedLatticePairs l) → DifferentialHeightData) (G : Bool → (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData),
      (∀ hi v, height_data_bound D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, height_data_bound D j s fun a : Fin 4 × Fin 4 → BoundedLatticePairs l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ operator_relations_of_anticommutation hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, IndicatorDecomposition D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (determinant_complexity_bound (B false) x + determinant_complexity_bound (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hu, hz, ht⟩ := height_data_matrix_bound h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G,
    fun hi v => ?_, hG, fun hi v y hy q hq => ?_, fun x => ?_⟩
  · cases hi
    · exact (hA _ v).mono (by omega)
    · exact (height_data_bound.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · cases hi
    · exact hz _ v y hy true q (by have := q.isLt; simp [operator_relations_of_anticommutation] at hq; simp; omega)
    · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c : Fin 4, A c.castSucc v y ≠ 0 from hy)
      exact hz _ v y hc false q (by have := c.isLt; simp [operator_relations_of_anticommutation] at hq; simp; omega)
  · convert ht x using 2
    rename_i st
    rcases st with _ | b
    · show _ + _ = ∑ c, determinant_complexity_bound (A c) x
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      calc _ = ∑ θ : BoundedLatticePairs l, ∑ u : Fin 4 → Fin 5 → BoundedLatticePairs l, ∑ c : Fin 4,
              ∏ v, A c.castSucc v (complex_coordinate_components θ (x v) fun c' => u (boolean_index_action v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun u _ =>
              prod_sum_eq_sum_prod_of_unique (fun c v => A c.castSucc v (complex_coordinate_components θ (x v) fun c' => u (boolean_index_action v c')))
                fun c c' v v' h1 h2 => Fin.castSucc_injective _ (hu _ _ v v' (complex_coordinate_components θ (x v) fun b => u (boolean_index_action v b)) (complex_coordinate_components θ (x v') fun b => u (boolean_index_action v' b)) h1 h2 rfl)
        _ = ∑ θ : BoundedLatticePairs l, ∑ c : Fin 4, ∑ u : Fin 4 → Fin 5 → BoundedLatticePairs l,
              ∏ v, A c.castSucc v (complex_coordinate_components θ (x v) fun c' => u (boolean_index_action v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · rfl

theorem exists_matrix_height_bound (h : admissible_support_index D j p 4 (2 ^ l) s) :
    ∃ A : finite_family_type (BoundedLatticePairs l), finite_monomial_condition D j p A ∧ ∀ row st side, height_data_bound D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, h0, ht⟩ := height_data_binary_bound h
  have cut : ∀ hi, bounded_block_product_decomposition D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (binary_row_index hi (.inl hi))) (determinant_complexity_bound (B hi)) :=
    fun hi => bounded_block_product_decomposition.mat_100 (hB hi) (operator_relations_of_anticommutation hi) (h0 hi) (card_binary_row_fiber hi)
  let ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData := fun st => st.elim (fun hi => determinant_complexity_bound (B hi)) G
  have hR : ∀ row st, bounded_block_product_decomposition D j (1000 * (s + 2 ^ l)) row (Fin (binary_row_index row st)) (ψ st) := by
    intro row st
    have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rcases st with hi | b
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (bounded_block_product_decomposition.matrix_height_of_card_eight (cut hi).operator_family_lipschitz_bound (by simp [binary_row_index, hr])).mono ?_
        cases hi <;> simp [binary_row_index] <;> omega
    · exact (bounded_block_product_decomposition.matrix_height_of_card_eight (hG b) (by simp [binary_row_index])).mono (by omega)
  unfold bounded_block_product_decomposition at hR
  choose A hA h_mem_1180 using hR
  exact ⟨A, ⟨ψ, ht, h_mem_1180⟩, hA⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
