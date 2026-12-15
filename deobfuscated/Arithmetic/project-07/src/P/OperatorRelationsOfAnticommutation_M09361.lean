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
    ∑ θ, f θ = ∑ θ : BoundedLatticePairs l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_reindex_lattice_pairs (e : Fin (2 ^ l) ≃ modular_matrix_space l) (f : (Fin 4 → BranchedFiberData (4 + 1) (2 ^ l) → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → BoundedLatticePairs l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma height_data_matrix_bound (h : admissible_support_index D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (analytic_ideal_condition_1 → BoundedLatticePairs l) → DifferentialHeightData) (G : Bool → (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData),
      (∀ c v, height_data_bound D j s (A c v)) ∧ (∀ b, height_data_bound D j s fun a : Fin 4 × Fin 4 → BoundedLatticePairs l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, IndicatorDecomposition D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, determinant_complexity_bound (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, n746359, h_le_391, cls, zero, exi_200⟩ := h
  let e : Fin (2 ^ l) ≃ modular_matrix_space l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → BoundedLatticePairs l) → Fin 4 × BranchedFiberData 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (branched_fiber_values e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => n746359 ..⟩,
    fun b => ⟨joint_weight_filtration_reindex (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(exi_200 _).f670928 (some b), h_le_391 ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => branched_fiber_values e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _)
  · simpa [branched_fiber_values] using zero c v _ k b (q, e.symm i) hq
  · convert exi_200 (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [branched_differential_height, Option.elim_none, determinant_complexity_bound, sum_lattice_pairs_equiv e, sum_reindex_lattice_pairs e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def operator_relations_of_anticommutation (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_binary_row_fiber (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, operator_relations_of_anticommutation hi p.2} = card (Fin (binary_row_index hi (.inl hi))) := by
  unfold operator_relations_of_anticommutation
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [binary_row_index]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [binary_row_index]

lemma height_data_binary_bound (h : admissible_support_index D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (analytic_ideal_condition_1 → BoundedLatticePairs l) → DifferentialHeightData) (G : Bool → (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData),
      (∀ hi v, height_data_bound D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, height_data_bound D j s fun a : Fin 4 × Fin 4 → BoundedLatticePairs l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ operator_relations_of_anticommutation hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, IndicatorDecomposition D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (determinant_complexity_bound (B false) x + determinant_complexity_bound (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, exi_200⟩ := height_data_matrix_bound h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (height_data_bound.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [operator_relations_of_anticommutation, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : determinant_complexity_bound (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, determinant_complexity_bound (A c.castSucc) x := by
      simp only [determinant_complexity_bound]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => prod_sum_eq_sum_prod_of_unique _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert exi_200 x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem exists_matrix_height_bound (h : admissible_support_index D j p 4 (2 ^ l) s) :
    ∃ A : finite_family_type (BoundedLatticePairs l), finite_monomial_condition D j p A ∧ ∀ row st side, height_data_bound D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, exi_200⟩ := height_data_binary_bound h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => bounded_block_product_decomposition.mat_100 (hB hi) (operator_relations_of_anticommutation hi) (zero hi) (card_binary_row_fiber hi)
  have exists_complementary_rank_minor : ∀ row st, bounded_block_product_decomposition D j (1000 * (s + 2 ^ l)) row (Fin (binary_row_index row st))
      (Sum.elim (fun hi => determinant_complexity_bound (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : binary_row_index hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (bounded_block_product_decomposition.matrix_height_of_card_eight (good hi).operator_family_lipschitz_bound (by simp [binary_row_index, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (bounded_block_product_decomposition.matrix_height_of_card_eight (hG b) (by simp [binary_row_index])).mono (by omega)
  choose A h1 h2 using exists_complementary_rank_minor
  exact ⟨A, ⟨Sum.elim (fun hi => determinant_complexity_bound (B hi)) G, exi_200, h2⟩, h1⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
