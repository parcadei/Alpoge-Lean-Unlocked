module
public import Q.OneMatrixAction_M97701
public import Q.ArithmeticAction_M54411

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace PolynomialRelations_7
def supported_variables_filtration (k : Type*) [Field k] (n m : ℕ) : Mri_100 (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mem_filtration_iff_supported {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (supported_variables_filtration k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl
theorem chart_filtration_monotone (m : ℕ) : Monotone (supported_variables_filtration k n m).F := by
  exact fun _ _ _ => le_rfl
theorem algebra_map_mem_polynomial_filtration_zero (m : ℕ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (supported_variables_filtration k n m).F 0 := by
  exact mem_filtration_iff_supported.2 (Subalgebra.algebraMap_mem _ c)
theorem variable_mem_filtration_1 {m : ℕ} {v : V n} (wed_100 : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (supported_variables_filtration k n m).F x := by
  exact mem_filtration_iff_supported.2 (X_mem_supported.2 wed_100)
theorem witt_row_filtration (m : ℕ) (i : Fin n) :
    witt_coefficient_condition (supported_variables_filtration k n m) 0 m (map_one_intertwine_iff p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  rw [mem_filtration_iff_supported]
  simp only [map_one_intertwine_iff, WittVector.coeff_mk]
  split_ifs
  exacts [Subalgebra.one_mem _, X_mem_supported.2 hj]
private theorem variable_filtration_bound {Φ : Mri_100 (MvPolynomial (V n) k)} {γ : ℤ} {m : ℕ} (e : Fin n → ℕ)
    (i0 i : Fin n) (h0 : (X (i, 0) : MvPolynomial (V n) k) ∈ Φ.F γ)
    (h1 : ∀ i, witt_coefficient_condition Φ 0 m (map_one_intertwine_iff p fun j => (X (i, j) : MvPolynomial (V n) k))) :
    witt_coefficient_condition Φ γ m (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h := (witt_coefficient_condition.witt_weight_bound_teichmuller (p := p) (m := m) h0).mul ((h1 i0).pow (e i))
  unfold exists_chart_for_parameter_fiber
  split_ifs
  · simpa using h
  · simpa using h.mul (h1 i)
theorem chart_coordinate_weight_zero (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    witt_coefficient_condition (supported_variables_filtration k n m) 0 m (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  exact variable_filtration_bound e i0 i (variable_mem_filtration_1 (Nat.zero_le m) 0) (witt_row_filtration m)
end PolynomialRelations_7

open PolynomialRelations_7 in
theorem witt_matrix_preserves_support {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (arithmeticAction_1 B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, witt_coefficient_condition (supported_variables_filtration k n m) 0 m (z i) := fun i j hj => mem_filtration_iff_supported.2 (hz i j hj)
  have h := Mri_100.aeval_mem_complexity_filtration (supported_variables_filtration k n m) (chart_filtration_monotone m) (algebra_map_mem_polynomial_filtration_zero m) (fun _ : V n => (0 : ℤ))
    (fun v => (arithmeticAction_1 B z v.1).coeff v.2) 0 P (fun v h => by
      have := witt_coefficient_condition.arithmeticAction_1 (algebra_map_mem_polynomial_filtration_zero (n := n) m) B hz' v.1 v.2 (mem_supported.1 hP h)
      rw [mem_filtration_iff_supported] at this ⊢
      exact this) (fun a _ => by simp [Finsupp.weight_apply])
  rw [mem_filtration_iff_supported] at h
  exact h
theorem universal_coeff_mem_supported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (exists_universal_support_polynomial p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  exact X_mem_supported.2 hj
open PolynomialRelations_7 in
theorem chart_coeff_mem_supported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := by
  exact fun j hj => mem_filtration_iff_supported.1 (chart_coordinate_weight_zero m e i0 i j hj)
namespace PolynomialRelations_7
variable {s : ℕ}

theorem witt_matrix_action_complexity (Φ : Mri_100 (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, wit_102 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : weighted_polynomial_relation_1 (vector_weight p) s P) :
    ev k (arithmeticAction_1 B z) P ∈ Φ.F s := by
  refine Mri_100.aeval_mem_complexity_filtration Φ hm hk (fun v => (vector_weight p v : ℤ)) (fun v => (arithmeticAction_1 B z v.1).coeff v.2) s P
    (fun v _ => ?_) (mem_weight_filtration_iff_1.1 (mem_weighted_filtration_iff.2 hP))
  convert wit_102.arithmeticAction_1 hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl using 2
  simp only [vector_weight]
  push_cast
  ring
theorem constant_mem_weight_zero_1 (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (weighted_polynomial_filtration_1 k u).F 0 := by
  rw [MvPolynomial.algebraMap_eq]
  exact constant_mem_weight_zero_2 u c
theorem witt_variables_complexity (m : ℕ) (i : Fin n) :
    wit_102 (weighted_polynomial_filtration_1 k fun v : V n => (prime_order p v : ℤ)) 0 m
      (map_one_intertwine_iff p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [map_one_intertwine_iff, WittVector.coeff_mk]
  split_ifs with h
  · subst h
    simpa using (weighted_polynomial_filtration_1 k fun v : V n => (prime_order p v : ℤ)).one
  · convert variable_mem_weighted_polynomial_filtration (R := k) (fun v : V n => (prime_order p v : ℤ)) (i, j) using 2
    simp [prime_order, h]
theorem chart_coordinate_weight_one (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    wit_102 (weighted_polynomial_filtration_1 k fun v : V n => (prime_order p v : ℤ)) 1 m
      (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := monotone_weight_filtration (R := k) (fun v : V n => (prime_order p v : ℤ))
  have h1 : wit_102 (weighted_polynomial_filtration_1 k fun v : V n => (prime_order p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    witt_coefficient_condition.toR hm (witt_coefficient_condition.witt_weight_bound_teichmuller (by
      simpa [prime_order] using variable_mem_weighted_polynomial_filtration (R := k) (fun v : V n => (prime_order p v : ℤ)) (i, 0)))
  have h := wit_102.mul hm h1 (wit_102.pow hm (witt_variables_complexity m i0) (e i))
  unfold exists_chart_for_parameter_fiber
  split_ifs
  · simpa using h
  · simpa using wit_102.mul hm h (witt_variables_complexity m i)
theorem witt_fixed_row_filtration (m : ℕ) (i ist_101 : Fin n) :
    witt_coefficient_condition (weighted_polynomial_filtration_1 k fun v : V n => -(wei_121 i v : ℤ)) 0 m
      (map_one_intertwine_iff p fun j => (X (ist_101, j) : MvPolynomial (V n) k)) := by
  intro j _
  simp only [map_one_intertwine_iff, WittVector.coeff_mk]
  split_ifs with h
  · simpa using (weighted_polynomial_filtration_1 k fun v : V n => -(wei_121 i v : ℤ)).one
  · convert variable_mem_weighted_polynomial_filtration (R := k) (fun v : V n => -(wei_121 i v : ℤ)) (ist_101, j) using 2
    simp [wei_121, h]
theorem chart_coordinate_weight_shift (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    witt_coefficient_condition (weighted_polynomial_filtration_1 k fun v : V n => -(wei_121 i v : ℤ)) (if i' = i then -1 else 0) m
      (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  refine variable_filtration_bound e i0 i' ?_ (witt_fixed_row_filtration m i)
  convert variable_mem_weighted_polynomial_filtration (R := k) (fun v : V n => -(wei_121 i v : ℤ)) (i', 0) using 2
  by_cases h : i' = i <;> simp [wei_121, h]
end PolynomialRelations_7

open PolynomialRelations_7 in
theorem matrix_eval_preserves_weight (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : weighted_polynomial_relation_1 (vector_weight p) s P) : weighted_polynomial_relation_1 (vector_weight p) s (ev k (arithmeticAction_1 B (exists_universal_support_polynomial p k)) P) := by
  refine mem_weighted_filtration_iff.1 (witt_matrix_action_complexity (weighted_polynomial_filtration_1 k fun v : V n => (vector_weight p v : ℤ))
    (monotone_weight_filtration _) (constant_mem_weight_zero_1 _) B _ (fun i m j _ => ?_) hP)
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  convert variable_mem_weighted_polynomial_filtration (R := k) (fun v : V n => (vector_weight p v : ℤ)) (i, j) using 2
  simp only [vector_weight]
  push_cast
  ring
open PolynomialRelations_7 in
theorem chart_action_evaluation_bound (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : weighted_polynomial_relation_1 (vector_weight p) s P) :
    weighted_polynomial_relation_1 (prime_order p) s (ev k (arithmeticAction_1 B (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  exact mem_weighted_filtration_iff.1 (witt_matrix_action_complexity (weighted_polynomial_filtration_1 k fun v : V n => (prime_order p v : ℤ))
    (monotone_weight_filtration _) (constant_mem_weight_zero_1 _) B _ (fun i m => chart_coordinate_weight_one m e i0 i) hP)
open PolynomialRelations_7 in
theorem weighted_degree_of_evaluated_action (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : le_support_weight (coordinate_order p i) μ (ev k (arithmeticAction_1 B (exists_universal_support_polynomial p k)) P)) :
    le_support_weight (wei_121 i) μ (ev k (arithmeticAction_1 B (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set c := exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k)
  have e1 : ev k (arithmeticAction_1 B c) P = ev k c (ev k (arithmeticAction_1 B (exists_universal_support_polynomial p k)) P) := by
    rw [map_coordinate_eval]
    simp only [witt_map_action, map_universal_witt_polynomial_1]
  have h := Mri_100.aeval_mem_complexity_filtration (weighted_polynomial_filtration_1 k fun v : V n => -(wei_121 i v : ℤ)) (monotone_weight_filtration _) (constant_mem_weight_zero_1 _)
    (fun v : V n => -(coordinate_order p i v : ℤ)) (fun v => (c v.1).coeff v.2) (-(μ : ℤ))
    (ev k (arithmeticAction_1 B (exists_universal_support_polynomial p k)) P) (fun v _ => by
      convert chart_coordinate_weight_shift (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl using 2
      by_cases wed_100 : v.1 = i <;> simp [coordinate_order, wed_100]) (mem_weight_filtration_iff_1.1 (mem_neg_filtration_iff.2 hP))
  rw [e1]
  exact mem_neg_filtration_iff.1 h
end MultivariatePolynomial_2
