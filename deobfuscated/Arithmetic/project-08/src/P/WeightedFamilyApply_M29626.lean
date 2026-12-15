module

public import P.HomogeneousEliminationData_M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : FiniteFamilyData B}

theorem exists_tensor_factorization (t : FiniteIndexData_1 D Z' W') {S : Inv_100 B Z' W' V X'} {T : Inv_100 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : FiniteIndexData_1 D Z W, (∀ b, t'.prime_measure_scale_estimate b = t.prime_measure_scale_estimate b) ∧ (∀ i, t'.etale_solution_of_coarsening i = t.etale_solution_of_coarsening i) ∧
      BasedComparisonFamily (t.partial_assignment_value S) (t'.partial_assignment_value T) := by
  let t' : FiniteIndexData_1 D Z W :=
    { ArithmeticCompatibility := t.ArithmeticCompatibility, auxiliary_matrix_minor := t.auxiliary_matrix_minor, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, transformed_pair_mem X' t.summand_index_type p → transformed_pair_mem X t'.summand_index_type p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, BasedComparisonFamily.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {ArithmeticCompatibility auxiliary_matrix_minor : Type} {Dc : D.J → Type} [Fintype ArithmeticCompatibility] [Nonempty ArithmeticCompatibility] [Fintype auxiliary_matrix_minor] [Nonempty auxiliary_matrix_minor]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def filtration_polynomial_data (l : B → Fin n → ArithmeticCompatibility) (x : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.indexed_value j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem weighted_family_apply_1 (T : Inv_100 B Z W V X) (z : B → Fin n → Z × ArithmeticCompatibility) (w : B → Fin n → W)
    (x : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) : (extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T).exists_uniform_valuation_bound_of_is_algebraic n z w x =
      if x = filtration_polynomial_data (fun b i => (z b i).2) x ∧
          ∀ a, D.partial_map a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.exists_uniform_valuation_bound_of_is_algebraic n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [Inv_100.exists_uniform_valuation_bound_of_is_algebraic, extend_by_product, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def finite_index_data_of_minor (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
    (φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ) (x₀ : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :
    FiniteIndexData_1 D (Fin n → Z) (Fin n → W) where
  ArithmeticCompatibility := Fin n → ArithmeticCompatibility
  auxiliary_matrix_minor := Fin n → auxiliary_matrix_minor
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def coordinate_elimination_family (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
    (φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ) (x₀ : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :
    ∀ p, (Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X (.inl p)) → transformed_pair_mem (fun v => Fin n → X v) (finite_index_data_of_minor u θ φ x₀).summand_index_type p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def swap_compatibility_equiv : (B → Fin n → ArithmeticCompatibility) × (B → Fin n → Z) ≃ (B → Fin n → Z × ArithmeticCompatibility) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ite_sum_zero_eq_sum_ite {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem family_evaluation_comparison {P₀ : Type} (T : Inv_100 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
    {φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ} (hφ : rational_label_condition (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :
    weighted_configuration_value (Sum.map pl id) φ (((extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T).exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ) x =
      (finite_index_data_of_minor u θ φ x₀).partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n) fun p => coordinate_elimination_family u θ φ x₀ p (x (.inl p)) := by
  classical
  have valuation_transfer_of_weights : ∀ (l : B → Fin n → ArithmeticCompatibility) (x' : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = filtration_polynomial_data l x' → x' = filtration_polynomial_data l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [filtration_polynomial_data, h3]
  have hnew : ∀ (l : B → Fin n → ArithmeticCompatibility) p, (Sum.map pl id p).isLeft → filtration_polynomial_data l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → ArithmeticCompatibility) j, φ j (filtration_polynomial_data l x) = (finite_index_data_of_minor u θ φ x₀).η j (l (D.indexed_value j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [weighted_configuration_value, Inv_100.differential_family_estimate, mul_sum, FiniteIndexData_1.partial_assignment_value]
  simp only [ite_sum_zero_eq_sum_ite]
  rw [sum_comm, ← (swap_compatibility_equiv (B := B) (Z := Z) (ArithmeticCompatibility := ArithmeticCompatibility) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (filtration_polynomial_data l x) _ (by simp), ite_eq_left (hnew l), weighted_family_apply_1, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [weighted_family_apply_1, ite_eq_right fun h => hx (valuation_transfer_of_weights l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end Ari_102.FiniteConfigurations.FiniteProduct_1
