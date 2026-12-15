module

public import P.HomogeneousEliminationData_M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B]
  [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : FiniteFamilyData B}

theorem exists_tensor_factorization (t : FiniteIndexData_1 D Z' W') {S : Inv_100 B Z' W' V X'} {T : Inv_100 B Z W V X}
    (e : Z' ≃ Z) (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : FiniteIndexData_1 D Z W, (∀ b, t'.prime_measure_scale_estimate b = t.prime_measure_scale_estimate b) ∧ (∀ i, t'.etale_solution_of_coarsening i = t.etale_solution_of_coarsening i) ∧
      BasedComparisonFamily (t.partial_assignment_value S) (t'.partial_assignment_value T) := by
  classical
  refine ⟨⟨t.ArithmeticCompatibility, t.auxiliary_matrix_minor, t.Dc, fun b l z => k (t.u b l (e.symm z)),
    fun b l z => t.θ b l (e.symm z), t.η⟩, fun _ => rfl, fun _ => rfl,
    BasedComparisonFamily.sub' (fun | .inl v => g v | .inr _ => id) fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
  refine (Fintype.sum_equiv (.piCongrRight fun _ => e.symm) _ _ fun z => ?_).symm
  simp only [h, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply] <;> rfl

variable {ArithmeticCompatibility auxiliary_matrix_minor : Type} {Dc : D.J → Type} [Fintype ArithmeticCompatibility] [Nonempty ArithmeticCompatibility] [Fintype auxiliary_matrix_minor] [Nonempty auxiliary_matrix_minor]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def filtration_polynomial_data (l : B → Fin n → ArithmeticCompatibility) (x : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :
    ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i =>
    (l (D.indexed_value j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem weighted_family_apply_1 (T : Inv_100 B Z W V X) (z : B → Fin n → Z × ArithmeticCompatibility) (w : B → Fin n → W)
    (x : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) : (extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T).exists_uniform_valuation_bound_of_is_algebraic n z w x =
      if x = filtration_polynomial_data (fun b i => (z b i).2) x ∧
          ∀ a, D.partial_map a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.exists_uniform_valuation_bound_of_is_algebraic n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  classical
  simp only [Inv_100.exists_uniform_valuation_bound_of_is_algebraic, extend_by_product]
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h => ⟨funext fun p => ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩
  rcases p with p | j
  exacts [rfl, funext fun i => (h i).2 j]

open Classical in
def finite_index_data_of_minor (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
    (φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :
    FiniteIndexData_1 D (Fin n → Z) (Fin n → W) where
  ArithmeticCompatibility := Fin n → ArithmeticCompatibility
  auxiliary_matrix_minor := Fin n → auxiliary_matrix_minor
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def coordinate_elimination_family (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
    (φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :
    ∀ p, (Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X (.inl p)) →
      transformed_pair_mem (fun v => Fin n → X v) (finite_index_data_of_minor u θ φ x₀).summand_index_type p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def swap_compatibility_equiv : (B → Fin n → ArithmeticCompatibility) × (B → Fin n → Z) ≃ (B → Fin n → Z × ArithmeticCompatibility) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem family_evaluation_comparison {P₀ : Type} (T : Inv_100 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
    {φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ} (hφ : rational_label_condition (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) :
    weighted_configuration_value (Sum.map pl id) φ (((extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T).exists_uniform_valuation_bound_of_is_algebraic n).differential_family_estimate u θ) x =
      (finite_index_data_of_minor u θ φ x₀).partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n) fun p => coordinate_elimination_family u θ φ x₀ p (x (.inl p)) := by
  classical
  have hf : ∀ (l : B → Fin n → ArithmeticCompatibility) (x' : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p),
      (∀ p, x' (.inl p) = x (.inl p)) → filtration_polynomial_data l x' = filtration_polynomial_data l x := fun l x' h =>
    funext fun p => by rcases p with p | j <;> simp [filtration_polynomial_data, h]
  have hη : ∀ (l : B → Fin n → ArithmeticCompatibility) j, (finite_index_data_of_minor u θ φ x₀).η j (l (D.indexed_value j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) = φ j (filtration_polynomial_data l x) := by
    refine fun l j => hφ j _ _ fun p hp => ?_
    rcases p with p | j'
    · simp at hp
    · simp at hp
      subst hp
      simp [filtration_polynomial_data]
  simp only [weighted_configuration_value, Inv_100.differential_family_estimate, FiniteIndexData_1.partial_assignment_value, mul_sum, Finset.ite_sum_zero]
  rw [sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type' _)
  refine Fintype.sum_equiv swap_compatibility_equiv.symm _ _ fun z => ?_
  have h1 : ∀ p, (Sum.map pl id p).isLeft → filtration_polynomial_data (fun b i => (z b i).2) x p = x p := by
    rintro (p | j) hp
    exacts [rfl, by simp at hp]
  rw [sum_eq_single (filtration_polynomial_data (fun b i => (z b i).2) x), ite_cond_eq_true _ _ (eq_true h1), weighted_family_apply_1]
  · by_cases hc : ∀ a, D.partial_map a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2
    · rw [ite_cond_eq_true, ite_cond_eq_true]
      · refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) ?_
        · exact (hη (fun b i => (z b i).2) j).symm
        · rfl
      all_goals first | exact eq_true hc | (apply eq_true; exact ⟨(hf _ _ fun _ => rfl).symm, hc⟩)
    · rw [ite_cond_eq_false, ite_cond_eq_false, mul_zero, mul_zero]
      all_goals first | exact eq_false hc | (apply eq_false; exact fun h => hc h.2)
  · intro x' _ hx'
    by_cases hC : ∀ p, (Sum.map pl id p).isLeft → x' p = x p
    · rw [ite_cond_eq_true _ _ (eq_true hC), weighted_family_apply_1, ite_cond_eq_false, mul_zero, mul_zero]
      apply eq_false
      exact fun h => hx' (h.1.trans (hf _ _ fun p => hC (.inl p) rfl))
    · exact ite_cond_eq_false _ _ (eq_false hC)
  · simp

end Ari_102.FiniteConfigurations.FiniteProduct_1
