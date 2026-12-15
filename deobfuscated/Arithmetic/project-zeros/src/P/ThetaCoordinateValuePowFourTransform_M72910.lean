module

public import P.IndependentTriple_M95056
public import P.PairedIntegralsEqDiagonal_M09279

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSumIntegrals
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def extend_coloring_value (z : (V → Fin m) → A) (x : ∀ s : IndependentTriple V m, Ξ s.1.2) (t : V → Fin (m + 1))
    (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, extend_label_at q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def theta_coordinate_value_pow_four_transform (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : IndependentTriple V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (extend_coloring_value r z x t)

theorem extended_coloring_at_vertex (z : (V → Fin m) → A) (x : ∀ s : IndependentTriple V m, Ξ s.1.2) (q : V → Fin m)
    (v : V) :
    extend_coloring_value r z x (extend_label_at q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, extend_label_at q' v = extend_label_at q v := ⟨q, rfl⟩
  rw [extend_coloring_value, dif_pos h, extend_label_injective v h.choose_spec]

theorem extend_coloring_value_apply (z : (V → Fin m) → A) (x : ∀ s : IndependentTriple V m, Ξ s.1.2) (s : IndependentTriple V m) :
    extend_coloring_value r z x s.1.1 s.1.2 = x s :=
  dif_neg s.2

theorem extend_coloring_update_ne (z : (V → Fin m) → A) (x : ∀ s : IndependentTriple V m, Ξ s.1.2) {q : V → Fin m}
    (a : A) {t : V → Fin (m + 1)} {v : V} (h : extend_label_at q v ≠ t) :
    extend_coloring_value r (Function.update z q a) x t v = extend_coloring_value r z x t v := by
  unfold extend_coloring_value
  split_ifs with h'
  · rw [Function.update_of_ne (by rintro rfl; exact h h'.choose_spec)]
  · rfl

theorem det_transform_sum_eq_sum_choices {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    theta_coordinate_value_pow_four_transform r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, theta_coordinate_value_pow_four_transform r θ fun t => G (c t) := by
  funext x
  simp only [theta_coordinate_value_pow_four_transform, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact Finset.sum_comm

theorem ne_zero_of_det_transform_ne_zero {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : theta_coordinate_value_pow_four_transform r θ G ≠ 0)
    (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun hG => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun hG _), mul_zero]

variable {θ}

theorem abs_det_transform_le (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : IndependentTriple V m, Ξ s.1.2) :
    |(theta_coordinate_value_pow_four_transform r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (extend_coloring_value r z x t) : ℝ)| := by
  rw [theta_coordinate_value_pow_four_transform, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  simp only [Rat.cast_mul, Rat.cast_prod, abs_mul, Finset.abs_prod]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with h | h <;> simp [h]

theorem exists_det_fourth_power_index (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    {N : ℕ} {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n)
    (x : ∀ s : IndependentTriple V m, Ξ s.1.2) :
    ∃ n : ℤ, theta_coordinate_value_pow_four_transform r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hk : ∀ q a, ∃ k : ℤ, θ q a = k := fun q a =>
    (hθ q a).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  choose k hk using hk
  refine ⟨∑ z, (∏ q, k q (z q)) * ∏ t, n t (extend_coloring_value r z x t), ?_⟩
  simp only [theta_coordinate_value_pow_four_transform, hk, hn, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum,
    Int.cast_mul, Int.cast_prod, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {satisfies_polynomial_system_1 Wo : V → Type} [∀ v, Fintype (satisfies_polynomial_system_1 v)] [∀ v, Fintype (Wo v)] {R ν : ℕ}
  (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, satisfies_polynomial_system_1 v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, satisfies_polynomial_system_1 v) × Fin R) → ℚ)

theorem differential_family_estimate_eq_transform : ((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ =
    theta_coordinate_value_pow_four_transform (Ξ := fun v => Fin ν → satisfies_polynomial_system_1 v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ
      fun _ => exists_uniform_valuation_bound_of_is_algebraic ν T := by
  funext x
  simp only [Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic, independent_triple_family, theta_coordinate_value_pow_four_transform, Ari_102.exists_uniform_valuation_bound_of_is_algebraic]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold extend_coloring_value
  split_ifs <;> rfl

theorem differential_family_eq_det (x) : ((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ x =
    theta_coordinate_value_pow_four_transform (Ξ := fun v => (Fin ν → satisfies_polynomial_system_1 v) × (Fin ν → Wo v))
      (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => tensor_power_height_bound ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  simp only [Inv_100.differential_family_estimate, Inv_100.exists_uniform_valuation_bound_of_is_algebraic, independent_triple_family, theta_coordinate_value_pow_four_transform, tensor_power_height_bound]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold extend_coloring_value
  split_ifs <;> rfl

end Ari_102.FiniteConfigurations.FiniteSumIntegrals
