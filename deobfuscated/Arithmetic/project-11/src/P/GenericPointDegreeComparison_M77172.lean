module

public import P.FgAdjoinAndIsTranscendenceBasis_M80111

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace FiniteIntegralSums

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem abs_tensor_power_le {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ) (z : ∀ v, Fin n → X v) :
    |(exists_uniform_valuation_bound_of_is_algebraic n x z : ℝ)| ≤ M ^ n := by
  rw [exists_uniform_valuation_bound_of_is_algebraic, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exists_uniform_exp_bound (x : (∀ v, X v) → ℚ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  have := single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|)]

omit [DecidableEq V] in
theorem prod_card_le_exp_of_sum_log_le {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  refine le_trans ?_ (Real.exp_le_exp.2 hX)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => Real.le_exp_log _

theorem card_function_pairs_le_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, mul_comm _ (l : ℝ), Real.exp_nat_mul, two_mul, Real.exp_add]
  gcongr
  exacts [prod_card_le_exp_of_sum_log_le hX, prod_card_le_exp_of_sum_log_le hY]

omit [DecidableEq V] in
theorem sum_log_card_function_le {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hN l.cast_nonneg

end FiniteIntegralSums

namespace MonotoneTensorFunctional.SquareCornerBounds

variable {F : MonotoneTensorFunctional P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem configuration_weight_shift {l : ℕ} (H : F.SquareCornerBounds (exists_uniform_valuation_bound_of_is_algebraic l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.SquareCornerBounds (exists_uniform_valuation_bound_of_is_algebraic l (Ari_102.exists_bounded_integer_kernel_generators x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (is_term_eval_section b y)) := by
  rw [← F.pow]
  exact (H.exists_bounded_integer_kernel_generators (hb.exists_uniform_valuation_bound_of_is_algebraic l) (FiniteIntegralSums.abs_tensor_power_le hβ l)).fg_adjoin_and_is_transcendence_basis (fun _ w => (fun i => (w i).1, fun i => (w i).2))
    fun _ => prod_mul_distrib

theorem generic_point_degree_comparison {m r l ϱ : ℕ} (H : F.SquareCornerBounds (exists_uniform_valuation_bound_of_is_algebraic m x) y θ δ h s) (hx : Integral x) {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) : F.SquareCornerBounds (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (is_term_eval_section x y)) := by
  let e : Fin m ⊕ Fin r ≃ Fin l × Fin ϱ := Fintype.equivOfCardEq (by simpa using hm)
  rw [← F.pow]
  refine (H.exists_bounded_integer_kernel_generators (hx.exists_uniform_valuation_bound_of_is_algebraic r) (FiniteIntegralSums.abs_tensor_power_le hM r)).fg_adjoin_and_is_transcendence_basis
    (fun _ w => (fun i => w (e (.inl i)).1 (e (.inl i)).2, fun i => w (e (.inr i)).1 (e (.inr i)).2)) fun z => ?_
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Ari_102.exists_bounded_integer_kernel_generators]
  rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]

theorem square_corner_bounds_sum_1 {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : finite_assignment_approximation θ acc J S x)
    (H : ∀ θ', F.SquareCornerBounds x y θ' δ h s) : F.SquareCornerBounds S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, hA⟩ := hS
  simpa only [Fintype.card_fin] using pol_100 (fun j => (H (2 ^ k j)⁻¹).signed_transform_bound (A j)) (H 0).nonneg_of_invariant_approximation (Z₀ := Z)
    fun z => by simpa only [div_eq_inv_mul] using hA z

end MonotoneTensorFunctional.SquareCornerBounds

end Ari_102
