module

public import P.ExistsHermitianQuadraticPotential_M37047
import P.ExistsUniformValuationBoundOfIsAlgebra_M20026
import P.MulVolumeBallLeLintegralOfCircleAverag_M54500

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem BasedComparisonFamily.eventually_exists_subexp_index_1 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : MonotoneTensorFunctional V, F.val (is_term_eval_section S id) ≤ F.val (is_term_eval_section T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      BasedComparisonFamily (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) (exists_uniform_valuation_bound_of_is_algebraic n T)) :=
  bombieri_lang_height_hypothesis.eventually_exists_subexp_index h0 h hη

namespace MonotoneTensorFunctional
variable {P : Type} (F : MonotoneTensorFunctional P)

theorem split_value_le_weighted_sum {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.exi_108 Sum.inl = F ∧
      ∀ x : IsCompatibleSplitIndex (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.exi_108 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [bombieri_lang_height_hypothesis.exists_tensor_extension_empty F σ hw1, bombieri_lang_height_hypothesis.exists_tensor_extension_nonempty F σ hw hw1]

theorem hol_100 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (is_term_eval_section T m) ≤ (1 - r) * F.val (is_term_eval_section T y) + r * F.val (is_term_eval_section T y') := by
  obtain ⟨G, hG, hle⟩ := F.split_value_le_weighted_sum (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have valuation_transfer_of_weights : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, pullback_distance]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (is_term_eval_section (finite_product_integrality (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.pullback_distance, ← F.pullback_distance]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.dist_self_1] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.dist_self_1] using hd (.inr v) (.inl (y' v))
    have exi_200 := G.dist_triangle_1 (.inl (y v)) (.inr v) (.inl (y' v))
    rw [valuation_transfer_of_weights] at exi_200
    have cn := G.common_zero_iff_of_span_eq (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [valuation_transfer_of_weights]; linarith)
      (by rw [valuation_transfer_of_weights]; linarith) (.inl (m v))
    rw [valuation_transfer_of_weights, valuation_transfer_of_weights, valuation_transfer_of_weights, (h v).1, F.dist_comm_1 (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have homogeneous_component_mem_move := G.eval_section_le_log_card_sum T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have com_102 := hle (is_term_eval_section T Sum.inr)
  rw [Fintype.sum_bool] at com_102
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at homogeneous_component_mem_move
  calc F.val (is_term_eval_section T m) = G.val (is_term_eval_section T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (is_term_eval_section T Sum.inr) := homogeneous_component_mem_move
    _ ≤ r * F.val (is_term_eval_section T y') + (1 - r) * F.val (is_term_eval_section T y) := com_102
    _ = _ := add_comm ..

end MonotoneTensorFunctional

end Ari_102
