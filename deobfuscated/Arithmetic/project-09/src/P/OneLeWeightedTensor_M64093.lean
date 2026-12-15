module

public import P.TendstoOfFlatValuationTransfer_M33831
public import Q.ExistsUniversalSupportPolynomial_M29380

@[expose] public section

open Finset

namespace Ari_102.FieldValuedPoint

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ P → ℝ}

def weighted_tensor_value (φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ := φ (FiniteModularCombinatorics.first_factor_relation_of_product (push y T))

variable (h : FiniteModularCombinatorics.GermExpressionBound φ) (y : V → P)
include h

theorem weighted_tensor_value_nonneg (T : (∀ v, X v) → ℚ) : 0 ≤ weighted_tensor_value φ y T := h.nonneg_of_invariant_approximation _

theorem weighted_tensor_value_zero : weighted_tensor_value φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem one_le_weighted_tensor {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ weighted_tensor_value φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.one_le_log_norm_discr_sum _ (fun _ => t) ht

theorem weighted_tensor_value_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : BasedComparisonFamily S T) : weighted_tensor_value φ y S ≤ weighted_tensor_value φ y T :=
  h.exists_residue_specialization (H.push y)

theorem weighted_tensor_value_mul (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    weighted_tensor_value φ y (exists_bounded_integer_kernel_generators S T) = weighted_tensor_value φ y S * weighted_tensor_value φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.fg_adjoin_and_is_transcendence_basis (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.fg_adjoin_and_is_transcendence_basis (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem weighted_tensor_value_pow (T : (∀ v, X v) → ℚ) (n : ℕ) : weighted_tensor_value φ y (exists_uniform_valuation_bound_of_is_algebraic n T) = weighted_tensor_value φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.fg_adjoin_and_is_transcendence_basis (fun _ x i v => x v i) fun _ => rfl
  · exact h.fg_adjoin_and_is_transcendence_basis (fun _ x v i => x i v) fun _ => rfl

theorem weighted_tensor_value_sum_le {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    weighted_tensor_value φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, weighted_tensor_value φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [weighted_tensor_value, this]
  exact h.pol_100 s _

omit y in
theorem weighted_tensor_value_push {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    weighted_tensor_value φ y (push f T) = weighted_tensor_value φ (y ∘ f) T :=
  le_antisymm (h.fg_adjoin_and_is_transcendence_basis (fun _ x v => x (f v) v) fun _ => rfl) (h.fg_adjoin_and_is_transcendence_basis (fun _ x _ => x) fun _ => rfl)

theorem weighted_tensor_value_le_one_of_constant (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : weighted_tensor_value φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [weighted_tensor_value, this]
  exact h.log_height_le_of_local_bounds p T

theorem weighted_tensor_product_bound [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    weighted_tensor_value φ y (S + T) ≤
      max (weighted_tensor_value φ y S) (weighted_tensor_value φ y T) * weighted_tensor_value φ y (finite_product_integrality (A := Bool) (univ : Finset V)) := by
  set u := weighted_tensor_value φ y (finite_product_integrality (A := Bool) (univ : Finset V)) with hu
  set m := max (weighted_tensor_value φ y S) (weighted_tensor_value φ y T) with hm
  have hu1 : 1 ≤ u := one_le_weighted_tensor h y (finite_assignment_bound _)
  have hm1 : 1 ≤ m := (one_le_weighted_tensor h y hS).trans (le_max_left ..)
  refine FiniteModularCombinatorics.le_of_pow_le_polynomial_mul_pow (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := product_comparison_family S T n
  rw [← weighted_tensor_value_pow h, hW]
  refine (weighted_tensor_value_sum_le h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : weighted_tensor_value φ y (finite_product_integrality (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← weighted_tensor_value_pow h]
    refine weighted_tensor_value_mono h y ((tensor_comparison_of_card_le (B := Fin n → Bool) _ ?_).trans (finite_product_weight_compatibility _ n).2).exists_residue_specialization
    simpa using Nat.choose_le_two_pow n k
  refine (weighted_tensor_value_mono h y (hres k)).trans ?_
  rw [weighted_tensor_value_mul h, weighted_tensor_value_mul h, weighted_tensor_value_pow h, weighted_tensor_value_pow h, mul_pow, mul_comm (m ^ n)]
  have hS0 := weighted_tensor_value_nonneg h y S
  have adj_101 := weighted_tensor_value_nonneg h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem log_weighted_tensor_value_constant (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (weighted_tensor_value φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, weighted_tensor_value_zero h, Real.log_zero]
  · rw [le_antisymm (weighted_tensor_value_le_one_of_constant h y T hy) (one_le_weighted_tensor h y hT), Real.log_one]

omit y in
noncomputable def monotone_tensor_functional : MonotoneTensorFunctional P where
  val x := Real.log (weighted_tensor_value φ x.y x.T)
  zero y := by rw [weighted_tensor_value_zero h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (one_le_weighted_tensor h y hS)) (weighted_tensor_value_mono h y H)
  mul S T y hS hT := by
    rw [weighted_tensor_value_mul h, Real.log_mul (one_pos.trans_le (one_le_weighted_tensor h y hS)).ne'
      (one_pos.trans_le (one_le_weighted_tensor h y hT)).ne']
  push f T y _ := by rw [weighted_tensor_value_push h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_weighted_tensor_value_constant h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (one_le_weighted_tensor h y hS)
    have h2 := one_pos.trans_le (one_le_weighted_tensor h y hT)
    have h3 := one_pos.trans_le (one_le_weighted_tensor h y (finite_assignment_bound (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (one_le_weighted_tensor h y hST)) (weighted_tensor_product_bound h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (weighted_tensor_value φ y S) (weighted_tensor_value φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  number_field_polynomial_of_local_data T y hy := log_weighted_tensor_value_constant h y T hy

end Ari_102.FieldValuedPoint
