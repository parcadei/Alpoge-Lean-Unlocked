module

public import P.TendstoOfFlatValuationTransfer_M33831
public import Q.ExistsUniversalSupportPolynomial_M29380

@[expose] public section

open Finset

namespace Ari_102.FieldValuedPoint

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ P → ℝ}

def weighted_tensor_value (φ : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (FiniteModularCombinatorics.first_factor_relation_of_product (push y T))

variable (h : FiniteModularCombinatorics.GermExpressionBound φ) (y : V → P)
include h

theorem weighted_tensor_value_zero : weighted_tensor_value φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem one_le_weighted_tensor {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ weighted_tensor_value φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.one_le_log_norm_discr_sum _ (fun _ => t) ht

theorem weighted_tensor_value_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : BasedComparisonFamily S T) :
    weighted_tensor_value φ y S ≤ weighted_tensor_value φ y T :=
  h.exists_residue_specialization (H.push y)

theorem weighted_tensor_value_mul (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    weighted_tensor_value φ y (exists_bounded_integer_kernel_generators S T) = weighted_tensor_value φ y S * weighted_tensor_value φ y T := by
  rw [weighted_tensor_value, weighted_tensor_value, weighted_tensor_value, ← h.mul']
  exact le_antisymm (h.fg_adjoin_and_is_transcendence_basis (fun _ z => (fun v => (z v).1, fun v => (z v).2)) fun _ => rfl)
    (h.fg_adjoin_and_is_transcendence_basis (fun _ w v => (w.1 v, w.2 v)) fun _ => rfl)

theorem weighted_tensor_value_pow (T : (∀ v, X v) → ℚ) (n : ℕ) : weighted_tensor_value φ y (exists_uniform_valuation_bound_of_is_algebraic n T) = weighted_tensor_value φ y T ^ n := by
  rw [weighted_tensor_value, weighted_tensor_value, ← h.pow]
  exact le_antisymm (h.fg_adjoin_and_is_transcendence_basis (fun _ z i v => z v i) fun _ => rfl)
    (h.fg_adjoin_and_is_transcendence_basis (fun _ w v i => w i v) fun _ => rfl)

theorem weighted_tensor_value_sum_le {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    weighted_tensor_value φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, weighted_tensor_value φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) :=
    funext fun z => by simp [push, Finset.sum_apply]
  rw [weighted_tensor_value, this]
  exact h.pol_100 s _

omit y in
theorem weighted_tensor_value_push {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ)
    (y : V' → P) : weighted_tensor_value φ y (push f T) = weighted_tensor_value φ (y ∘ f) T :=
  le_antisymm (h.fg_adjoin_and_is_transcendence_basis (fun _ z v => z (f v) v) fun _ => rfl) (h.fg_adjoin_and_is_transcendence_basis (fun _ w _ => w) fun _ => rfl)

theorem weighted_tensor_product_bound [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    weighted_tensor_value φ y (S + T) ≤
      max (weighted_tensor_value φ y S) (weighted_tensor_value φ y T) *
        weighted_tensor_value φ y (finite_product_integrality (A := Bool) (univ : Finset V)) := by
  set m := max (weighted_tensor_value φ y S) (weighted_tensor_value φ y T)
  set u := weighted_tensor_value φ y (finite_product_integrality (A := Bool) (univ : Finset V))
  have hm : 1 ≤ m := (one_le_weighted_tensor h y hS).trans (le_max_left _ _)
  have hu : 1 ≤ u := one_le_weighted_tensor h y (finite_assignment_bound _)
  refine FiniteModularCombinatorics.le_of_pow_le_polynomial_mul_pow (C := 1) 1 (mul_pos (by linarith) (by linarith)) fun n => ?_
  obtain ⟨W, hW, hres⟩ := product_comparison_family S T n
  rw [← weighted_tensor_value_pow h y, hW]
  refine (weighted_tensor_value_sum_le h y _ _).trans <| (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  refine (weighted_tensor_value_mono h y (hres k)).trans ?_
  rw [weighted_tensor_value_mul h, weighted_tensor_value_mul h, weighted_tensor_value_pow h, weighted_tensor_value_pow h]
  have h1 : weighted_tensor_value φ y (finite_product_integrality (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n :=
    (weighted_tensor_value_mono h y (tensor_comparison_of_card_le (B := Fin n → Bool) univ
      (by simp [Nat.choose_le_two_pow])).exists_residue_specialization).trans
      ((weighted_tensor_value_mono h y (finite_product_weight_compatibility (A := Bool) univ n).2.exists_residue_specialization).trans (weighted_tensor_value_pow h y _ n).le)
  have adj_101 : 0 ≤ weighted_tensor_value φ y T := h.nonneg_of_invariant_approximation _
  have hS0 : 0 ≤ weighted_tensor_value φ y S := h.nonneg_of_invariant_approximation _
  have h2 : weighted_tensor_value φ y S ^ k * weighted_tensor_value φ y T ^ (n - k) ≤ m ^ k * m ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ hS0 (le_max_left _ _) k)
      (pow_le_pow_left₀ adj_101 (le_max_right _ _) _) (pow_nonneg adj_101 _)
      (pow_nonneg (zero_le_one.trans hm) _)
  refine (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg adj_101 _))
    (pow_nonneg (zero_le_one.trans hu) _)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_comm]

theorem log_weighted_tensor_value_constant (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    Real.log (weighted_tensor_value φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    exacts [⟨default, fun u => hV.elim u⟩, ⟨y v, fun u => hy u v⟩]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [weighted_tensor_value_zero h, Real.log_zero]
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  refine (congrArg Real.log (le_antisymm ?_ (one_le_weighted_tensor h y hT))).trans Real.log_one
  rw [weighted_tensor_value, this]
  exact h.log_height_le_of_local_bounds p T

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
    have h3 :=
      one_pos.trans_le (one_le_weighted_tensor h y (finite_assignment_bound (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (one_le_weighted_tensor h y hST))
      (weighted_tensor_product_bound h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (weighted_tensor_value φ y S) (weighted_tensor_value φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  number_field_polynomial_of_local_data T y hy := log_weighted_tensor_value_constant h y T hy

end Ari_102.FieldValuedPoint
