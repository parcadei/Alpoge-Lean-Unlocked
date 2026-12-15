module

public import P.WeightedSumOnCountFibre_M27089

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def lie_102 (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem label_count_lt_successor (c : A → L) (a : Fin n → A) (l : L) : lie_102 c a l < n + 1 :=
  Nat.lt_succ_of_le <| (card_filter_le _ _).trans (card_univ.trans (Fintype.card_fin n)).le

theorem sum_eq_sum_mul_multiplicity_1 [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * lie_102 c a l := by
  classical
  rw [← sum_fiberwise univ (fun i => c (a i))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, mul_comm, lie_102]

theorem embedding_bound_congr (c : A → L) {a b : Fin n → A}
    (h : lie_102 (fun x => x) a = lie_102 (fun x => x) b) : lie_102 c a = lie_102 c b := by
  classical
  funext l
  have key : ∀ a : Fin n → A,
      (lie_102 c a l : ℝ) = ∑ x, (if c x = l then (1 : ℝ) else 0) * lie_102 (fun x => x) a x := fun a => by
    rw [← sum_eq_sum_mul_multiplicity_1 (fun x => x) a fun x => if c x = l then (1 : ℝ) else 0]; simp [lie_102]
  exact_mod_cast (key a).trans (by rw [h, ← key b] : _ = (lie_102 c b l : ℝ))

end count

theorem tensor_comparison_of_local_support {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v)
    (p : ∀ v, X v → Prop) (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v))
    (hlo_118 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) : tensor_comparison R T := by
  classical
  refine tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hx : ∀ v, p v (x v)
  · simp [hR x hx, hx]
  · obtain ⟨v, wed_100⟩ := not_forall.1 hx
    rw [hlo_118 x hx, prod_eq_zero (mem_univ v) (by simp [wed_100]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem weighted_sum_on_count_fibre_eq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, lie_102 (c v) (z v) = τ v) : weighted_sum_on_count_fibre c T n τ z = exists_uniform_valuation_bound_of_is_algebraic n T z :=
  ite_eq_left fun v l => congrFun (h v) l

theorem weighted_sum_eq_zero_of_count_ne {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ¬∀ v, lie_102 (c v) (z v) = τ v) : weighted_sum_on_count_fibre c T n τ z = 0 :=
  ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem counts_eq_of_weighted_sum_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : weighted_sum_on_count_fibre c T n τ z ≠ 0) : ∀ v, lie_102 (c v) (z v) = τ v :=
  not_not.1 fun hn => h (weighted_sum_eq_zero_of_count_ne c T hn)

theorem nonzero_of_weighted_fibre_sum_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : weighted_sum_on_count_fibre c T n τ z ≠ 0) : exists_uniform_valuation_bound_of_is_algebraic n T z ≠ 0 := by
  rwa [weighted_sum_on_count_fibre_eq c T (counts_eq_of_weighted_sum_ne_zero h)] at h

theorem weighted_count_eq_sum [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ}
    {z : ∀ v, Fin n → X v} (h : ∀ v, lie_102 (c v) (z v) = τ v) :
    weighted_degree_sum β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_eq_sum_mul_multiplicity_1 (c v) (z v) (β v), h v]

theorem count_fibre_tensor_comparison (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    tensor_comparison (weighted_sum_on_count_fibre c T n τ) (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  tensor_comparison_of_local_support (fun _ w => w) (fun v w => lie_102 (c v) w = τ v) (fun _ => weighted_sum_on_count_fibre_eq c T)
    fun _ => weighted_sum_eq_zero_of_count_ne c T

def label_count (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) :=
  ⟨lie_102 (c v) (z v) l, label_count_lt_successor ..⟩

theorem sum_eq_supported_term [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, lie_102 (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0)
    (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = U (label_count c z) z := by
  rw [Finset.sum_apply, sum_eq_single (label_count c z) _ (by simp)]
  intro τ _ hτ
  refine hU τ z fun h => hτ ?_
  funext v l
  exact Fin.ext (congrFun (h v) l).symm

theorem fibre_entropy_identity [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v)
    (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), weighted_sum_on_count_fibre c T n (fun v l => τ v l) = exists_uniform_valuation_bound_of_is_algebraic n T := by
  funext z
  exact (sum_eq_supported_term _ (fun τ _ h => weighted_sum_eq_zero_of_count_ne c T h) z).trans
    (weighted_sum_on_count_fibre_eq c T fun _ => rfl)

theorem log_card_function_family [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) =
      (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [Fintype.card_pi, prod_pow_eq_pow_sum, Real.log_pow]

def exists_arithmetic_threshold (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem nested_power_bound_eq {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (exists_uniform_valuation_bound_of_is_algebraic (m * n) T fun v => exists_arithmetic_threshold (X v) m n (z v)) = exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic n T) z := by
  rw [exists_uniform_valuation_bound_of_is_algebraic, ← finProdFinEquiv.prod_comp]
  simp [exists_arithmetic_threshold, exists_uniform_valuation_bound_of_is_algebraic, Fintype.prod_prod_type]

theorem sum_flatten_eq_sum_sum {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (exists_arithmetic_threshold A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← finProdFinEquiv.sum_comp]
  simp [exists_arithmetic_threshold, Fintype.sum_prod_type]

end Ari_102.FiniteConfigurations
