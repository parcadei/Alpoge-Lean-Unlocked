module

public import P.WeightedSumOnCountFibre_M27089

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def lie_102 (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem label_count_lt_successor (c : A → L) (a : Fin n → A) (l : L) : lie_102 c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem sum_eq_sum_mul_multiplicity_1 [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * lie_102 c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, lie_102]

theorem embedding_bound_congr (c : A → L) {a b : Fin n → A} (h : lie_102 (fun x => x) a = lie_102 (fun x => x) b) :
    lie_102 c a = lie_102 c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (lie_102 c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * lie_102 (fun x => x) a x :=
    fun a l => by rw [← sum_eq_sum_mul_multiplicity_1 (fun x => x) a fun x => if c x = l then 1 else 0]; simp [lie_102]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem tensor_comparison_of_local_support {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (hlo_118 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    tensor_comparison R T := by
  classical
  refine tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, wed_100⟩ := not_forall.1 hp
    rw [hlo_118 x hp, prod_eq_zero (mem_univ v) (by simp [wed_100]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem weighted_sum_on_count_fibre_eq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, lie_102 (c v) (z v) = τ v) :
    weighted_sum_on_count_fibre c T n τ z = exists_uniform_valuation_bound_of_is_algebraic n T z := ite_eq_left fun v l => congrFun (h v) l

theorem weighted_sum_eq_zero_of_count_ne {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, lie_102 (c v) (z v) = τ v) :
    weighted_sum_on_count_fibre c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem counts_eq_of_weighted_sum_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : weighted_sum_on_count_fibre c T n τ z ≠ 0) :
    ∀ v, lie_102 (c v) (z v) = τ v := by_contra fun h' => h (weighted_sum_eq_zero_of_count_ne c T h')

theorem nonzero_of_weighted_fibre_sum_ne_zero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : weighted_sum_on_count_fibre c T n τ z ≠ 0) : exists_uniform_valuation_bound_of_is_algebraic n T z ≠ 0 :=
  weighted_sum_on_count_fibre_eq c T (counts_eq_of_weighted_sum_ne_zero h) ▸ h

theorem weighted_count_eq_sum [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, lie_102 (c v) (z v) = τ v) : weighted_degree_sum β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_eq_sum_mul_multiplicity_1, h]

theorem count_fibre_tensor_comparison (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : tensor_comparison (weighted_sum_on_count_fibre c T n τ) (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  tensor_comparison_of_local_support (fun _ a => a) (fun v a => lie_102 (c v) a = τ v) (fun _ => weighted_sum_on_count_fibre_eq c T)
    fun _ => weighted_sum_eq_zero_of_count_ne c T

def label_count (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨lie_102 (c v) (z v) l, label_count_lt_successor ..⟩

theorem index_eq_iff_componentwise {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    label_count c z = τ ↔ ∀ v, lie_102 (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, label_count]

theorem sum_eq_supported_term [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, lie_102 (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (label_count c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (index_eq_iff_componentwise.2 h).symm) (by simp)

theorem fibre_entropy_identity [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), weighted_sum_on_count_fibre c T n (fun v l => τ v l) = exists_uniform_valuation_bound_of_is_algebraic n T := by
  funext z
  rw [sum_eq_supported_term (c := c) _ fun _ _ => weighted_sum_eq_zero_of_count_ne c T]
  exact weighted_sum_on_count_fibre_eq c T fun _ => rfl

theorem log_card_function_family [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def exists_arithmetic_threshold (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem grid_product_factorization {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => exists_arithmetic_threshold (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [exists_arithmetic_threshold, Function.uncurry]

theorem nested_power_bound_eq {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (exists_uniform_valuation_bound_of_is_algebraic (m * n) T fun v => exists_arithmetic_threshold (X v) m n (z v)) = exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic n T) z := grid_product_factorization T z

theorem sum_flatten_eq_sum_sum {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (exists_arithmetic_threshold A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [exists_arithmetic_threshold, Function.uncurry]

end Ari_102.FiniteConfigurations
