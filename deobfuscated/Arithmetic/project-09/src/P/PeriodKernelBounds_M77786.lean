module

public import Mathlib

@[expose] public section

open Finset
namespace Ari_102.FiniteConfigurations.FiniteFamilies_8

variable {K A B : Type*} [Fintype K] [Fintype A] [DecidableEq A] {k : ℕ}

def PeriodKernelBounds (k : ℕ) (ω : K → A) : Prop := ∀ a, #{i | ω i = a} * Fintype.card A = k

omit [Fintype A] in
theorem card_fiber_perm (ω : K → A) (σ : Equiv.Perm K) (a : A) : #{i | ω (σ i) = a} = #{i | ω i = a} :=
  card_equiv σ (by simp)

theorem PeriodKernelBounds.period_kernel_bounds_perm {ω : K → A} (h : PeriodKernelBounds k ω) (σ : Equiv.Perm K) : PeriodKernelBounds k fun i => ω (σ i) :=
  fun a => by rw [card_fiber_perm, h a]

theorem PeriodKernelBounds.period_kernel_bounds_perm_1 {ω : K → A} (h : PeriodKernelBounds k ω) (τ : Equiv.Perm A) : PeriodKernelBounds k fun i => τ (ω i) :=
  fun a => by simpa only [Equiv.eq_symm_apply] using h (τ.symm a)

theorem PeriodKernelBounds.exists_perm_of_card_eq {ω ω' : K → A} (h : PeriodKernelBounds k ω) (h' : PeriodKernelBounds k ω') :
    ∃ σ : Equiv.Perm K, ∀ i, ω (σ i) = ω' i := by
  have hc (a : A) : Fintype.card {i // ω' i = a} = Fintype.card {i // ω i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((h' a).trans (h a).symm)
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hc a), Equiv.ofFiberEquiv_map _⟩

theorem exists_period_kernel_of_card_multiple {m : ℕ} (hk : Fintype.card K = m * Fintype.card A) :
    ∃ ω : K → A, PeriodKernelBounds (Fintype.card K) ω := by
  classical
  let e : K ≃ Fin m × A := Fintype.equivOfCardEq (by simp [hk])
  refine ⟨fun i => (e i).2, fun a => ?_⟩
  have : #{i | (e i).2 = a} = #((univ : Finset (Fin m)) ×ˢ ({a} : Finset A)) :=
    card_equiv e fun i => by simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  simp [this, hk]

theorem PeriodKernelBounds.weighted_laurent_linear_combination {R : Type*} [CommSemiring R] {ω : K → A} (h : PeriodKernelBounds k ω) (f : A → R) :
    (∑ i, f (ω i)) * Fintype.card A = k * ∑ a, f a := by
  rw [← sum_fiberwise univ ω, Finset.sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (g := fun _ => f a) fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, ← h a]
  push_cast
  ring

theorem PeriodKernelBounds.map [Nonempty A] [Fintype B] [DecidableEq B] {ω : K → A} (h : PeriodKernelBounds k ω) {r : A → B}
    (hr : PeriodKernelBounds (Fintype.card A) r) : PeriodKernelBounds k fun i => r (ω i) := fun b => by
  have h₁ := h.weighted_laurent_linear_combination fun a => if r a = b then 1 else 0
  simp only [sum_boole, Nat.cast_id] at h₁
  refine Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A)) ?_
  rw [mul_right_comm, h₁, mul_assoc, hr b]

theorem period_kernel_bounds_of_equal_fibers {r : K → A} (h : ∀ a a', #{i | r i = a} = #{i | r i = a'}) :
    PeriodKernelBounds (Fintype.card K) r := fun a => by
  rw [← card_univ (α := K), card_eq_sum_card_fiberwise (f := r) (s := univ) (t := univ) (by simp),
    sum_congr rfl fun a' _ => h a' a, sum_const, card_univ, smul_eq_mul, mul_comm]

theorem period_kernel_bounds_restrict {N : Type*} [DecidableEq N] {I J : Finset N} (h : I ⊆ J) (X : N → Type*)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] :
    PeriodKernelBounds (Fintype.card ((n : J) → X n)) fun (b : (n : J) → X n) (n : I) => b ⟨n, h n.2⟩ := by
  let put (a : (n : I) → X n) (b : (n : J) → X n) : (n : J) → X n :=
    fun n => if hn : n.1 ∈ I then a ⟨n, hn⟩ else b n
  have hres (a b) : (fun n : I => put a b ⟨n, h n.2⟩) = a := funext fun n => dite_eq_left n.2
  have h_loc_11329 (a' b) : put (fun n : I => b ⟨n, h n.2⟩) (put a' b) = b := funext fun n => by
    by_cases hn : n.1 ∈ I <;> simp [put, hn]
  refine period_kernel_bounds_of_equal_fibers fun a a' => card_nbij' (put a') (put a) ?_ ?_ ?_ ?_
  · exact fun b _ => by simpa using hres a' b
  · exact fun b _ => by simpa using hres a b
  · intro b hb
    obtain rfl : _ = a := by simpa using hb
    exact h_loc_11329 a' b
  · intro b hb
    obtain rfl : _ = a' := by simpa using hb
    exact h_loc_11329 a b

end Ari_102.FiniteConfigurations.FiniteFamilies_8
