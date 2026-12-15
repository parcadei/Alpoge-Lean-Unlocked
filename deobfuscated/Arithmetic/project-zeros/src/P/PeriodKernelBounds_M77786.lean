module

public import Mathlib

@[expose] public section

open Finset
namespace Ari_102.FiniteConfigurations.FiniteFamilies_8

variable {K A B : Type*} [Fintype K] [Fintype A] [DecidableEq A] {k : ℕ}

def PeriodKernelBounds (k : ℕ) (ω : K → A) : Prop := ∀ a, #{i | ω i = a} * Fintype.card A = k

theorem PeriodKernelBounds.period_kernel_bounds_perm {ω : K → A} (h : PeriodKernelBounds k ω) (σ : Equiv.Perm K) :
    PeriodKernelBounds k fun i => ω (σ i) := by
  intro a
  rw [← h a, card_equiv (s := {i | ω (σ i) = a}) σ (t := {i | ω i = a}) (by simp)]

theorem PeriodKernelBounds.period_kernel_bounds_perm_1 {ω : K → A} (h : PeriodKernelBounds k ω) (τ : Equiv.Perm A) :
    PeriodKernelBounds k fun i => τ (ω i) := by
  intro a
  simpa only [Equiv.apply_eq_iff_eq_symm_apply] using h (τ.symm a)

theorem PeriodKernelBounds.exists_perm_of_card_eq {ω ω' : K → A} (h : PeriodKernelBounds k ω) (h' : PeriodKernelBounds k ω') :
    ∃ σ : Equiv.Perm K, ∀ i, ω (σ i) = ω' i := by
  have hc a : #{i | ω' i = a} = #{i | ω i = a} :=
    Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((h' a).trans (h a).symm)
  exact ⟨Equiv.ofFiberEquiv (f := ω') (g := ω) fun a =>
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype, hc]), Equiv.ofFiberEquiv_map _⟩

theorem exists_period_kernel_of_card_multiple {m : ℕ} (hk : Fintype.card K = m * Fintype.card A) :
    ∃ ω : K → A, PeriodKernelBounds (Fintype.card K) ω := by
  obtain ⟨e⟩ := Fintype.card_eq.1 (by simp [hk] : Fintype.card K = Fintype.card (Fin m × A))
  refine ⟨fun i => (e i).2, fun a => ?_⟩
  rw [card_equiv (s := {i | (e i).2 = a}) e (t := univ ×ˢ {a})
      (fun i => by simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]),
    card_product, card_univ, Fintype.card_fin, card_singleton, mul_one, hk]

theorem PeriodKernelBounds.weighted_laurent_linear_combination {R : Type*} [CommSemiring R] {ω : K → A} (h : PeriodKernelBounds k ω) (f : A → R) :
    (∑ i, f (ω i)) * Fintype.card A = k * ∑ a, f a := by
  rw [← sum_fiberwise univ ω fun i => f (ω i), Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_card_nsmul (b := f a) fun i hi => ?_, nsmul_eq_mul, ← h a]
  · push_cast
    ring
  exact congrArg f (mem_filter.1 hi).2

theorem PeriodKernelBounds.map [Nonempty A] [Fintype B] [DecidableEq B] {ω : K → A} (h : PeriodKernelBounds k ω)
    {r : A → B}
    (hr : PeriodKernelBounds (Fintype.card A) r) : PeriodKernelBounds k fun i => r (ω i) := by
  intro b
  have e := h.weighted_laurent_linear_combination fun a => if r a = b then (1 : ℕ) else 0
  simp only [sum_boole, Nat.cast_id] at e
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A))
  rw [mul_right_comm, e, mul_assoc, hr b]

theorem period_kernel_bounds_of_equal_fibers {r : K → A} (h : ∀ a a', #{i | r i = a} = #{i | r i = a'}) :
    PeriodKernelBounds (Fintype.card K) r := by
  intro a
  have hK := card_eq_sum_card_fiberwise (f := r) (s := univ) (t := univ) (by intro _ _; simp)
  rw [card_univ] at hK
  rw [hK, sum_congr rfl fun a' _ => (h a a').symm, sum_const, card_univ, smul_eq_mul, mul_comm]

theorem period_kernel_bounds_restrict {N : Type*} [DecidableEq N] {I J : Finset N} (h : I ⊆ J) (X : N → Type*)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] :
    PeriodKernelBounds (Fintype.card ((n : J) → X n)) fun (b : (n : J) → X n) (n : I) => b ⟨n, h n.2⟩ := by
  apply period_kernel_bounds_of_equal_fibers
  intro a a'
  let g (c : (n : I) → X n) (b : (n : J) → X n) (n : J) : X n :=
    if hn : (n : N) ∈ I then c ⟨n, hn⟩ else b n
  have h_loc_3708 c b : (fun n : I => g c b ⟨n, h n.2⟩) = c := funext fun n => dif_pos n.2
  have h_loc_11273 c c' b (hb : (fun n : I => b ⟨n, h n.2⟩) = c) : g c (g c' b) = b := by
    subst hb
    funext n
    by_cases hn : (n : N) ∈ I
    · exact dif_pos hn
    · exact (dif_neg hn).trans (dif_neg hn)
  refine card_nbij' (g a') (g a) ?_ ?_ ?_ ?_ <;> intro b hb <;> simp only [mem_coe, mem_filter,
    mem_univ, true_and] at hb ⊢
  · exact h_loc_3708 a' b
  · exact h_loc_3708 a b
  · exact h_loc_11273 a a' b hb
  · exact h_loc_11273 a' a b hb

end Ari_102.FiniteConfigurations.FiniteFamilies_8
