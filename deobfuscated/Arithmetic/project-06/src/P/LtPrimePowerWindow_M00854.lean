module
public import P.NumberFieldPolynomialCondition_M04412
public import P.CoeffAddIterateVerschiebung_M67488

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial w_arith.V.SeparatingFormFamily

namespace single_lift_condition

theorem witt_polynomial_eval_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S) (N c n : ℕ)
    (hN : g.natDegree ≤ N) (hg : ∀ k, bounded_adjoin_representation p K n x c (g.coeff k)) (scaled_root_bound : g.eval θ = 0)
    (hu : u * ((derivative g).eval θ).coeff 0 = 1) (hθ : bounded_adjoin_representation p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : bounded_adjoin_representation p K n x c (WittVector.teichmuller p u)) : bounded_adjoin_representation p K n x (affine_recursive_degree_bound N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_loc_13410, -, int, h_arg_4944, mulI, -⟩ := witt_evaluation_submodule_laws p K n η S x
  have h_loc_17822 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → bounded_adjoin_representation p K n x a z → bounded_adjoin_representation p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have h_loc_6313 : ∀ a : ℕ, bounded_adjoin_representation p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_loc_22330 : ∀ {a : ℕ} {z : WittVector p S}, bounded_adjoin_representation p K n x a z → ∀ m : ℕ,
      bounded_adjoin_representation p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have finite_matrix_condition_63 : ∀ {a : ℝ} {y : S}, y ∈ witt_evaluation_submodule p K n x a → ∀ m : ℕ, y ^ m ∈ witt_evaluation_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_loc_13410 _ _ _ _ ih hy
  have h_loc_22830 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, bounded_adjoin_representation p K n x C (f k)) →
      bounded_adjoin_representation p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (bounded_adjoin_representation p K n x C) (fun a b ha hb => (h_arg_4944 C a b ha hb).1) (h_loc_6313 C) hf
  have h_lt_353 : ∀ j < n, u ^ p ^ j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := finite_matrix_condition_63 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_evaluation_submodule p K n x (affine_recursive_degree_bound N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show affine_recursive_degree_bound N c 0 = c from rfl]
      exact h1
    | succ i =>
      have hei_109 : bounded_adjoin_representation p K n x (affine_recursive_degree_bound N c i) (restrict_series_degree θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [restrict_series_degree, WittVector.coeff_mk, hli, ite_true]
          exact mono (by gcongr; exact_mod_cast recursive_degree_bound_mono_1 N c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [restrict_series_degree, WittVector.coeff_mk, hli, ite_false]
          exact Submodule.zero_mem _
      have com_102 : bounded_adjoin_representation p K n x (c + N * affine_recursive_degree_bound N c i : ℕ) (g.eval (restrict_series_degree θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine h_loc_22830 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_loc_17822 (by gcongr) (mulI _ _ _ _ (hg k) (h_loc_22330 hei_109 k))
      have h_loc_11894 := witt_eval_coeff_taylor (j := i + 1) g θ (by omega)
      rw [scaled_root_bound] at h_loc_11894
      simp only [WittVector.zero_coeff] at h_loc_11894
      have hunit : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hcomp : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (restrict_series_degree θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * h_loc_11894.symm - θ.coeff (i + 1) * hunit
      rw [hcomp]
      refine Submodule.neg_mem _ ?_
      have height_bound_prod := h_loc_13410 _ _ _ _ (h_lt_353 (i + 1) hj) (com_102 (i + 1) hj)
      refine mono ?_ height_bound_prod
      have hb : c + (c + N * affine_recursive_degree_bound N c i) ≤ affine_recursive_degree_bound N c (i + 1) := by
        show _ ≤ 2 * c + (N + 1) * affine_recursive_degree_bound N c i
        nlinarith [Nat.zero_le (affine_recursive_degree_bound N c i)]
      calc _ = ((c + (c + N * affine_recursive_degree_bound N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast recursive_degree_bound_mono_1 N c hj.le) (main j hj)

theorem recursive_degree_bound_add_le (N c j : ℕ) : affine_recursive_degree_bound N c j + c ≤ 2 * (N + c + 3) ^ (j + 1) := by
  induction j with
  | zero => show c + c ≤ 2 * (N + c + 3) ^ (0 + 1); rw [zero_add, pow_one]; omega
  | succ j ih =>
    show 2 * c + (N + 1) * affine_recursive_degree_bound N c j + c ≤ 2 * (N + c + 3) ^ (j + 1 + 1)
    rw [pow_succ]
    nlinarith [Nat.zero_le (affine_recursive_degree_bound N c j)]

theorem recursive_degree_bound_mono {G : ℕ → ℕ} (hG : Num_100 G) (N c n : ℕ) : affine_recursive_degree_bound N c n ≤ G (N + c + n + 1) := by
  have h1 := recursive_degree_bound_add_le N c n
  have hbase : N + c + 3 ≤ N + c + n + 1 + 2 := by omega
  have h2 : (N + c + 3) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (n + 1) := Nat.pow_le_pow_left hbase _
  have h3 : 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (N + c + n + 1 + 2) := by
    calc 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) * (N + c + n + 1 + 2) ^ (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (N + c + n + 1 + 2) ^ (n + 2) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := hG.2 (N + c + n + 1)
  omega

theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem iterate_mono_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact (lt_prime_power_window hG _).le

theorem le_jump_of_two_iterate_bounds {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : G (b + 1) ≤ jump_1 G b := by
  have hk : ∀ k, b + k ≤ G^[k] b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; have := lt_prime_power_window hG (G^[k] b); omega
  have h2 : G (b + 1) ≤ G^[2] b := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (lt_prime_power_window hG b)
  exact h2.trans (iterate_mono_of_prime_power_window hG b (by have := hk 99; omega))

end single_lift_condition

open single_lift_condition in
theorem single_lift_of_prime : single_lift_condition := by
  intro G G' blo_104 N c n
  refine ⟨affine_recursive_degree_bound N c n, ?_, ?_⟩
  · calc affine_recursive_degree_bound N c n ≤ G (N + c + n + 1) := recursive_degree_bound_mono blo_104.1 N c n
      _ ≤ jump_1 G (N + c + n) := le_jump_of_two_iterate_bounds blo_104.1 _
      _ ≤ G' (N + c + n) := by simpa using blo_104.2 (N + c + n)
  · intro p _ K _ _ η S _ _ x g θ u hN hg scaled_root_bound hu hθ hu'
    exact witt_polynomial_eval_bound p K η S x g θ u N c n hN hg scaled_root_bound hu hθ hu'

end w_arith.V.EffectiveForm_1.FiniteIndexData
