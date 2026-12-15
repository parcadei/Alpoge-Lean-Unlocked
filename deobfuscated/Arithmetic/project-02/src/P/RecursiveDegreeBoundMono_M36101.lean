module
public import P.NumberFieldPolynomialCondition_M04412
public import P.CoeffAddIterateVerschiebung_M67488

@[expose] public section

namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.SeparatingFormFamily Polynomial

private theorem witt_polynomial_eval_bound (N c n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
    (θ : WittVector p S) (u : S) (hN : g.natDegree ≤ N) (hg : ∀ k, bounded_adjoin_representation p K n x c (g.coeff k))
    (scaled_root_bound : g.eval θ = 0) (hu : u * ((derivative g).eval θ).coeff 0 = 1)
    (hθ : bounded_adjoin_representation p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : bounded_adjoin_representation p K n x c (WittVector.teichmuller p u)) :
    bounded_adjoin_representation p K n x (affine_recursive_degree_bound N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_loc_13410, -, int, h_arg_4944, mulI, -⟩ := witt_evaluation_submodule_laws p K n η S x
  have h_loc_17822 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → bounded_adjoin_representation p K n x a z →
      bounded_adjoin_representation p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have h_loc_6313 : ∀ a : ℕ, bounded_adjoin_representation p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_loc_22330 : ∀ {a : ℕ} {z : WittVector p S}, bounded_adjoin_representation p K n x a z → ∀ m : ℕ,
      bounded_adjoin_representation p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih =>
      rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have finite_matrix_condition_63 : ∀ {a : ℝ} {y : S}, y ∈ witt_evaluation_submodule p K n x a → ∀ m : ℕ,
      y ^ m ∈ witt_evaluation_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_loc_13410 _ _ _ _ ih hy
  have h_loc_22830 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, bounded_adjoin_representation p K n x C (f k)) → bounded_adjoin_representation p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (bounded_adjoin_representation p K n x C) (fun a b ha hb => (h_arg_4944 C a b ha hb).1)
      (h_loc_6313 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    convert finite_matrix_condition_63 h1 (p ^ j) using 2
    push_cast; ring
  have main : ∀ j < n,
      θ.coeff j ∈ witt_evaluation_submodule p K n x (affine_recursive_degree_bound N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rwa [WittVector.teichmuller_coeff_zero] at h1
    | succ i =>
      have h_loc_10794 : bounded_adjoin_representation p K n x (affine_recursive_degree_bound N c i) (restrict_series_degree θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [restrict_series_degree, WittVector.coeff_mk, hli, ↓reduceIte]
          exact mono (by gcongr; exact_mod_cast recursive_degree_bound_mono_1 N c (show l ≤ i by omega))
            (ih l hli hl)
        · simp only [restrict_series_degree, WittVector.coeff_mk, hli, ↓reduceIte]
          exact Submodule.zero_mem _
      have exi_115 : bounded_adjoin_representation p K n x (c + N * affine_recursive_degree_bound N c i : ℕ) (g.eval (restrict_series_degree θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine h_loc_22830 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_loc_17822 (by gcongr) (mulI _ _ _ _ (hg k) (h_loc_22330 h_loc_10794 k))
      have local_valuation_transfer_of_variable_family := witt_eval_coeff_taylor (j := i + 1) g θ (by omega)
      rw [scaled_root_bound] at local_valuation_transfer_of_variable_family
      simp only [WittVector.zero_coeff] at local_valuation_transfer_of_variable_family
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_loc_16978 : θ.coeff (i + 1) =
          -(u ^ p ^ (i + 1) * (g.eval (restrict_series_degree θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * local_valuation_transfer_of_variable_family.symm - θ.coeff (i + 1) * hD
      rw [h_loc_16978]
      refine Submodule.neg_mem _ (mono ?_ (h_loc_13410 _ _ _ _ (hu0 (i + 1) hj) (exi_115 (i + 1) hj)))
      have hb : c + (c + N * affine_recursive_degree_bound N c i) ≤ affine_recursive_degree_bound N c (i + 1) := by
        change _ ≤ 2 * c + (N + 1) * affine_recursive_degree_bound N c i
        nlinarith [Nat.zero_le (affine_recursive_degree_bound N c i)]
      calc _ = ((c + (c + N * affine_recursive_degree_bound N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast recursive_degree_bound_mono_1 N c hj.le) (main j hj)

private theorem recursive_degree_bound_le (N c : ℕ) : ∀ j, affine_recursive_degree_bound N c j ≤ (N + 3) ^ j * c
  | 0 => by simp [affine_recursive_degree_bound]
  | j + 1 => by
    have ih := recursive_degree_bound_le N c j
    have h1 : 1 ≤ (N + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    change 2 * c + (N + 1) * affine_recursive_degree_bound N c j ≤ _
    rw [pow_succ]
    nlinarith [Nat.zero_le c, Nat.zero_le ((N + 1) * affine_recursive_degree_bound N c j)]

private theorem recursive_degree_bound_mono (N c n : ℕ) :
    affine_recursive_degree_bound N c n ≤ (N + c + n + 2) ^ (N + c + n + 2) := by
  refine (recursive_degree_bound_le N c n).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc (N + 3) ^ n * c ≤ (N + c + n + 2) ^ n * (N + c + n + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by omega)
    _ = (N + c + n + 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem single_lift_of_prime : single_lift_condition := by
  rintro G G' ⟨⟨-, hG⟩, blo_104⟩ N c n
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    (by omega : b ≤ b + 2).trans ((Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG b))
  refine ⟨affine_recursive_degree_bound N c n, ?_, fun p _ K _ _ η S _ _ x g θ u =>
    witt_polynomial_eval_bound N c n p K η S x g θ u⟩
  set b := N + c + n
  have h1 : 1 ≤ G^[99] b :=
    (Nat.one_le_pow _ _ (by omega)).trans ((hG b).trans
      (Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by omega : 1 ≤ 99) b))
  calc affine_recursive_degree_bound N c n ≤ G b := (recursive_degree_bound_mono N c n).trans (hG b)
    _ = G^[1] b := rfl
    _ ≤ jump_1 G b := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family h1 b
    _ = jump_1^[1] G b := rfl
    _ ≤ G' b := blo_104 b

end w_arith.V.EffectiveForm_1.FiniteIndexData
