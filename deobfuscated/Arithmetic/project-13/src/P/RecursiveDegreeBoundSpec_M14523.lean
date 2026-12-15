import P.WittCoordinateLift_M74841
import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488
import P.EtaleSolutionCombinedBound_M98778
import P.WittEvaluationSubmoduleLaws_M84070

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc.Sized_1
open Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.SeparatingFormFamily

def polynomial_complexity_relation (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, bounded_adjoin_representation p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    bounded_adjoin_representation p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        bounded_adjoin_representation p K n x c (WittVector.teichmuller p u) →
    bounded_adjoin_representation p K n x c' θ

theorem recursive_degree_bound_spec_1 (hs : polynomial_elimination_condition_70) (G c n : ℕ) : polynomial_complexity_relation G c n (affine_recursive_degree_bound G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg scaled_root_bound hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_loc_13410, -, int, h_arg_4944, mulI, -⟩ := hs p K n η S x
  have h_loc_17822 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → bounded_adjoin_representation p K n x a z →
      bounded_adjoin_representation p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_loc_6313 : ∀ a : ℕ, bounded_adjoin_representation p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_loc_22330 : ∀ {a : ℕ} {z : WittVector p S}, bounded_adjoin_representation p K n x a z → ∀ m : ℕ,
      bounded_adjoin_representation p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have finite_matrix_condition_63 : ∀ {a : ℝ} {y : S}, y ∈ witt_evaluation_submodule p K n x a → ∀ m : ℕ,
      y ^ m ∈ witt_evaluation_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_loc_13410 _ _ _ _ ih hy
  have h_loc_22830 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, bounded_adjoin_representation p K n x C (f k)) →
      bounded_adjoin_representation p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (bounded_adjoin_representation p K n x C) (fun a b ha hb => (h_arg_4944 C a b ha hb).1)
        (h_loc_6313 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_evaluation_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := finite_matrix_condition_63 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_evaluation_submodule p K n x
      (affine_recursive_degree_bound G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show affine_recursive_degree_bound G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_loc_10794 : bounded_adjoin_representation p K n x (affine_recursive_degree_bound G c i) (restrict_series_degree θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [restrict_series_degree, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast recursive_degree_bound_mono_1 G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [restrict_series_degree, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have exi_115 : bounded_adjoin_representation p K n x (c + G * affine_recursive_degree_bound G c i : ℕ) (g.eval (restrict_series_degree θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_loc_22830 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_loc_17822 (by gcongr) (mulI _ _ _ _ (hg k) (h_loc_22330 h_loc_10794 k))
      have local_valuation_transfer_of_variable_family := witt_eval_coeff_taylor (j := i + 1) g θ (by omega)
      rw [scaled_root_bound] at local_valuation_transfer_of_variable_family
      simp only [WittVector.zero_coeff] at local_valuation_transfer_of_variable_family
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_loc_16978 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (restrict_series_degree θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * local_valuation_transfer_of_variable_family.symm - θ.coeff (i + 1) * hD
      rw [h_loc_16978]
      refine Submodule.neg_mem _ ?_
      have hm := h_loc_13410 _ _ _ _ (hu0 (i + 1) hj) (exi_115 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * affine_recursive_degree_bound G c i) ≤ affine_recursive_degree_bound G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * affine_recursive_degree_bound G c i
        nlinarith [Nat.zero_le (affine_recursive_degree_bound G c i)]
      calc _ = ((c + (c + G * affine_recursive_degree_bound G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast recursive_degree_bound_mono_1 G c hj.le) (main j hj)

end w_arith.exists_symplectic_action_with_shift.Loc.Sized_1
