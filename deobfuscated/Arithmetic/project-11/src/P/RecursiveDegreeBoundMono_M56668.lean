import P.CoeffAddIterateVerschiebung_M91338
import P.WittSizeBoundZero_M26894

section

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial ExplicitBounds_1.witt_vector_ring

def affine_recursive_degree_bound (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * affine_recursive_degree_bound G c j

theorem recursive_degree_bound_mono_1 (G c : ℕ) : Monotone (affine_recursive_degree_bound G c) :=
  monotone_nat_of_le_succ fun j => by simp only [affine_recursive_degree_bound]; nlinarith

def prime_polynomial_degree_condition_1 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, witt_vector_size_bound p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    witt_vector_size_bound p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    witt_vector_size_bound p K n x c (WittVector.teichmuller p u) → witt_vector_size_bound p K n x c' θ

theorem recursive_degree_bound_spec (G c n : ℕ) : prime_polynomial_degree_condition_1 G c n (affine_recursive_degree_bound G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg scaled_root_bound hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ affine_recursive_degree_bound G c j := by
    exact_mod_cast recursive_degree_bound_mono_1 G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (restrict_series_degree θ j).coeff i = θ.coeff i := by simp [restrict_series_degree, h]
  have has_independent_restrictions {i j : ℕ} (h : j ≤ i) : (restrict_series_degree θ j).coeff i = 0 := by
    simp [restrict_series_degree, Nat.not_lt.2 h]
  have key (j : ℕ) : witt_vector_size_bound p K n x (affine_recursive_degree_bound G c j) (restrict_series_degree θ (j + 1)) := by
    induction j with
    | zero =>
      have h : restrict_series_degree θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [restrict_series_degree, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact witt_evaluation_submodule_mono p K n x
          (by gcongr; exact_mod_cast recursive_degree_bound_mono_1 G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have local_valuation_transfer_of_variable_family := witt_eval_coeff_taylor (j := j + 1) g θ (by omega)
        rw [scaled_root_bound, WittVector.zero_coeff] at local_valuation_transfer_of_variable_family
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have h_loc_16978 : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (restrict_series_degree θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * local_valuation_transfer_of_variable_family.symm - θ.coeff (j + 1) * hD
        have h_loc_23147 := pow_mem_witt_evaluation_submodule_1 (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at h_loc_23147
        have exi_115 := witt_vector_size_bound.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [h_loc_16978]
        refine Submodule.neg_mem _ (witt_evaluation_submodule_mono p K n x ?_ (mul_mem_witt_evaluation_submodule h_loc_23147 exi_115))
        calc _ = ((c + (G + 1) * affine_recursive_degree_bound G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [affine_recursive_degree_bound]; omega
      · rw [has_independent_restrictions (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem prime_field_polynomial_estimate_1 : polynomial_congruence_condition_3 :=
  fun G c n => ⟨affine_recursive_degree_bound G c n, recursive_degree_bound_spec G c n⟩

end ExplicitBounds_1.PolynomialAlgebra_2
