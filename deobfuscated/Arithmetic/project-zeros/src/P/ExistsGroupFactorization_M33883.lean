module
public import P.ExistsIdempotentOfPrimeComponents_M47215

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def exists_group_factorization (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := deriv_eq_sum_of_weighted_sum fun i : Fin n => s (N - i)

theorem mem_exp_cover_of_bounds {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (exists_group_factorization s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).bounded_aeval_of_common_denominator := mem_coordinate_product_iff _ x

theorem factorization_bound_mono_1 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    exists_group_factorization s n N ≤ exists_group_factorization s' n N' := submodule_family_sum_mono fun i => h i

theorem group_factorization_succ_le {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : exists_group_factorization s n (N + 1) ≤ exists_group_factorization s n N :=
  factorization_bound_mono_1 fun _ => hs (by omega)

theorem integral_basis_eq_factorization (z : M.F) (R : ℕ) : exists_common_integral_basis z R = exists_group_factorization (optional_place_transition z) (2 * R) R := by
  simp [exists_common_integral_basis, exists_group_factorization, optional_place_transition]

theorem companion_action_prepends_zero {n : ℕ} (x : Fin n → M.W) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [binary_map_apply_eq_sum, rectangular_polynomial_matrix, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem trunc_apply_1 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    arithmeticAction_1 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem arithmetic_action_pi_apply {e : ℕ} (j : Fin e) (x : Fin e → M.W) : arithmeticAction_1 M.W (exists_geometric_bound_of_generators K e j) x () = x j := by
  simp [binary_map_apply_eq_sum, exists_geometric_bound_of_generators, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedSiegelFamilyData M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def valuation_bound_of_derivation_stability (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.exists_glued_residue_data g n ⊓ exists_group_factorization s n N

theorem matrix_index_le_uniform_bound : valuation_bound_of_derivation_stability 𝔟 s g n N ≤ exists_group_factorization s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem mem_glued_residue_succ_iff {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.exists_glued_residue_data g (n + 1)).1 ↔ x ∈ (𝔟.exists_glued_residue_data g n).1 := by
  rw [← 𝔟.monomial_shift_residue hg n 1, mem_matrix_preimage_iff, companion_action_prepends_zero]

theorem valuation_submodule_map_mul_var (h : s (N + 1) = ⊥) :
    valuation_bound_of_derivation_stability 𝔟 s g (n + 1) (N + 1) = (valuation_bound_of_derivation_stability 𝔟 s g n N).map (rectangular_polynomial_matrix (X ^ 1) n (n + 1)) := by
  refine ext_apply_of_mem fun y => ?_
  simp only [valuation_bound_of_derivation_stability, variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_exp_cover_of_bounds, companion_action_prepends_zero]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (mem_bot_of_empty_variables.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(mem_glued_residue_succ_iff 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(mem_glued_residue_succ_iff 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

theorem valuation_submodule_map_trunc (h : s (N - n) = ⊤) :
    (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = valuation_bound_of_derivation_stability 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine ext_apply_of_mem fun y => ?_
  rw [variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [valuation_bound_of_derivation_stability, mem_inf_iff_1, mem_exp_cover_of_bounds] at hx ⊢
    rw [← 𝔟.map_trunc_residue_data hg ht, variable_pow_eq_sum_iff_map]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [trunc_apply_1 ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [valuation_bound_of_derivation_stability, mem_inf_iff_1, mem_exp_cover_of_bounds, ← 𝔟.map_trunc_residue_data hg ht, variable_pow_eq_sum_iff_map] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, mem_inf_iff_1.2 ⟨hx, mem_exp_cover_of_bounds.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [trunc_apply_1 ht] at this

theorem rank_derivation_stable_bound (h : s (N + 1) = ⊥) : Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) (N + 1)) = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g n N) :=
  by
  have hk : exi_108 (rectangular_polynomial_matrix (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine ext_apply_of_mem fun x => ?_
    simp only [mem_matrix_preimage_iff, mem_bot_of_empty_variables, companion_action_prepends_zero]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [valuation_submodule_map_mul_var 𝔟 s hg h, Fin_101.weight_eq_map_add_inf_ker (rectangular_polynomial_matrix (X ^ 1) n (n + 1)) (valuation_bound_of_derivation_stability 𝔟 s g n N), hk, inf_bot_eq,
    Fin_101.bottom_weight_eq_zero, add_zero]

theorem derivation_bound_add_rank (h : s (N - n) = ⊤) : Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N) = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g n N) + 𝔟.exi_111 :=
  by
  have ht := Nat.le_succ n
  have hw : exi_108 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ exists_group_factorization s (n + 1) N := by
    intro x hx
    rw [mem_matrix_preimage_iff, mem_bot_of_empty_variables, trunc_apply_1 ht] at hx
    refine mem_exp_cover_of_bounds.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := Fin_101.weight_eq_map_add_inf_ker (trunc K n (n + 1)) (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N)
  have spe_100 := Fin_101.weight_eq_map_add_inf_ker (trunc K n (n + 1)) (𝔟.exists_glued_residue_data g (n + 1))
  rw [valuation_submodule_map_trunc 𝔟 s hg h] at e2
  rw [𝔟.map_trunc_residue_data hg ht, 𝔟.rank_glued_eq_mul hg, 𝔟.rank_glued_eq_mul hg] at spe_100
  simp only [valuation_bound_of_derivation_stability, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at spe_100
  linarith

theorem valuation_submodule_succ_rank (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N) - Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) (N + 1)) = 𝔟.exi_111 := by
  rw [rank_derivation_stable_bound 𝔟 s hg h₀, derivation_bound_add_rank 𝔟 s hg h₁]
  ring

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
