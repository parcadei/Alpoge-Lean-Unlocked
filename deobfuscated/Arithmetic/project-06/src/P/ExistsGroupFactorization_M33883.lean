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
  simp only [exists_common_integral_basis, exists_group_factorization, optional_place_transition, Int.cast_sub, Int.cast_natCast]

theorem companion_action_prepends_zero {n : ℕ} (x : Fin n → M.W) :
    arithmeticAction_1 M.W (rectangular_polynomial_matrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [binary_map_apply_eq_sum, rectangular_polynomial_matrix]
  · simp [binary_map_apply_eq_sum, rectangular_polynomial_matrix, coeff_X_pow, Fin.val_inj]

theorem trunc_apply_1 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    arithmeticAction_1 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  matrix_action_eq_reindex (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem arithmetic_action_pi_apply {e : ℕ} (j : Fin e) (x : Fin e → M.W) : arithmeticAction_1 M.W (exists_geometric_bound_of_generators K e j) x () = x j :=
  congrFun (matrix_action_eq_reindex (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedSiegelFamilyData M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def valuation_bound_of_derivation_stability (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.exists_glued_residue_data g n ⊓ exists_group_factorization s n N

theorem matrix_index_le_uniform_bound : valuation_bound_of_derivation_stability 𝔟 s g n N ≤ exists_group_factorization s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem mem_glued_residue_succ_iff {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.exists_glued_residue_data g (n + 1)).1 ↔ x ∈ (𝔟.exists_glued_residue_data g n).1 := by
  rw [← companion_action_prepends_zero, ← mem_matrix_preimage_iff, 𝔟.monomial_shift_residue hg]

theorem valuation_submodule_map_mul_var (h : s (N + 1) = ⊥) :
    valuation_bound_of_derivation_stability 𝔟 s g (n + 1) (N + 1) = (valuation_bound_of_derivation_stability 𝔟 s g n N).map (rectangular_polynomial_matrix (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, mem_bot_iff_eq_zero_1] using mem_exp_cover_of_bounds.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(mem_glued_residue_succ_iff 𝔟 hg).1 (e.symm ▸ hy.1), mem_exp_cover_of_bounds.2 fun i => ?_⟩, (companion_action_prepends_zero _).trans e⟩
    rw [← idx]
    exact mem_exp_cover_of_bounds.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [companion_action_prepends_zero]
    refine ⟨(mem_glued_residue_succ_iff 𝔟 hg).2 hx.1, mem_exp_cover_of_bounds.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact mem_exp_cover_of_bounds.1 hx.2 i

theorem valuation_submodule_map_trunc (h : s (N - n) = ⊤) :
    (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = valuation_bound_of_derivation_stability 𝔟 s g n N := by
  have e : exists_group_factorization s (n + 1) N = (exists_group_factorization s n N).exi_108 (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [mem_matrix_preimage_iff, trunc_apply_1 n.le_succ, mem_exp_cover_of_bounds, mem_exp_cover_of_bounds, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, mem_top_evaluation, and_true]
    rfl
  rw [valuation_bound_of_derivation_stability, e, map_inf_comap, 𝔟.map_trunc_residue_data hg n.le_succ, valuation_bound_of_derivation_stability]

theorem rank_derivation_stable_bound (h : s (N + 1) = ⊥) : Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) (N + 1)) = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g n N) := by
  rw [valuation_submodule_map_mul_var 𝔟 s hg h, Fin_101.weight_eq_map_add_inf_ker (rectangular_polynomial_matrix (X ^ 1) n (n + 1)) (valuation_bound_of_derivation_stability 𝔟 s g n N),
    polynomial_matrix_map_bound (by simp) n 1 (by simp), inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]

theorem derivation_bound_add_rank (h : s (N - n) = ⊤) : Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N) = Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g n N) + 𝔟.exi_111 := by
  have ker : Sub.exi_108 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ exists_group_factorization s (n + 1) N := fun x hx => by
    rw [mem_matrix_preimage_iff, trunc_apply_1 n.le_succ, mem_bot_of_empty_variables] at hx
    refine mem_exp_cover_of_bounds.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, mem_top_evaluation]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := Fin_101.weight_eq_map_add_inf_ker (trunc K n (n + 1)) (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N)
  have h₂ := Fin_101.weight_eq_map_add_inf_ker (trunc K n (n + 1)) (𝔟.exists_glued_residue_data g (n + 1))
  rw [valuation_submodule_map_trunc 𝔟 s hg h, valuation_bound_of_derivation_stability, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.map_trunc_residue_data hg n.le_succ, 𝔟.rank_glued_eq_mul hg, 𝔟.rank_glued_eq_mul hg] at h₂
  push_cast at h₂
  rw [valuation_bound_of_derivation_stability]
  linarith

theorem valuation_submodule_succ_rank (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) N) - Fin_101.eta_100 (valuation_bound_of_derivation_stability 𝔟 s g (n + 1) (N + 1)) = 𝔟.exi_111 := by
  rw [rank_derivation_stable_bound 𝔟 s hg h₀, derivation_bound_add_rank 𝔟 s hg h₁, add_sub_cancel_left]

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
