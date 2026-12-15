module
public import P.PolynomialPairEval_M35514

@[expose] public section

namespace Corollaries_1.IntegralPolynomialModules

open Module Polynomial

private noncomputable def polynomial_pair_eval_linear_map {K : Type} [Field K] {M : ℕ} (n : ℕ)
    (homogeneous_system_of_integral_extension : Fin M → K × K) :
    (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] Fin M → K :=
  LinearMap.pi fun i ↦
    (homogeneous_system_of_integral_extension i).1 • (leval (homogeneous_system_of_integral_extension i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
      leval (homogeneous_system_of_integral_extension i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.snd K _ _

private lemma pair_eval_map_apply {K : Type} [Field K] {M : ℕ} (n : ℕ) (homogeneous_system_of_integral_extension : Fin M → K × K)
    (AB : degreeLT K (n + 1) × degreeLT K (n + 1)) (i : Fin M) :
    polynomial_pair_eval_linear_map n homogeneous_system_of_integral_extension AB i = polynomial_pair_eval_1 AB.1 AB.2 (homogeneous_system_of_integral_extension i).1 (homogeneous_system_of_integral_extension i).2 := by
  simp [polynomial_pair_eval_linear_map, polynomial_pair_eval_1, leval]

private lemma nat_degree_le_of_mem_degree_lt {K : Type} [Field K] {n : ℕ} {A : K[X]}
    (hA : A ∈ degreeLT K (n + 1)) : A.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hA
  exact natDegree_le_of_degree_le hA

theorem polynomial_pair_condition : dedekind_estimate_condition_1 := by
  intro K _ M n homogeneous_system_of_integral_extension hM
  have hdim : finrank K (Fin M → K) <
      finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [finrank_fin_fun, finrank_eq_card_basis (degreeLT.basisProd K (n + 1) (n + 1)),
      Fintype.card_fin]
    lia
  obtain ⟨⟨A, B⟩, exists_det_difference_representation, eva_108⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((polynomial_pair_eval_linear_map n homogeneous_system_of_integral_extension).ker_ne_bot_of_finrank_lt hdim)
  refine ⟨A, B, ?_, nat_degree_le_of_mem_degree_lt A.2,
    nat_degree_le_of_mem_degree_lt B.2, fun i ↦ ?_⟩
  · by_contra! h
    exact eva_108 (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rw [← pair_eval_map_apply n homogeneous_system_of_integral_extension (A, B) i, LinearMap.mem_ker.1 exists_det_difference_representation, Pi.zero_apply]

end Corollaries_1.IntegralPolynomialModules
