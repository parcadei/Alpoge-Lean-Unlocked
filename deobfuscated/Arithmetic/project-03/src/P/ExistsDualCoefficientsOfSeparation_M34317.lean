module
public import P.TransformMonomial_M19797

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition

open MvPolynomial

theorem exists_dual_coefficients_of_separation {g n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ)
    (hsep : ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 → P.totalDegree ≤ n → ∃ c, h c P ≠ 0)
    (ν : Fin g →₀ ℕ) :
    ∃ β : κ → ℂ, ∀ ν' : Fin g →₀ ℕ, (ν'.sum fun _ e => e) ≤ n →
      ∑ c, β c * h c (monomial ν' 1) = if ν' = ν then 1 else 0 := by
  classical
  let V := restrictTotalDegree (Fin g) ℂ n
  let Φ : V →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun c => (h c).comp V.subtype
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    by_contra eva_108
    obtain ⟨c, hc⟩ := hsep P.val (fun h0 => eva_108 (Subtype.ext h0)) ((mem_restrictTotalDegree _ _ _).mp P.prop)
    exact hc (congrFun hP c)
  obtain ⟨f, hf⟩ := LinearMap.dualMap_surjective_of_injective hΦ ((lcoeff ℂ ν).comp V.subtype)
  refine ⟨fun c => f fun j => if c = j then 1 else 0, fun ν' hν' => ?_⟩
  have hm : monomial ν' (1 : ℂ) ∈ V := by
    rw [mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero]
    exact hν'
  have h1 := LinearMap.congr_fun hf ⟨_, hm⟩
  rw [LinearMap.dualMap_apply] at h1
  have h2 : (∑ c, (f fun j => if c = j then 1 else 0) * h c (monomial ν' 1)) = f (Φ ⟨_, hm⟩) := by
    rw [LinearMap.pi_apply_eq_sum_univ f (Φ ⟨_, hm⟩)]
    exact Finset.sum_congr rfl fun c _ => by simp [Φ, mul_comm]
  rw [h2, h1]
  simp [coeff_monomial]

theorem polynomial_interpolation_property : nonvanishing_on_product_of_separating_family := by
  intro g s n κ _ _ h hsep Q hQ h_loc_7783
  classical
  by_contra szp_100
  push Not at szp_100
  choose β hβ using exists_dual_coefficients_of_separation h hsep
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp hQ
  have h_loc_11788 : ∀ μ' ∈ Q.support, ∀ b, ((row_exponent μ' b).sum fun _ e => e) ≤ n := by
    intro μ' hμ' b
    refine le_trans ?_ ((le_totalDegree hμ').trans h_loc_7783)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [row_exponent, Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.single_le_sum (f := fun b' => ∑ j, μ' (b', j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have hT : ∀ c, tensor_evaluation_functional h c Q =
      ∑ μ' ∈ Q.support, Q.coeff μ' * ∏ b, h (c b) (monomial (row_exponent μ' b) 1) := by
    intro c
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ' _ => transform_monomial h c μ' _
  have h_loc_5629 : ∀ μ' ∈ Q.support, ∑ c : Fin s → κ, (∏ b, β (row_exponent μ b) (c b)) *
      (Q.coeff μ' * ∏ b, h (c b) (monomial (row_exponent μ' b) 1)) =
        Q.coeff μ' * ∏ b, (if row_exponent μ' b = row_exponent μ b then 1 else 0) := by
    intro μ' hμ'
    have e : ∀ c : Fin s → κ, (∏ b, β (row_exponent μ b) (c b)) *
        (Q.coeff μ' * ∏ b, h (c b) (monomial (row_exponent μ' b) 1)) =
          Q.coeff μ' * ∏ b, (β (row_exponent μ b) (c b) * h (c b) (monomial (row_exponent μ' b) 1)) :=
      fun c => by rw [Finset.prod_mul_distrib]; ring
    simp_rw [e]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun b c' => β (row_exponent μ b) c' *
      h c' (monomial (row_exponent μ' b) 1))]
    congr 1
    exact Finset.prod_congr rfl fun b _ => hβ _ _ (h_loc_11788 μ' hμ' b)
  have hb : ∀ μ', (∏ b, if row_exponent μ' b = row_exponent μ b then (1 : ℂ) else 0) =
      if μ' = μ then 1 else 0 := by
    intro μ'
    by_cases hμ' : μ' = μ
    · subst hμ'
      simp
    · rw [ite_eq_right hμ']
      have : ∃ b, row_exponent μ' b ≠ row_exponent μ b := by
        by_contra eva_108
        push Not at eva_108
        apply hμ'
        ext ⟨b, j⟩
        have := DFunLike.congr_fun (eva_108 b) j
        simpa [row_exponent] using this
      obtain ⟨b, hb'⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb')
  have hS : ∑ c : Fin s → κ, (∏ b, β (row_exponent μ b) (c b)) * tensor_evaluation_functional h c Q = Q.coeff μ := by
    simp_rw [hT, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl h_loc_5629]
    simp_rw [hb, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mem_support_iff.mpr hμ]
  apply hμ
  rw [← hS]
  exact Finset.sum_eq_zero fun c _ => by rw [szp_100 c, mul_zero]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition
