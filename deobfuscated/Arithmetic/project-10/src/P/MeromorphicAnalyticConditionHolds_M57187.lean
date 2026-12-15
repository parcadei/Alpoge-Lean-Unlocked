module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

namespace meromorphic_weierstrass_condition_2

theorem finite_nonanalytic_locus_on_compact {u : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hu : ∀ x ∈ K, MeromorphicAt u x) :
    ∃ t : Finset ℂ, (∀ x ∈ t, x ∈ K) ∧ ∀ x ∈ K, ¬ AnalyticAt ℂ u x → x ∈ t := by
  obtain ⟨t, backward_orbit_weight_2, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ {y | y ≠ x → AnalyticAt ℂ u y})
    (fun x hx ↦ by
      have h := (hu x hx).eventually_analyticAt
      rw [eventually_nhdsWithin_iff] at h
      exact h)
  refine ⟨t, backward_orbit_weight_2, fun x hx hna ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  by_contra hxt
  exact hna (hxy fun h ↦ hxt (h ▸ hy))

end meromorphic_weierstrass_condition_2

open meromorphic_weierstrass_condition_2

theorem meromorphic_analytic_condition_holds : meromorphic_weierstrass_condition_2 := by
  classical
  intro u r hu hu0 hr
  obtain ⟨t, backward_orbit_weight_2, ht⟩ := finite_nonanalytic_locus_on_compact (isCompact_closedBall (0 : ℂ) r)
    (fun x hx ↦ hu x (Metric.closedBall_subset_ball hr hx))
  set T := t.filter fun x ↦ ¬ AnalyticAt ℂ u x with hT
  have h_ne_zero_192 : ∀ s ∈ T, s ≠ 0 := by
    intro s hs h
    rw [hT, Finset.mem_filter] at hs
    exact hs.2 (h ▸ hu0)
  have h_exists_79 : ∀ s ∈ T, ∃ n : ℕ, AnalyticAt ℂ (fun z ↦ (z - s) ^ n • u z) s := by
    intro s hs
    rw [hT, Finset.mem_filter] at hs
    exact hu s (Metric.closedBall_subset_ball hr (backward_orbit_weight_2 s hs.1))
  choose! n hn using h_exists_79
  let B : Polynomial ℂ := ∏ s ∈ T, (1 - Polynomial.C s⁻¹ * Polynomial.X) ^ n s
  have hB : ∀ q : ℂ, B.eval q = ∏ s ∈ T, (1 - s⁻¹ * q) ^ n s := by
    intro q
    simp [B, Polynomial.eval_prod]
  refine ⟨B, fun q ↦ (∏ s ∈ T, (1 - s⁻¹ * q) ^ n s) * u q, by simp [hB], ?_,
    fun q _ _ ↦ by rw [hB]⟩
  intro p hp
  by_cases hpa : AnalyticAt ℂ u p
  · fun_prop
  have hpT : p ∈ T := by
    rw [hT, Finset.mem_filter]
    exact ⟨ht p hp hpa, hpa⟩
  have hp0 := h_ne_zero_192 p hpT
  have key : ∀ q : ℂ, 1 - p⁻¹ * q = -p⁻¹ * (q - p) := by
    intro q
    rw [mul_sub, neg_mul, neg_mul, inv_mul_cancel₀ hp0]
    ring
  have hsplit : (fun q ↦ (∏ s ∈ T, (1 - s⁻¹ * q) ^ n s) * u q) = fun q ↦
      (-p⁻¹) ^ n p * ((q - p) ^ n p • u q) * ∏ s ∈ T.erase p, (1 - s⁻¹ * q) ^ n s := by
    funext q
    rw [← Finset.mul_prod_erase T _ hpT, key, mul_pow, smul_eq_mul]
    ring
  rw [hsplit]
  have h1 := hn p hpT
  fun_prop

end Corollaries_1
