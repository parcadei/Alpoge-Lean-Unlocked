module
public import P.TwoCubic_M22568

public section

namespace Corollaries_1

open PeriodPair Filter Topology Finset
open scoped Nat

private lemma weierstrass_p_split_pole (L : PeriodPair) (z : ℂ) :
    L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  have h := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  rw [h]
  simp

private lemma deriv_weierstrass_p_split_pole (L : PeriodPair) (z : ℂ) :
    L.derivWeierstrassP z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h := L.derivWeierstrassPExcept_sub (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  exact h.symm

private lemma eventually_zero_of_punctured_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0) : ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h' | h'
  · exact h'
  · obtain ⟨z, hz, hz'⟩ := (h.and h').exists
    exact absurd hz hz'

private lemma regular_part_differential_equation (L : PeriodPair) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 2 * (deriv (deriv (L.weierstrassPExcept 0)) z -
      6 * L.weierstrassPExcept 0 z ^ 2 + L.g₂ / 2) - 12 * L.weierstrassPExcept 0 z = 0 := by
  set g := L.weierstrassPExcept 0 with hg
  have hU : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hA : AnalyticOnNhd ℂ g ((L.lattice : Set ℂ) \ {0})ᶜ := L.analyticOnNhd_weierstrassPExcept 0
  have hA1 := hA.deriv
  have hA2 := hA1.deriv
  have exi_115 : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ g z ∧ AnalyticAt ℂ (deriv g) z ∧
      AnalyticAt ℂ (deriv (deriv g)) z ∧ deriv g z = L.derivWeierstrassPExcept 0 z ∧
      z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := by
    filter_upwards [hU] with z hz
    exact ⟨hA z hz, hA1 z hz, hA2 z hz,
      L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz, hz⟩
  obtain ⟨hg0, hg10, h_le_3357, -, -⟩ := Filter.Eventually.self_of_nhds exi_115
  set Q : ℂ → ℂ := fun z ↦ (z ^ 3 * deriv g z - 2) ^ 2 - 4 * (z ^ 2 * g z + 1) ^ 3 +
    L.g₂ * (z ^ 6 * g z + z ^ 4) + L.g₃ * z ^ 6 with h_loc_22225
  have h_ne_zero_368 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Q z = 0 := by
    filter_upwards [nhdsWithin_le_nhds exi_115, self_mem_nhdsWithin] with z hz h_loc_8439
    obtain ⟨-, -, -, hd, h_loc_11508⟩ := hz
    have h_loc_8973 : z ≠ 0 := h_loc_8439
    have h_mem_2075 : z ∉ L.lattice := fun h ↦ h_loc_11508 ⟨h, h_loc_8973⟩
    have key := L.derivWeierstrassP_sq z h_mem_2075
    rw [weierstrass_p_split_pole, deriv_weierstrass_p_split_pole, ← hd] at key
    simp only [h_loc_22225]
    field_simp at key
    linear_combination key
  have h_analytic_14 : AnalyticAt ℂ Q 0 := by
    simp only [h_loc_22225]
    fun_prop
  have hQ := eventually_zero_of_punctured_zero h_analytic_14 h_ne_zero_368
  have h_loc_7783 : ∀ᶠ z in 𝓝 (0 : ℂ), 2 * (z ^ 3 * deriv g z - 2) *
      (3 * z ^ 2 * deriv g z + z ^ 3 * deriv (deriv g) z) -
      12 * (z ^ 2 * g z + 1) ^ 2 * (2 * z * g z + z ^ 2 * deriv g z) +
      L.g₂ * (6 * z ^ 5 * g z + z ^ 6 * deriv g z + 4 * z ^ 3) + 6 * L.g₃ * z ^ 5 = 0 := by
    filter_upwards [exi_115, hQ.eventually_nhds] with z hz h_loc_12673
    obtain ⟨ha, harnack_imaginary_part, -, -, -⟩ := hz
    have h0 := ha.differentiableAt.hasDerivAt
    have h1 := harnack_imaginary_part.differentiableAt.hasDerivAt
    have hd : HasDerivAt Q _ z :=
      (((((hasDerivAt_pow 3 z).mul h1).sub_const 2).pow 2).sub
        (((((hasDerivAt_pow 2 z).mul h0).add_const 1).pow 3).const_mul 4)).add
        ((((hasDerivAt_pow 6 z).mul h0).add (hasDerivAt_pow 4 z)).const_mul L.g₂) |>.add
        ((hasDerivAt_pow 6 z).const_mul L.g₃)
    have h2 : deriv Q z = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (h_loc_12673 : Q =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ))]
      simp
    rw [hd.deriv] at h2
    simp only [Pi.mul_apply] at h2
    push_cast at h2
    linear_combination h2
  have eva_108 : ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 3 * deriv g z - 2 ≠ 0 := by
    have hc : ContinuousAt (fun z ↦ z ^ 3 * deriv g z - 2) 0 := by fun_prop
    exact hc.eventually_ne (by simp)
  refine eventually_zero_of_punctured_zero (by fun_prop) ?_
  filter_upwards [nhdsWithin_le_nhds hQ, nhdsWithin_le_nhds h_loc_7783, nhdsWithin_le_nhds eva_108,
    self_mem_nhdsWithin] with z hq h_loc_3709 hn h_loc_8439
  have h_loc_8973 : z ≠ 0 := h_loc_8439
  have hq' : Q z = 0 := hq
  simp only [h_loc_22225] at hq'
  have height_bound_prod : (2 * z ^ 2 * (z ^ 3 * deriv g z - 2)) * (z ^ 2 * (deriv (deriv g) z -
      6 * g z ^ 2 + L.g₂ / 2) - 12 * g z) = 0 := by
    linear_combination z * h_loc_3709 - 6 * hq'
  exact (mul_eq_zero.mp height_bound_prod).resolve_left (by simp [h_loc_8973, hn])

private noncomputable def indexed_period (L : PeriodPair) (i : ℕ) : ℂ :=
  if i = 0 then 0 else (i + 1) * L.G (i + 2)

private lemma weierstrass_regular_derivative_zero (L : PeriodPair) (i : ℕ) :
    iteratedDeriv i (L.weierstrassPExcept 0) 0 = i ! * indexed_period L i := by
  rw [L.iteratedDeriv_weierstrassPExcept_self 0]
  rcases i with _ | i
  · simp [indexed_period]
  · simp [indexed_period, Nat.factorial_succ]
    ring

private lemma iterated_deriv_square_mul_at_zero (K : ℂ → ℂ) (k : ℕ) (hK : ContDiffAt ℂ (k + 2) K 0) :
    iteratedDeriv (k + 2) (fun z ↦ z ^ 2 * K z) 0 =
      (k + 2) * (k + 1) * iteratedDeriv k K 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hK, Finset.sum_eq_single 2]
  · rw [iteratedDeriv_fun_pow_zero, Nat.cast_choose_two, Nat.add_sub_cancel]
    simp only [↓reduceIte]
    push_cast
    ring
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · intro h
    simp at h

private lemma iterated_deriv_square_convolution (f : ℂ → ℂ) (a : ℕ → ℂ) (k : ℕ) (hf : ContDiffAt ℂ k f 0)
    (ha : ∀ i, iteratedDeriv i f 0 = i ! * a i) :
    iteratedDeriv k (fun z ↦ f z ^ 2) 0 = k ! * ∑ i ∈ range (k + 1), a i * a (k - i) := by
  simp_rw [sq]
  rw [iteratedDeriv_fun_mul hf hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ha, ha, ← Nat.choose_mul_factorial_mul_factorial hik]
  push_cast
  ring

private lemma sum_eq_even_sum_of_odd_vanish (f : ℕ → ℂ) (hf : ∀ i, Odd i → f i = 0) (N : ℕ) :
    ∑ i ∈ range (2 * N + 1), f i = ∑ j ∈ range (N + 1), f (2 * j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hf _ (odd_two_mul_add_one N), sum_range_succ (n := N + 1)]
    simp only [add_zero]
    congr 2

private lemma eisenstein_convolution_reindex (L : PeriodPair) (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ range (2 * N + 1), indexed_period L i * indexed_period L (2 * N - i) =
      ∑ m ∈ Icc 2 N, ((2 * m - 1) * L.G (2 * m)) *
        ((2 * ((N + 2 - m : ℕ) : ℂ) - 1) * L.G (2 * (N + 2 - m))) := by
  rw [sum_eq_even_sum_of_odd_vanish]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [indexed_period, mul_zero, ite_true, zero_mul, add_zero, Nat.sub_self]
    rw [show M + 1 + 1 - 2 = M by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hj)
    rw [show 2 * (j + t + 1 + 1) - 2 * (j + 1) = 2 * t + 2 by omega,
      show j + t + 1 + 1 + 2 - (2 + j) = t + 2 by omega]
    simp only [show 2 * (j + 1) ≠ 0 by omega, show 2 * t + 2 ≠ 0 by omega, ite_false]
    push_cast
    ring_nf
  · intro i hi
    have mul_vec_mem_kernel : i ≠ 0 := by rintro rfl; simp at hi
    have hodd : Odd (i + 2) := hi.add_even even_two
    simp [indexed_period, mul_vec_mem_kernel, L.G_eq_zero_of_odd _ hodd]

theorem finite_set_condition_holds_3 : sharp_szpiro_conjecture_2 := by
  intro L n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
  set g := L.weierstrassPExcept 0 with hg
  have hg0 : AnalyticAt ℂ g 0 := L.analyticAt_weierstrassPExcept 0
  have hU : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := L.compl_lattice_sdiff_singleton_mem_nhds 0
  have hA : AnalyticOnNhd ℂ g ((L.lattice : Set ℂ) \ {0})ᶜ := L.analyticOnNhd_weierstrassPExcept 0
  have hg1 : AnalyticAt ℂ (deriv g) 0 := hA.deriv 0 (mem_of_mem_nhds hU)
  have hg2 : AnalyticAt ℂ (deriv (deriv g)) 0 := hA.deriv.deriv 0 (mem_of_mem_nhds hU)
  have hH := Filter.EventuallyEq.iteratedDeriv_eq (2 * (p + 2) + 2) (regular_part_differential_equation L :
    (fun z ↦ z ^ 2 * (deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2) - 12 * g z) =ᶠ[𝓝 0]
      fun _ ↦ (0 : ℂ))
  have hK : AnalyticAt ℂ (fun z ↦ deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2) 0 := by fun_prop
  have hK1 : AnalyticAt ℂ (fun z ↦ z ^ 2 * (deriv (deriv g) z - 6 * g z ^ 2 + L.g₂ / 2)) 0 := by
    fun_prop
  have hK2 : AnalyticAt ℂ (fun z ↦ 12 * g z) 0 := by fun_prop
  have h_loc_1336 : AnalyticAt ℂ (fun z ↦ deriv (deriv g) z - 6 * g z ^ 2) 0 := by fun_prop
  have polynomial_extension : AnalyticAt ℂ (fun z ↦ g z ^ 2) 0 := by fun_prop
  have h_loc_11136 : AnalyticAt ℂ (fun z ↦ 6 * g z ^ 2) 0 := by fun_prop
  have h_diff_20 : iteratedDeriv (2 * (p + 2)) (deriv (deriv g)) 0 =
      iteratedDeriv (2 * (p + 2) + 1 + 1) g 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
  rw [iteratedDeriv_const, iteratedDeriv_fun_sub hK1.contDiffAt hK2.contDiffAt,
    iterated_deriv_square_mul_at_zero _ _ hK.contDiffAt, iteratedDeriv_const_mul _ hg0.contDiffAt,
    iteratedDeriv_fun_add h_loc_1336.contDiffAt contDiffAt_const,
    iteratedDeriv_fun_sub hg2.contDiffAt h_loc_11136.contDiffAt,
    iteratedDeriv_const_mul _ polynomial_extension.contDiffAt, iteratedDeriv_const, h_diff_20,
    iterated_deriv_square_convolution g (indexed_period L) _ hg0.contDiffAt
      (weierstrass_regular_derivative_zero L),
    weierstrass_regular_derivative_zero, eisenstein_convolution_reindex L (p + 2) (by omega)] at hH
  simp only [indexed_period, show 2 * (p + 2) + 1 + 1 ≠ 0 by omega,
    show 2 * (p + 2) ≠ 0 by omega, ite_false, add_zero] at hH
  rw [show p + 2 + 2 = p + 4 by omega, show 2 * (p + 2) + 1 + 1 + 2 = 2 * (p + 4) by omega,
    show 2 * (p + 2) + 2 = 2 * (p + 2) + 1 + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ] at hH
  rw [show p + 4 - 2 = p + 2 by omega]
  have hF : ((2 * (p + 2))! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hC : (2 * ((2 * (p + 2))! : ℂ) * (2 * p + 6) * (2 * p + 5)) ≠ 0 := by
    have abv_100 : (2 * p + 6 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * p + 6 ≠ 0 by omega)
    have h5 : (2 * p + 5 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * p + 5 ≠ 0 by omega)
    simp [hF, abv_100, h5]
  apply mul_left_cancel₀ hC
  push_cast at hH ⊢
  linear_combination hH

end Corollaries_1
