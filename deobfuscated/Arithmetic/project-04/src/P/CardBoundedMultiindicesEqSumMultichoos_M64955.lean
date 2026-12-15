import P.DirectionalValuationData_M17190

noncomputable section

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.MvPolynomialMapContinuity
open Hyperbolic_1 (Space_1)

def bounded_multiindices_2 (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range N).biUnion fun t => Finset.univ.finsuppAntidiag t

theorem mem_bounded_multiindices_iff_1 {d N : ℕ} (α : Fin d →₀ ℕ) : α ∈ bounded_multiindices_2 d N ↔ ∑ i, α i < N := by
  simp [bounded_multiindices_2, Finset.mem_finsuppAntidiag]

theorem card_bounded_multiindices_eq_sum_multichoose (d N : ℕ) :
    (bounded_multiindices_2 d N).card = ∑ t ∈ Finset.range N, d.multichoose t := by
  unfold bounded_multiindices_2
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
  · intro t _ t' _ htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h h'
    rw [Finset.mem_finsuppAntidiag] at h h'
    exact htt' (h.1.symm.trans h'.1)

theorem pow_le_factorial_mul_card (d N : ℕ) (hd : 0 < d) :
    N ^ d ≤ d.factorial * (bounded_multiindices_2 d N).card := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rcases N with _ | M
  · simp
  rw [card_bounded_multiindices_eq_sum_multichoose]
  have hsum : ∑ t ∈ Finset.range (M + 1), (k + 1).multichoose t = (M + k + 1).choose (k + 1) := by
    rw [← Nat.sum_range_add_choose]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.multichoose_eq, show k + 1 + t - 1 = t + k by omega, Nat.choose_symm_add]
  rw [hsum, show M + k + 1 = M + (k + 1) by omega, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.pow_succ_le_ascFactorial (M + 1) (k + 1)

def complex_monomial {d : ℕ} (α : Fin d →₀ ℕ) (z : Space_1 d) : ℂ := ∏ i, z i ^ α i

theorem complex_monomial_smul {d : ℕ} (α : Fin d →₀ ℕ) (t : ℂ) (v : Space_1 d) :
    complex_monomial α (t • v) = t ^ (∑ i, α i) * complex_monomial α v := by
  simp only [complex_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem coeff_zero_of_monomial_sum_zero {d N : ℕ} (c : (Fin d →₀ ℕ) → ℂ)
    (hc : ∀ z : Space_1 d, ∑ α ∈ bounded_multiindices_2 d N, c α * complex_monomial α z = 0) :
    ∀ α ∈ bounded_multiindices_2 d N, c α = 0 := by
  classical
  set P : MvPolynomial (Fin d) ℂ := ∑ α ∈ bounded_multiindices_2 d N, MvPolynomial.monomial α (c α) with hP
  have exi_115 : ∀ z : Space_1 d, MvPolynomial.eval z P = ∑ α ∈ bounded_multiindices_2 d N, c α * complex_monomial α z := by
    intro z
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have hP0 : P = 0 := MvPolynomial.funext fun z => by rw [exi_115, hc, map_zero]
  intro α hα
  have h1 : P.coeff α = c α := by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [hα]
  rw [← h1, hP0]
  simp

theorem polynomial_family_vanishing_criterion {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (q : ι → Polynomial ℂ)
    (hq : ∀ a d, N ≤ d → (q a).coeff d = 0) (h : ι → ℂ → ℂ) (E : ι → ι → ℂ → ℂ)
    (hh : ∀ b, ContinuousAt (h b) 0) (log_height_linear_family : ∀ b, h b 0 ≠ 0) (hE : ∀ a b, ContinuousAt (E a b) 0)
    (h_loc_1940 : ∀ a b, E a b 0 = if a = b then 1 else 0)
    (hb : ∀ b, ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℂ), ‖h b t * ∑ a, E a b t * (q a).eval t‖ ≤ C * ‖t‖ ^ N) :
    ∀ a, q a = 0 := by
  have key : ∀ d, ∀ a, (q a).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    by_cases h_le_4383 : N ≤ d
    · exact fun a => hq a d h_le_4383
    push Not at h_le_4383
    have hdvd : ∀ a, Polynomial.X ^ d ∣ q a := fun a =>
      Polynomial.X_pow_dvd_iff.mpr fun d' hd' => ih d' hd' a
    choose r hr using hdvd
    have hcoeff : ∀ a, (q a).coeff d = (r a).eval 0 := by
      intro a
      rw [hr a, Polynomial.coeff_X_pow_mul']
      simp [Polynomial.coeff_zero_eq_eval_zero]
    intro b
    rw [hcoeff b]
    obtain ⟨C, hC⟩ := hb b
    set S : ℂ → ℂ := fun t => ∑ a, E a b t * (r a).eval t with hS
    have h_loc_25070 : Tendsto S (𝓝 0) (𝓝 (S 0)) :=
      tendsto_finsetSum _ fun a _ => (hE a b).tendsto.mul ((r a).continuous.tendsto 0)
    have hS0 : S 0 = (r b).eval 0 := by
      simp only [hS, h_loc_1940]
      simp
    have h_ne_77 : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 (h b 0 * S 0)) :=
      ((hh b).tendsto.mul h_loc_25070).mono_left nhdsWithin_le_nhds
    have hpos : 0 < N - d := Nat.sub_pos_of_lt h_le_4383
    have h_loc_5626 : Tendsto (fun t => h b t * S t) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℂ => C * ‖t‖ ^ (N - d)) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t ht exc_101
        have h_ne_zero_1091 : (t : ℂ) ≠ 0 := exc_101
        have hnt : 0 < ‖t‖ ^ d := pow_pos (norm_pos_iff.mpr h_ne_zero_1091) d
        have heq : h b t * ∑ a, E a b t * (q a).eval t = (h b t * S t) * t ^ d := by
          simp only [hS, hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        rw [heq, norm_mul, norm_pow] at ht
        have hsplit : C * ‖t‖ ^ N = (C * ‖t‖ ^ (N - d)) * ‖t‖ ^ d := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h_le_4383.le]
        rw [hsplit] at ht
        exact le_of_mul_le_mul_right ht hnt
      · have : Tendsto (fun t : ℂ => C * ‖t‖ ^ (N - d)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ (N - d))) :=
          ((continuous_norm.pow _).const_mul C).tendsto 0 |>.mono_right le_rfl
        rw [norm_zero, zero_pow hpos.ne', mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    have huniq := tendsto_nhds_unique h_ne_77 h_loc_5626
    rw [← hS0]
    exact (mul_eq_zero.mp huniq).resolve_left (log_height_linear_family b)
  intro a
  ext d
  rw [key d a, Polynomial.coeff_zero]

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.MvPolynomialMapContinuity
