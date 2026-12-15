import Mathlib
import P.CompatibleValuationFamily_M90262
import P.NumberFieldCoordinateConditions_M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.PolynomialJacobian

open Metric Finset

noncomputable section

variable {n : ℕ}

abbrev restricted_exponent_type (S₀ : Finset (Fin n)) (E : ℕ) : Type := S₀ → Fin (E + 1)

def translated_modular_norm (S₀ : Finset (Fin n)) (E : ℕ) : ℕ := Fintype.card (restricted_exponent_type S₀ E)

def pol_113 (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (translated_modular_norm S₀ E)) (q : ℂ) : ℂ :=
  ∏ s : S₀, P.φ s q ^ (((Fintype.equivFin (restricted_exponent_type S₀ E)).symm k s : ℕ))

theorem differentiable_on_lie_word_ball (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (translated_modular_norm S₀ E)) :
    DifferentiableOn ℂ (pol_113 P S₀ E k) (ball 0 1) := by
  unfold pol_113
  exact DifferentiableOn.fun_finsetProd (fun s _ => (P.diff s).pow _)

theorem lie_word_functional_eq_indexed (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun q => ∏ s : S₀, P.φ s q ^ d s) =
      pol_113 P S₀ E (Fintype.equivFin (restricted_exponent_type S₀ E) (fun s => ⟨d s, Nat.lt_succ_of_le (hd s)⟩)) := by
  funext q
  simp [pol_113]

theorem weighted_sum_lie_word_functional (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (translated_modular_norm S₀ E) → ℂ, ∀ q, MvPolynomial.eval (fun s : S₀ => P.φ s q) Q =
      ∑ k, w k * pol_113 P S₀ E k q := by
  have hmem : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) ∈
      Submodule.span ℂ (Set.range (pol_113 P S₀ E)) := by
    have h : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun q => ∏ s : S₀, P.φ s q ^ d s) := by
      funext q
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rw [lie_word_functional_eq_indexed P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))]
    exact Set.mem_range_self _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨c, fun q => ?_⟩
  have h := congrFun hc q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

def bind_map_algebra_map (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (E : ℕ) (integrable_fderiv_smul : Fin (n * E + 1) × Fin (translated_modular_norm S₀ E))
    (u : ℂ) : ℂ :=
  u ^ (integrable_fderiv_smul.1 : ℕ) * pol_113 P S₀ E integrable_fderiv_smul.2 (eval_product_coeff_relation u)

theorem prod_beta_mem_span (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun u => ∏ s : S₀, P.β u s ^ d s) ∈ Submodule.span ℂ (Set.range (bind_map_algebra_map P S₀ E)) := by
  classical
  have h : (fun u => ∏ s : S₀, P.β u s ^ d s) =
      ∑ p ∈ Fintype.piFinset (fun s : S₀ => Finset.range (d s + 1)),
        (∏ s : S₀, ((P.e s : ℂ) ^ (p s) * ((d s).choose (p s) : ℂ))) •
          (fun u => u ^ (∑ s, p s) * ∏ s : S₀, P.φ s (eval_product_coeff_relation u) ^ (d s - p s)) := by
    funext u
    simp only [FinitePadicDifferentialData.β, add_pow, Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun s _ => ?_)
    ring
  rw [h]
  refine Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  have hp' : ∀ s, p s ≤ d s := fun s => by
    have := Fintype.mem_piFinset.1 hp s
    simp only [Finset.mem_range] at this
    omega
  have hsum : ∑ s, p s ≤ n * E := by
    calc ∑ s, p s ≤ ∑ _s : S₀, E := Finset.sum_le_sum (fun s _ => (hp' s).trans (hd s))
      _ = S₀.card * E := by simp
      _ ≤ n * E := by
        apply Nat.mul_le_mul_right
        simpa using S₀.card_le_univ
  refine ⟨(⟨∑ s, p s, Nat.lt_succ_of_le hsum⟩,
    Fintype.equivFin (restricted_exponent_type S₀ E) (fun s => ⟨d s - p s, by have := hd s; omega⟩)), ?_⟩
  funext u
  simp [bind_map_algebra_map, pol_113]

theorem beta_eval_eq_weighted_complex_sum (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (n * E + 1) → Fin (translated_modular_norm S₀ E) → ℂ, ∀ u,
      MvPolynomial.eval (fun s : S₀ => P.β u s) Q = EllipticFunctionArithmetic.A.weighted_complex_sum (pol_113 P S₀ E) w u := by
  have hmem : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) ∈
      Submodule.span ℂ (Set.range (bind_map_algebra_map P S₀ E)) := by
    have h : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun u => ∏ s : S₀, P.β u s ^ d s) := by
      funext u
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (prod_beta_mem_span P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨fun i k => c (i, k), fun u => ?_⟩
  have h := congrFun hc u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [bind_map_algebra_map, EllipticFunctionArithmetic.A.weighted_complex_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem exists_nonvanishing_matrix_point (P : FinitePadicDifferentialData n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (Q : MvPolynomial S₀ ℂ)
    (hQ : Q ≠ 0) : ∃ u ∈ matrix_point_compatibility, MvPolynomial.eval (fun s : S₀ => P.β u s) Q ≠ 0 := by
  by_contra h
  push Not at h
  exact hQ (hI Q h)

theorem relation_eval_mem_unit_ball {u : ℂ} (hu : u ∈ matrix_point_compatibility) : eval_product_coeff_relation u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_q_param_1]
  have : 0 < u.im := hu
  have h : -2 * Real.pi * u.im < 0 := by nlinarith [Real.pi_pos]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 h
    _ = 1 := Real.exp_zero

theorem eval_product_mem_closed_ball {u : ℂ} (hu : u ∈ R) : eval_product_coeff_relation u ∈ closedBall (0 : ℂ) (1 / 4) := by
  rw [mem_closedBall_zero_iff, norm_q_param_1]
  have h1 : 1 ≤ u.im := hu.2.2
  have h2 : Real.exp (-2 * Real.pi * u.im) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 := Real.add_one_le_exp (2 * Real.pi)
  have h4 : Real.exp (-(2 * Real.pi)) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := Real.pi_gt_three
  have abv_100 := Real.exp_pos (-(2 * Real.pi))
  nlinarith

theorem aeval_sum_eq_zero_iff_coeff (P : FinitePadicDifferentialData n) (k : Fin n) (h : ∃ w : ℂ, ∀ u ∈ matrix_point_compatibility, P.β u k = w) : P.e k = 0 := by
  obtain ⟨w, hw⟩ := h
  by_contra eva_108
  have he : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 eva_108
  have hB : 0 ≤ P.B := (norm_nonneg _).trans (P.bound k 0 (by simp))
  set t : ℝ := ‖w‖ + P.B + 1 with ht
  have h_lt_269 : 0 < t := by positivity
  have hu : ((t : ℂ) * Complex.I) ∈ matrix_point_compatibility := by
    show 0 < ((t : ℂ) * Complex.I).im
    simpa using h_lt_269
  have hb := P.bound k _ (relation_eval_mem_unit_ball hu)
  have hw' := hw _ hu
  simp only [FinitePadicDifferentialData.β] at hw'
  have h1 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ = (P.e k : ℝ) * t := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos h_lt_269, mul_one]
  have h2 : (P.e k : ℂ) * ((t : ℂ) * Complex.I) = w - P.φ k (eval_product_coeff_relation ((t : ℂ) * Complex.I)) := by
    rw [← hw']; ring
  have h3 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ ≤ ‖w‖ + P.B := by
    rw [h2]; exact (norm_sub_le _ _).trans (by linarith)
  rw [h1] at h3
  nlinarith

theorem card_eval_fiber_le_three (A : Finset ℂ) (hA : (A : Set ℂ) ⊆ R) (hs : ∀ u ∈ A, ∀ v ∈ A, eval_product_coeff_relation u = eval_product_coeff_relation v) :
    A.card ≤ 3 := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨u0, hu0⟩
  · simp [h]
  have hsub : A ⊆ {u0 - 1, u0, u0 + 1} := by
    intro v wed_100
    have he := hs v wed_100 u0 hu0
    unfold eval_product_coeff_relation at he
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (2 * Real.pi * Complex.I : ℂ) * (v - u0 - m) = 0 := by linear_combination hm
    have h3 : v = u0 + m := by
      have := (mul_eq_zero.1 h2).resolve_left hI
      linear_combination this
    have twisted_real_part_cosine_bound : v.re = u0.re + m := by rw [h3]; simp
    have hv' := hA wed_100
    have hu' := hA hu0
    simp only [R, Set.mem_ofPred_eq] at hv' hu'
    have hm1 : (m : ℝ) ≤ 1 := by linarith
    have par_101 : (-1 : ℝ) ≤ m := by linarith
    have h_le_2578 : m ≤ 1 := by exact_mod_cast hm1
    have h_loc_18744 : -1 ≤ m := by exact_mod_cast par_101
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases this with h | h | h <;> subst h <;> simp [h3] <;> ring_nf <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem supported_multiindex_unique (eventually_eq_of_equal_invariants : Fin 8) (d : ℕ) :
    ∀ β ∈ supported_multiindices {eventually_eq_of_equal_invariants} d, ∀ β' ∈ supported_multiindices {eventually_eq_of_equal_invariants} d, β = β' := by
  have key : ∀ γ ∈ supported_multiindices {eventually_eq_of_equal_invariants} d, γ = Pi.single eventually_eq_of_equal_invariants d := by
    intro γ hγ
    simp only [supported_multiindices, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_singleton] at hγ
    funext j
    by_cases hj : j = eventually_eq_of_equal_invariants
    · subst hj
      rw [← hγ.1, Finset.sum_eq_single j (fun b _ hb => hγ.2 b hb) (by simp)]
      simp
    · rw [hγ.2 j hj]
      simp [hj]
  intro β hβ β' hβ'
  rw [key β hβ, key β' hβ']

theorem log_sq_le_rpow (T a : ℝ) (hT : 1 ≤ T) (ha : 0 < a) : Real.log T ^ 2 ≤ (2 / a) ^ 2 * T ^ a := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ T) (by linarith : 0 < a / 2)
  have h0 := Real.log_nonneg hT
  have h1 : Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (T ^ (a / 2)) ^ 2 = T ^ a := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]
    ring_nf
  calc Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := h1
    _ = (2 / a) ^ 2 * (T ^ (a / 2)) ^ 2 := by field_simp
    _ = (2 / a) ^ 2 * T ^ a := by rw [h2]

open scoped Classical in
theorem card_le_mul_of_cover (Adj_101 : Finset ℂ) (m : ℕ) (W : Fin m → Set ℂ) (hcov : ∀ u ∈ Adj_101, ∃ j, u ∈ W j)
    (B : ℝ) (hB : ∀ j, ((Adj_101.filter (fun u => u ∈ W j)).card : ℝ) ≤ B) : (Adj_101.card : ℝ) ≤ m * B := by
  have hsub : Adj_101 ⊆ Finset.univ.biUnion (fun j => Adj_101.filter (fun u => u ∈ W j)) := by
    intro u hu
    obtain ⟨j, hj⟩ := hcov u hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨j, hu, hj⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (Adj_101.card : ℝ) ≤ ∑ j, ((Adj_101.filter (fun u => u ∈ W j)).card : ℝ) := by exact_mod_cast h1
  calc (Adj_101.card : ℝ) ≤ ∑ j, ((Adj_101.filter (fun u => u ∈ W j)).card : ℝ) := h2
    _ ≤ ∑ _j : Fin m, B := Finset.sum_le_sum (fun j _ => hB j)
    _ = m * B := by simp

theorem finite_of_bounded_finset_card (A : Set ℂ) (B : ℝ) (h : ∀ Adj_101 : Finset ℂ, (Adj_101 : Set ℂ) ⊆ A → (Adj_101.card : ℝ) ≤ B) :
    A.Finite ∧ (A.ncard : ℝ) ≤ B := by
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := h t ht
    rw [hc] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  refine ⟨hfin, ?_⟩
  have h1 := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card A hfin]

def differential_coefficient_eval (P : FinitePadicDifferentialData n) {S₀ : Finset (Fin n)} {prime_ideal_matrix_lift : ℕ} (d : ℕ)
    (Q : differential_index_type prime_ideal_matrix_lift → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) :
    (J' : differential_index_type prime_ideal_matrix_lift) → ℂ → indexed_polynomial_data_2 J'.1 d → ℂ :=
  fun J' u α => MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α.1)

end

end EllipticFunctionArithmetic.H.PolynomialJacobian
