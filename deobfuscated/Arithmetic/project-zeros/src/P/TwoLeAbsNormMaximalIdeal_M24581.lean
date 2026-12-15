module

public import P.GaloisSeries_M82919
public import P.FractionalIdealAbsNormPos_M58920
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField IsDedekindDomain

open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace HeightOneCounting

theorem norm_frobenius_power_value_le (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    ‖frobenius_power_value φ v j‖ ≤ ∑ g, ‖φ g‖ := by
  have first_period_eq : 0 ≤ ∑ g, ‖φ g‖ := Finset.sum_nonneg fun g _ => norm_nonneg _
  unfold frobenius_power_value
  by_cases hS : (ideal_galois_pairs (L := L) v j).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card _ hS]
    rcases Nat.eq_zero_or_pos hS.toFinset.card with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero, norm_zero]
      exact first_period_eq
    · rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hpos)]
      calc ‖∑ x ∈ hS.toFinset, φ x.2‖ ≤ ∑ x ∈ hS.toFinset, ‖φ x.2‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hS.toFinset, ∑ g, ‖φ g‖ := Finset.sum_le_sum fun x _ =>
            Finset.single_le_sum (f := fun g => ‖φ g‖) (fun g _ => norm_nonneg _)
              (Finset.mem_univ x.2)
        _ = (∑ g, ‖φ g‖) * (hS.toFinset.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Set.Infinite.ncard hS, Nat.cast_zero, div_zero, norm_zero]
    exact first_period_eq

theorem frobenius_power_value_linear_combination {ι : Type} (S : Finset ι) (c : ι → ℂ) (φ : ι → Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    frobenius_power_value (fun g => ∑ i ∈ S, c i * φ i g) v j = ∑ i ∈ S, c i * frobenius_power_value (φ i) v j := by
  unfold frobenius_power_value
  by_cases hT : (ideal_galois_pairs (L := L) v j).Finite
  · simp only [finsum_mem_eq_finite_toFinset_sum _ hT]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  · simp [Set.Infinite.ncard hT]

theorem prime_power_term_linear_combination {ι : Type} (S : Finset ι) (c : ι → ℂ) (φ : ι → Gal(L/K) → ℂ) (s : ℂ)
    (vj : HeightOneSpectrum (𝓞 K) × ℕ) :
    prime_power_term (fun g => ∑ i ∈ S, c i * φ i g) s vj = ∑ i ∈ S, c i * prime_power_term (φ i) s vj := by
  unfold prime_power_term
  rw [frobenius_power_value_linear_combination, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem two_le_abs_norm_maximal_ideal (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem rpow_neg_mul_le_geometric {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 ≤ σ) (j : ℕ) :
    x ^ (-(((j : ℝ) + 1) * σ)) ≤ x ^ (-σ) * ((1 : ℝ) / 2) ^ j := by
  have hx0 : 0 < x := by linarith
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hsplit : -(((j : ℝ) + 1) * σ) = -σ + -((j : ℝ) * σ) := by ring
  rw [hsplit, Real.rpow_add hx0]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0.le _)
  calc x ^ (-((j : ℝ) * σ)) ≤ x ^ (-(j : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by nlinarith [mul_nonneg hj (sub_nonneg.2 hσ)])
    _ = (x ^ j)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
    _ ≤ (2 ^ j)⁻¹ := by
        gcongr
    _ = ((1 : ℝ) / 2) ^ j := by rw [one_div, inv_pow]

theorem log_mul_rpow_geometric_bound {x τ ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε) (h_arg_5293 : 1 ≤ τ - ε) (j : ℕ) :
    Real.log x * x ^ (-(((j : ℝ) + 1) * τ)) ≤
      1 / ε * (x ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ j) := by
  have hx0 : 0 < x := by linarith
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have exh_100 := Real.log_le_rpow_div hx0.le hε
  have hp0 : 0 ≤ x ^ (-(((j : ℝ) + 1) * τ)) := Real.rpow_nonneg hx0.le _
  calc Real.log x * x ^ (-(((j : ℝ) + 1) * τ))
      ≤ x ^ ε / ε * x ^ (-(((j : ℝ) + 1) * τ)) := mul_le_mul_of_nonneg_right exh_100 hp0
    _ = 1 / ε * x ^ (ε + -(((j : ℝ) + 1) * τ)) := by rw [Real.rpow_add hx0]; ring
    _ ≤ 1 / ε * x ^ (-(((j : ℝ) + 1) * (τ - ε))) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [mul_nonneg hj hε.le]))
          (by positivity)
    _ ≤ 1 / ε * (x ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ j) :=
        mul_le_mul_of_nonneg_left (rpow_neg_mul_le_geometric hx h_arg_5293 j) (by positivity)

theorem summable_norm_pow_mul_geometric {σ : ℝ} (hσ : 1 < σ) :
    Summable fun vj : HeightOneSpectrum (𝓞 K) × ℕ =>
      (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-σ) * ((1 : ℝ) / 2) ^ vj.2 := by
  have wed_100 : Summable fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) :=
    (com_125.summable_abs_norm_neg_rpow K hσ).comp_injective
      (i := fun v : HeightOneSpectrum (𝓞 K) =>
        (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
      fun v w h => HeightOneSpectrum.ext (congrArg Subtype.val h)
  exact wed_100.mul_of_nonneg summable_geometric_two
    (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun j => pow_nonneg (by norm_num) _)

theorem norm_abs_norm_cpow_neg_mul (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (s : ℂ) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(((j : ℝ) + 1) * s.re)) := by
  have h2 := two_le_abs_norm_maximal_ideal v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  congr 1
  simp

theorem norm_prime_term_le_geometric (φ : Gal(L/K) → ℂ) {s : ℂ} {τ : ℝ} (hτ : 1 ≤ τ) (hs : τ ≤ s.re)
    (vj : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖prime_power_term φ s vj‖ ≤
      (∑ g, ‖φ g‖) * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-τ) * ((1 : ℝ) / 2) ^ vj.2) := by
  have hN : (2 : ℝ) ≤ Ideal.absNorm vj.1.asIdeal := by exact_mod_cast two_le_abs_norm_maximal_ideal vj.1
  have hj0 : (0 : ℝ) ≤ vj.2 := vj.2.cast_nonneg
  have hj : (1 : ℝ) ≤ (vj.2 : ℝ) + 1 := by linarith
  have hden : ‖((vj.2 : ℂ) + 1)‖ = (vj.2 : ℝ) + 1 := by
    rw [show ((vj.2 : ℂ) + 1) = ((vj.2 + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  unfold prime_power_term
  rw [norm_div, norm_mul, norm_abs_norm_cpow_neg_mul, hden, div_le_iff₀ (by linarith)]
  have h1 : (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * s.re)) ≤
      (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * τ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have h2 := rpow_neg_mul_le_geometric hN hτ vj.2
  have hM := norm_frobenius_power_value_le φ vj.1 (vj.2 + 1)
  have first_period_eq : 0 ≤ ∑ g, ‖φ g‖ := Finset.sum_nonneg fun g _ => norm_nonneg _
  have hp0 : 0 ≤ (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * s.re)) :=
    Real.rpow_nonneg (by linarith) _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ (∑ g, ‖φ g‖) *
      ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-τ) * ((1 : ℝ) / 2) ^ vj.2) :=
    mul_nonneg first_period_eq (mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by norm_num) _))
  calc ‖frobenius_power_value φ vj.1 (vj.2 + 1)‖ *
        (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * s.re))
      ≤ (∑ g, ‖φ g‖) * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-τ) * ((1 : ℝ) / 2) ^ vj.2) :=
        mul_le_mul hM (h1.trans h2) hp0 first_period_eq
    _ ≤ _ := le_mul_of_one_le_right analytic_polynomial_condition_of_special_linear hj

theorem prime_power_term_norm_bound (φ : Gal(L/K) → ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ) :
    HasDerivAt (fun w => prime_power_term φ w vj)
      (-(frobenius_power_value φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * z)))) z := by
  have lie_103 : (Ideal.absNorm vj.1.asIdeal : ℂ) ≠ 0 := by
    have := two_le_abs_norm_maximal_ideal vj.1
    exact_mod_cast (by omega : Ideal.absNorm vj.1.asIdeal ≠ 0)
  have hj0 : ((vj.2 : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero vj.2
  have hf : HasDerivAt (fun w : ℂ => -(((vj.2 : ℂ) + 1) * w)) (-((vj.2 : ℂ) + 1)) z := by
    have h0 := ((hasDerivAt_id' z).const_mul ((vj.2 : ℂ) + 1)).neg
    rw [mul_one] at h0
    exact h0
  have h := ((hf.const_cpow (c := (Ideal.absNorm vj.1.asIdeal : ℂ)) (Or.inl lie_103)).const_mul
    (frobenius_power_value φ vj.1 (vj.2 + 1))).div_const ((vj.2 : ℂ) + 1)
  refine h.congr_deriv ?_
  beta_reduce
  rw [div_eq_iff hj0]
  ring

end HeightOneCounting

open HeightOneCounting

theorem summable_prime_power_term (φ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable (prime_power_term φ s) :=
  Summable.of_norm_bounded ((summable_norm_pow_mul_geometric (K := K) hs).mul_left (∑ g, ‖φ g‖))
    (norm_prime_term_le_geometric φ hs.le le_rfl)

theorem galois_series_sum {ι : Type} (S : Finset ι) (c : ι → ℂ) (φ : ι → Gal(L/K) → ℂ) {s : ℂ}
    (hs : 1 < s.re) :
    galois_series (fun g => ∑ i ∈ S, c i * φ i g) s = ∑ i ∈ S, c i * galois_series (φ i) s := by
  rw [show galois_series (fun g => ∑ i ∈ S, c i * φ i g) s =
      ∑' vj, ∑ i ∈ S, c i * prime_power_term (φ i) s vj from
    tsum_congr fun vj => prime_power_term_linear_combination S c φ s vj]
  rw [Summable.tsum_finsetSum fun i _ => (summable_prime_power_term (φ i) hs).mul_left (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact tsum_mul_left

theorem has_deriv_at_galois_series (φ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (galois_series φ) (-∑' vj : HeightOneSpectrum (𝓞 K) × ℕ,
      frobenius_power_value φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))) s := by
  obtain ⟨τ, hτ1, h_mem_2368⟩ : ∃ τ : ℝ, 1 < τ ∧ τ < s.re := ⟨(1 + s.re) / 2, by linarith, by linarith⟩
  obtain ⟨ε, hε0, h_arg_5293⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 < τ - ε := ⟨(τ - 1) / 2, by linarith, by linarith⟩
  have first_period_eq : 0 ≤ ∑ g, ‖φ g‖ := Finset.sum_nonneg fun g _ => norm_nonneg _
  have hu : Summable fun vj : HeightOneSpectrum (𝓞 K) × ℕ => (∑ g, ‖φ g‖) *
      (1 / ε * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ vj.2)) :=
    ((summable_norm_pow_mul_geometric (K := K) (σ := τ - ε) (by linarith)).mul_left (1 / ε)).mul_left _
  have hg' : ∀ (vj : HeightOneSpectrum (𝓞 K) × ℕ) (z : ℂ), z ∈ {w : ℂ | τ < w.re} →
      ‖-(frobenius_power_value φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * z)))‖ ≤ (∑ g, ‖φ g‖) *
      (1 / ε * ((Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(τ - ε)) * ((1 : ℝ) / 2) ^ vj.2)) := by
    intro vj z hz
    have hz' : τ < z.re := hz
    have hN : (2 : ℝ) ≤ Ideal.absNorm vj.1.asIdeal := by exact_mod_cast two_le_abs_norm_maximal_ideal vj.1
    have hj0 : (0 : ℝ) ≤ vj.2 := vj.2.cast_nonneg
    have hle_124 : 0 ≤ Real.log (Ideal.absNorm vj.1.asIdeal : ℝ) := Real.log_nonneg (by linarith)
    have h_le_5243 : ‖Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ)‖ =
        Real.log (Ideal.absNorm vj.1.asIdeal : ℝ) := by
      rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg hle_124]
    rw [norm_neg, norm_mul, norm_mul, norm_abs_norm_cpow_neg_mul, h_le_5243, mul_assoc]
    have h1 : (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * z.re)) ≤
        (Ideal.absNorm vj.1.asIdeal : ℝ) ^ (-(((vj.2 : ℝ) + 1) * τ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have h2 := log_mul_rpow_geometric_bound hN hε0 h_arg_5293.le vj.2
    exact mul_le_mul (norm_frobenius_power_value_le φ vj.1 (vj.2 + 1))
      ((mul_le_mul_of_nonneg_left h1 hle_124).trans h2)
      (mul_nonneg hle_124 (Real.rpow_nonneg (by linarith) _)) first_period_eq
  have hst : s ∈ {w : ℂ | τ < w.re} := h_mem_2368
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun vj w => prime_power_term φ w vj) hu
    (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (r := τ)).isPreconnected
    (fun vj z _ => prime_power_term_norm_bound φ vj z) hg' hst (summable_prime_power_term φ hs) hst
  rw [tsum_neg] at key
  exact key

theorem galois_series_bounded_on_half_plane (φ : Gal(L/K) → ℂ) : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖galois_series φ s‖ ≤ C := by
  have hb := (summable_norm_pow_mul_geometric (K := K) (σ := 2) (by norm_num)).mul_left (∑ g, ‖φ g‖)
  exact ⟨_, fun s hs => tsum_of_norm_bounded hb.hasSum
    (norm_prime_term_le_geometric φ (by norm_num) hs)⟩

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
