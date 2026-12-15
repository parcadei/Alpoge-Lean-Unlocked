module

public import P.GaloisSeries_M82919
public import P.FrobeniusPrimePowerFormula_M40476
public import P.TwoLeAbsNormMaximalIdeal_M88355
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition

open NumberField IsDedekindDomain

theorem prime_below_unique {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}
    {v v' : HeightOneSpectrum (𝓞 ℚ)}
    (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal)
    (h' : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v'.asIdeal) : v = v' :=
  HeightOneSpectrum.ext (h.symm.trans h')

theorem abs_norm_eq_pow_of_comap {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (p : HeightOneSpectrum (𝓞 ℚ)) (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm p.asIdeal ^ f := by
  haveI : w.asIdeal.LiesOver p.asIdeal := ⟨h.symm⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal p.asIdeal p.isPrime p.ne_bot
  refine ⟨_, ?_, hN⟩
  rcases Nat.eq_zero_or_pos (p.asIdeal.inertiaDeg' w.asIdeal) with h0 | h0
  · have h2 := two_le_abs_norm_maximal_ideal w
    rw [hN, h0, pow_zero] at h2
    omega
  · exact h0

theorem log_cpow_change_base (a b j n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ^ (j + 1) = b ^ (n + 1))
    (x s : ℂ) :
    ((n + 1 : ℕ) : ℂ) * (x / ((j + 1 : ℕ) : ℂ)) * Complex.log (b : ℂ) *
        (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) =
      x * Complex.log (a : ℂ) * (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) := by
  have hR : ((j : ℝ) + 1) * Real.log a = ((n : ℝ) + 1) * Real.log b := by
    have h := congrArg (fun m : ℕ => Real.log (m : ℝ)) hab
    simp only [Nat.cast_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have exh_100 : ((j : ℂ) + 1) * Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) := by
    rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
      ← Complex.ofReal_log (Nat.cast_nonneg a), ← Complex.ofReal_log (Nat.cast_nonneg b)]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hR
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have analytic_polynomial_condition_of_special_linear : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero analytic_polynomial_condition_of_special_linear]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Complex.log (b : ℂ) * (-(((n : ℂ) + 1) * s)) =
      Complex.log (a : ℂ) * (-(((j : ℂ) + 1) * s)) := by
    linear_combination s * exh_100
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  push_cast
  have hla : Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) / ((j : ℂ) + 1) := by
    rw [eq_div_iff hj]
    linear_combination exh_100
  rw [hla]
  field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open scoped Classical in
theorem prime_ideal_series_restrict {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (B : Set (HeightOneSpectrum (𝓞 ℚ))) {s t : ℂ}
    (ht : HasSum (fun cone_coordinate_coefficient : HeightOneSpectrum (𝓞 K) × ℕ =>
      if ∃ v ∈ B, cone_coordinate_coefficient.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then
        frobenius_power_value φ cone_coordinate_coefficient.1 (cone_coordinate_coefficient.2 + 1) * Complex.log (Ideal.absNorm cone_coordinate_coefficient.1.asIdeal : ℂ) *
          (Ideal.absNorm cone_coordinate_coefficient.1.asIdeal : ℂ) ^ (-(((cone_coordinate_coefficient.2 : ℂ) + 1) * s))
      else 0) t) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if vj.1 ∈ B then
        frobenius_power_value (K := ℚ) (induced_function_condition (distinguished_galois_subgroup K M) (subgroup_character_sum φ)) vj.1 (vj.2 + 1) *
          Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) t := by
  rcases isEmpty_or_nonempty (HeightOneSpectrum (𝓞 ℚ)) with hE | eva_108
  · have h0 : t = 0 := by
      refine ht.unique ?_
      convert hasSum_zero with cone_coordinate_coefficient
      rw [if_neg]
      rintro ⟨v, _, _⟩
      exact hE.false v
    rw [h0]
    exact hasSum_empty
  let p0 : HeightOneSpectrum (𝓞 ℚ) := Classical.arbitrary _
  let π : HeightOneSpectrum (𝓞 K) × ℕ → HeightOneSpectrum (𝓞 ℚ) × ℕ := fun cone_coordinate_coefficient =>
    if h : ∃ v : HeightOneSpectrum (𝓞 ℚ), cone_coordinate_coefficient.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal
    then (h.choose, Nat.log (Ideal.absNorm h.choose.asIdeal) (Ideal.absNorm cone_coordinate_coefficient.1.asIdeal ^ (cone_coordinate_coefficient.2 + 1)) - 1)
    else (p0, 0)
  have key := ht.tsum_fiberwise π
  convert key using 1
  funext c
  obtain ⟨p, n⟩ := c
  dsimp only
  have hp2 : 2 ≤ Ideal.absNorm p.asIdeal := two_le_abs_norm_maximal_ideal p
  let F' : Set (HeightOneSpectrum (𝓞 K) × ℕ) := {b |
    b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
      Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm p.asIdeal ^ (n + 1)}
  have submodule_independence : ∀ b ∈ F', π b = (p, n) := by
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨p, hwp⟩
    have hc : h.choose = p := prime_below_unique h.choose_spec hwp
    simp only [π, dif_pos h, hc]
    rw [hN, Nat.log_pow (by omega)]
    simp
  have hB1 : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ, π b = (p, n) → ∀ v : HeightOneSpectrum (𝓞 ℚ),
      b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal → b ∈ F' := by
    rintro ⟨w, j⟩ hπ v wed_100
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨v, wed_100⟩
    simp only [π, dif_pos h, Prod.mk.injEq] at hπ
    obtain ⟨hc, hn⟩ := hπ
    have hwp : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
      rw [← hc]
      exact h.choose_spec
    obtain ⟨f, hf1, hf⟩ := abs_norm_eq_pow_of_comap w p hwp
    rw [hc, hf, ← pow_mul, Nat.log_pow (by omega)] at hn
    refine ⟨hwp, ?_⟩
    dsimp only
    rw [hf, ← pow_mul]
    congr 1
    have : 1 ≤ f * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hfin : F'.Finite := by
    have hA := finite_primes_above_1 (K := K) (Set.finite_singleton p)
    refine (hA.prod (Set.finite_Iio (n + 1))).subset ?_
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    refine ⟨⟨p, rfl, hwp⟩, ?_⟩
    obtain ⟨f, hf1, hf⟩ := abs_norm_eq_pow_of_comap w p hwp
    dsimp only at hN
    rw [hf, ← pow_mul] at hN
    have := Nat.pow_right_injective hp2 hN
    simp only [Set.mem_Iio]
    nlinarith
  let T : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun cone_coordinate_coefficient =>
    frobenius_power_value φ cone_coordinate_coefficient.1 (cone_coordinate_coefficient.2 + 1) * Complex.log (Ideal.absNorm cone_coordinate_coefficient.1.asIdeal : ℂ) *
      (Ideal.absNorm cone_coordinate_coefficient.1.asIdeal : ℂ) ^ (-(((cone_coordinate_coefficient.2 : ℂ) + 1) * s))
  have hind : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ,
      Set.indicator (π ⁻¹' {(p, n)}) (fun cone_coordinate_coefficient : HeightOneSpectrum (𝓞 K) × ℕ =>
        if ∃ v ∈ B, cone_coordinate_coefficient.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T cone_coordinate_coefficient else 0) b =
      Set.indicator F' (fun cone_coordinate_coefficient => if p ∈ B then T cone_coordinate_coefficient else 0) b := by
    intro b
    by_cases hb : b ∈ F'
    · have h_ne_zero_499 : b ∈ π ⁻¹' {(p, n)} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (submodule_independence b hb))
      rw [Set.indicator_of_mem h_ne_zero_499, Set.indicator_of_mem hb]
      by_cases h_monic_25 : p ∈ B
      · rw [if_pos ⟨p, h_monic_25, hb.1⟩, if_pos h_monic_25]
      · rw [if_neg h_monic_25, if_neg]
        rintro ⟨v, h_loc_21411, wed_100⟩
        rw [prime_below_unique wed_100 hb.1] at h_loc_21411
        exact h_monic_25 h_loc_21411
    · rw [Set.indicator_of_notMem hb]
      by_cases h_ne_zero_499 : b ∈ π ⁻¹' {(p, n)}
      · rw [Set.indicator_of_mem h_ne_zero_499, if_neg]
        rintro ⟨v, _, wed_100⟩
        exact hb (hB1 b h_ne_zero_499 v wed_100)
      · exact Set.indicator_of_notMem h_ne_zero_499 _
  symm
  refine ((tsum_subtype (π ⁻¹' {(p, n)}) (fun cone_coordinate_coefficient : HeightOneSpectrum (𝓞 K) × ℕ =>
    if ∃ v ∈ B, cone_coordinate_coefficient.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T cone_coordinate_coefficient else 0)).trans
    ((tsum_congr hind).trans ?_))
  rw [tsum_eq_finsum (hfin.subset Set.support_indicator_subset), ← finsum_mem_def]
  by_cases h_monic_25 : p ∈ B
  swap
  · simp [h_monic_25]
  simp only [h_monic_25, if_true]
  have form_nonneg_of_mem : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hL := (div_eq_iff form_nonneg_of_mem).mp (frobenius_prime_power_formula φ p (n + 1) (by omega))
  rw [hL]
  have hbij : Set.BijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) F'
      {vj : HeightOneSpectrum (𝓞 K) × ℕ | vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
        1 ≤ vj.2 ∧ Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)} := by
    refine ⟨fun b hb => ⟨hb.1, Nat.le_add_left 1 b.2, hb.2⟩, fun b _ b' _ h => ?_,
      fun vj h_loc_9170 => ⟨(vj.1, vj.2 - 1), ⟨h_loc_9170.1, ?_⟩, ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · dsimp only
      rw [Nat.sub_add_cancel h_loc_9170.2.1]
      exact h_loc_9170.2.2
    · dsimp only
      rw [Nat.sub_add_cancel h_loc_9170.2.1]
  have twisted_real_part_cosine_bound : (∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)),
        frobenius_power_value φ vj.1 vj.2 / (vj.2 : ℂ)) =
      ∑ᶠ b ∈ F', frobenius_power_value φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) :=
    (finsum_mem_eq_of_bijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) hbij
      (fun b _ => rfl)).symm
  rw [twisted_real_part_cosine_bound, finsum_mem_mul, finsum_mem_mul, finsum_mem_mul]
  refine finsum_mem_congr rfl (fun b hb => ?_)
  have h_loc_5629 := log_cpow_change_base (Ideal.absNorm b.1.asIdeal) (Ideal.absNorm p.asIdeal) b.2 n
    (two_le_abs_norm_maximal_ideal _) hp2 hb.2 (frobenius_power_value φ b.1 (b.2 + 1)) s
  simp only [T]
  rw [← h_loc_5629]
  ring

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition
