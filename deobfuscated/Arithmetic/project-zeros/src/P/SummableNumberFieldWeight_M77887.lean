module

public import P.DedekindZetaEqExpPrimeSum_M48857
public import P.GaloisPrimeWeightCondition_M48539

@[expose] public section

namespace com_125

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
noncomputable def continuity_tolerance (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ exceptional_primes L then (n : ℝ) ^ (-(1 + ε)) else 0

noncomputable def approximation_error_1 (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (prime_field_degree L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem not_mem_exceptional_of_dvd_discr {n : ℕ} (hd : (n : ℤ) ∣ discr L) : n ∉ exceptional_primes L := by
  rintro ⟨_, h⟩
  simp [galois_prime_weight, hd] at h

theorem field_series_term_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ continuity_tolerance L ε n := by
  unfold continuity_tolerance
  split_ifs <;> positivity

theorem summable_number_field_weight {ε : ℝ} (hε : 0 < ε) : Summable (continuity_tolerance L ε) := by
  refine Summable.of_nonneg_of_le (field_series_term_nonneg L ε) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1))
  unfold continuity_tolerance
  split_ifs
  · exact le_rfl
  · positivity

theorem prime_tsum_eq_complex_series (ε : ℝ) :
    ((∑' n, approximation_error_1 L ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (prime_field_degree L p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, approximation_error_1 L ε n =
      ∑' p : Nat.Primes, (prime_field_degree L p : ℝ) * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by
        by_contra h
        simp only [Set.mem_ofPred_eq] at h
        exact hn (by simp [approximation_error_1, h]))]
    exact tsum_congr fun p => by simp [approximation_error_1, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

noncomputable def exceptional_indices_1 : Finset ℕ :=
  (discr L).natAbs.primeFactors

theorem mem_discriminant_primes_iff {n : ℕ} : n ∈ exceptional_indices_1 L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
  rw [exceptional_indices_1, Nat.mem_primeFactors, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem prime_term_eq_degree_add_correction [IsGalois ℚ L] (ε : ℝ) (n : ℕ) :
    approximation_error_1 L ε n = Module.finrank ℚ L * continuity_tolerance L ε n +
      if n ∈ exceptional_indices_1 L then approximation_error_1 L ε n else 0 := by
  by_cases hD : n ∈ exceptional_indices_1 L
  · have hs := not_mem_exceptional_of_dvd_discr L ((mem_discriminant_primes_iff L).1 hD).2
    simp [continuity_tolerance, hs, hD]
  · simp only [hD, ↓reduceIte, add_zero]
    by_cases hp : n.Prime
    · have hd : ¬ (n : ℤ) ∣ discr L := fun h => hD ((mem_discriminant_primes_iff L).2 ⟨hp, h⟩)
      simp only [approximation_error_1, hp, ↓reduceIte, exceptional_prime_weight_eq L hp hd, continuity_tolerance]
      split_ifs <;> simp
    · have hs : n ∉ exceptional_primes L := fun h => hp h.1
      simp [approximation_error_1, continuity_tolerance, hp, hs]

theorem prime_term_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ approximation_error_1 L ε n := by
  unfold approximation_error_1
  split_ifs <;> positivity

theorem prime_term_le_multiplicity {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    approximation_error_1 L ε n ≤ prime_field_degree L n := by
  unfold approximation_error_1
  split_ifs with hp
  · have h1 : (n : ℝ) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    calc (prime_field_degree L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) ≤ (prime_field_degree L n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = prime_field_degree L n := mul_one _
  · exact Nat.cast_nonneg _

open scoped Classical in
theorem prime_tsum_eq_degree_add_correction [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, approximation_error_1 L ε n =
      Module.finrank ℚ L * ∑' n, continuity_tolerance L ε n + ∑ n ∈ exceptional_indices_1 L, approximation_error_1 L ε n := by
  have hfin : ∀ n ∉ exceptional_indices_1 L,
      (if n ∈ exceptional_indices_1 L then approximation_error_1 L ε n else 0) = 0 := fun n hn => by simp [hn]
  rw [tsum_congr (prime_term_eq_degree_add_correction L ε), Summable.tsum_add ((summable_number_field_weight L hε).mul_left _)
    (summable_of_ne_finset_zero hfin), tsum_mul_left, tsum_eq_sum hfin]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

theorem galois_prime_sum_log_asymptotic [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, continuity_tolerance L ε n - Real.log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := dedekind_zeta_eq_exp_prime_sum L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖ with h_loc_19799
  have hρ : ρ ≠ 0 := by
    rw [h_loc_19799, Complex.norm_real]
    exact norm_ne_zero_iff.mpr (dedekindZeta_residue_ne_zero L)
  set K' : ℝ := ∑ n ∈ exceptional_indices_1 L, (prime_field_degree L n : ℝ) with hK'
  have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_loc_6867 : ContinuousAt h 1 :=
    (hh.differentiableAt (hopen.mem_nhds (show (1 : ℝ) / 2 < (1 : ℂ).re by
      rw [Complex.one_re]; norm_num))).continuousAt
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hw1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 1 < 1 + ε
      have : (0 : ℝ) < ε := hε
      linarith
  have hres := ((Real.continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)
  have h_loc_21614 := (Metric.tendsto_nhds.mp hres) 1 one_pos
  have h_le_3732 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    hw.eventually (h_loc_6867.norm.eventually (eventually_lt_nhds (by linarith)))
  refine ⟨(|Real.log ρ| + 1) + (‖h 1‖ + 1) + K', ?_⟩
  filter_upwards [h_loc_21614, h_le_3732, self_mem_nhdsWithin] with ε hl hb hε
  have hε0 : (0 : ℝ) < ε := hε
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with h_arg_5646
  have twisted_real_part_cosine_bound : 1 < w.re := by
    rw [h_arg_5646, Complex.ofReal_re]
    linarith
  set S := ∑' n, approximation_error_1 L ε n with hS
  have hnorm : ‖dedekindZeta L w‖ = Real.exp (S + (h w).re) := by
    rw [heq w twisted_real_part_cosine_bound, ← prime_tsum_eq_complex_series, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have h_loc_5242 : Real.log ‖dedekindZeta L w‖ = S + (h w).re := by
    rw [hnorm, Real.log_exp]
  have hpos : 0 < ‖dedekindZeta L w‖ := by
    rw [hnorm]
    exact Real.exp_pos _
  have hl' : |Real.log ε + Real.log ‖dedekindZeta L w‖ - Real.log ρ| < 1 := by
    have e : ‖(((1 + ε : ℝ) : ℂ) - 1) * dedekindZeta L w‖ = ε * ‖dedekindZeta L w‖ := by
      rw [norm_mul]
      congr 1
      rw [show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
    rw [← Real.log_mul hε0.ne' hpos.ne', ← e, ← Real.dist_eq]
    simpa [Function.comp_def, h_arg_5646] using hl
  have hD := prime_tsum_eq_degree_add_correction L hε0
  have hD0 : 0 ≤ ∑ n ∈ exceptional_indices_1 L, approximation_error_1 L ε n :=
    Finset.sum_nonneg fun n _ => prime_term_nonneg L ε n
  have hD1 : ∑ n ∈ exceptional_indices_1 L, approximation_error_1 L ε n ≤ K' :=
    Finset.sum_le_sum fun n _ => prime_term_le_multiplicity L hε0 n
  have h_cont_6 : |(h w).re| ≤ ‖h 1‖ + 1 := (Complex.abs_re_le_norm _).trans hb.le
  have h_le_3254 : |Real.log ε + Real.log ‖dedekindZeta L w‖| ≤ |Real.log ρ| + 1 := by
    have := abs_sub_abs_le_abs_sub (Real.log ε + Real.log ‖dedekindZeta L w‖) (Real.log ρ)
    linarith
  have hlo_102 : Module.finrank ℚ L * ∑' n, continuity_tolerance L ε n - Real.log (1 / ε) =
      (Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ exceptional_indices_1 L, approximation_error_1 L ε n := by
    rw [h_loc_5242, one_div, Real.log_inv, hS, hD]
    ring
  rw [hlo_102]
  calc |(Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ exceptional_indices_1 L, approximation_error_1 L ε n|
      ≤ |Real.log ε + Real.log ‖dedekindZeta L w‖| + |(h w).re| +
          |∑ n ∈ exceptional_indices_1 L, approximation_error_1 L ε n| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|Real.log ρ| + 1) + (‖h 1‖ + 1) + K' := by
        rw [abs_of_nonneg hD0]
        linarith

end com_125
