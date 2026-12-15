import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.IdealCharacterSeriesSummable_M64436
import P.TwoLeAbsNormMaximalIdeal_M13335
import P.FiniteHeightOneOfAbsNormLe_M85065

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex Filter Topology

noncomputable section

open scoped Classical

private def derivation_residue_set (a : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else a n / (n : ℝ) ^ t

private lemma lseries_term_of_real (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    LSeries.term (fun n ↦ (a n : ℂ)) (t : ℂ) n = ((derivation_residue_set a t n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [derivation_residue_set]
  · rw [LSeries.term_of_ne_zero hn, derivation_residue_set, if_neg hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n)]
    norm_cast

private lemma l_series_real_eq_tsum (a : ℕ → ℝ) (t : ℝ) :
    LSeries (fun n ↦ (a n : ℂ)) (t : ℂ) = ((∑' n, derivation_residue_set a t n : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact tsum_congr (fun n ↦ lseries_term_of_real a t n)

private lemma dedekind_log_term_bound (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    ‖dedekindZeta K t‖ =
      Real.exp (∑' n, derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt K n / Real.log n) t n) := by
  rw [DedekindSeries.dedekind_zeta_eq_exp_lseries (by simpa using ht)]
  have hf : (fun n : ℕ ↦ (DedekindSeries.number_field_von_mangoldt K n : ℂ) / (Real.log n : ℂ)) =
      fun n ↦ ((DedekindSeries.number_field_von_mangoldt K n / Real.log n : ℝ) : ℂ) := by
    funext n; push_cast; rfl
  rw [hf, l_series_real_eq_tsum, Complex.norm_exp_ofReal]

private lemma dedekind_coeff_div_log_le (K : Type) [Field K] [NumberField K] (n : ℕ) :
    DedekindSeries.number_field_von_mangoldt K n / Real.log n ≤ DedekindSeries.number_field_von_mangoldt K n / Real.log 2 := by
  have h0 := DedekindSeries.number_field_degree_bound_nonneg (K := K) n
  have exc_100 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : Real.log n = 0 := by
      interval_cases n <;> simp
    rw [this, div_zero]
    exact div_nonneg h0 exc_100.le
  · exact div_le_div_of_nonneg_left h0 exc_100 (Real.log_le_log two_pos (by exact_mod_cast hn))

private lemma dedekind_log_series_summable (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    Summable (derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt K n / Real.log n) t) := by
  have hs : Summable (derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt K n) t) := by
    have h1 := DedekindSeries.summable_degree_lseries (K := K) (s := (t : ℂ)) (by simpa using ht)
    unfold LSeriesSummable at h1
    rw [show LSeries.term (fun n ↦ (DedekindSeries.number_field_von_mangoldt K n : ℂ)) (t : ℂ) =
      fun n ↦ ((derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt K n) t n : ℝ) : ℂ) from
        funext (lseries_term_of_real _ t)] at h1
    exact Complex.summable_ofReal.mp h1
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hs.div_const (Real.log 2))
  · unfold derivation_residue_set
    split_ifs
    · exact le_rfl
    · exact div_nonneg (div_nonneg (DedekindSeries.number_field_degree_bound_nonneg (K := K) n)
        (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) t)
  · unfold derivation_residue_set
    split_ifs
    · simp
    · rw [div_right_comm (DedekindSeries.number_field_von_mangoldt K n) ((n : ℝ) ^ t)]
      exact div_le_div_of_nonneg_right (dedekind_coeff_div_log_le K n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) t)

private lemma two_le_abs_norm_maximal_ideal (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := DedekindSeries.abs_norm_eq_prime_pow_1 v
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private lemma tower_parameter_bounds (N n : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 1 ≤ t) (hn : n ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n, if N ^ k = n then Real.log N else 0) / Real.log n / (n : ℝ) ^ t ≤
      if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0 := by
  by_cases hr : n ∈ Set.range (fun k : ℕ ↦ N ^ k)
  · rw [if_pos hr]
    obtain ⟨k₀, hk₀⟩ := hr
    subst hk₀
    beta_reduce at hn ⊢
    have hinj := Nat.pow_right_injective hN
    have key : ∀ k : ℕ, (N ^ k = N ^ k₀ ↔ k = k₀) := fun k ↦ ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
    have h_le_5243 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hsum : (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) ≤
        Real.log N := by
      simp only [key]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact h_le_5243
    have h_loc_544 : 0 ≤ (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> simp [h_le_5243]
    have hpos : (0 : ℝ) < ((N ^ k₀ : ℕ) : ℝ) := by
      have : 0 < N ^ k₀ := Nat.pos_of_ne_zero hn
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos k₀ with rfl | hk
    · simp
    · have hle : Real.log N ≤ Real.log ((N ^ k₀ : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
          (by exact_mod_cast Nat.le_self_pow hk.ne' N)
      have h1 : (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) /
          Real.log ((N ^ k₀ : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (hsum.trans hle) (Real.log_natCast_nonneg _)
      have h2 : ((N ^ k₀ : ℕ) : ℝ) ≤ ((N ^ k₀ : ℕ) : ℝ) ^ t := by
        calc ((N ^ k₀ : ℕ) : ℝ) = ((N ^ k₀ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) ht
      calc _ ≤ 1 / ((N ^ k₀ : ℕ) : ℝ) ^ t :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hpos.le t)
        _ ≤ 1 / ((N ^ k₀ : ℕ) : ℝ) := one_div_le_one_div_of_le hpos h2
  · rw [if_neg hr, Finset.sum_eq_zero (fun k _ ↦ if_neg (fun h ↦ hr ⟨k, h⟩))]
    simp

private lemma summable_reciprocal_powers (N : ℕ) (hN : 2 ≤ N) :
    Summable (fun n : ℕ ↦ if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) := by
  have hinj : Function.Injective (fun k : ℕ ↦ N ^ k) := Nat.pow_right_injective hN
  refine (hinj.summable_iff (f := fun n : ℕ ↦
    if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) (fun x hx ↦ if_neg hx)).mp ?_
  have h_loc_24996 : (fun n : ℕ ↦ if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) ∘
      (fun k : ℕ ↦ N ^ k) = fun k ↦ (1 / (N : ℝ)) ^ k := by
    funext k
    simp only [Function.comp_apply]
    rw [if_pos ⟨k, rfl⟩]
    push_cast
    rw [one_div_pow]
  rw [h_loc_24996]
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  exact summable_geometric_of_lt_one (by positivity) ((div_lt_one lie_103).mpr hN1)

private def eventually_common_zero_condition (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) : ℝ :=
  ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private def exists_uniform_lattice_bound_1 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) : ℝ :=
  ∑ v ∈ S, if n ∈ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) then 1 / (n : ℝ) else 0

private lemma lattice_majorant_summable (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Summable (exists_uniform_lattice_bound_1 K S) := by
  unfold exists_uniform_lattice_bound_1
  exact summable_sum fun v _ ↦ summable_reciprocal_powers _ (two_le_abs_norm_maximal_ideal K v)

private lemma common_zero_bound_nonneg (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) : 0 ≤ eventually_common_zero_condition K S n :=
  Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private lemma normalized_series_term_nonneg (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) (n : ℕ) :
    0 ≤ derivation_residue_set (fun n ↦ eventually_common_zero_condition K S n / Real.log n) t n := by
  unfold derivation_residue_set
  split_ifs
  · exact le_rfl
  · exact div_nonneg (div_nonneg (common_zero_bound_nonneg K S n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) t)

private lemma log_term_le_lattice_majorant (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) (ht : 1 ≤ t) (n : ℕ) :
    derivation_residue_set (fun n ↦ eventually_common_zero_condition K S n / Real.log n) t n ≤ exists_uniform_lattice_bound_1 K S n := by
  unfold derivation_residue_set
  split_ifs with hn
  · exact Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  · unfold eventually_common_zero_condition exists_uniform_lattice_bound_1
    beta_reduce
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_le_sum fun v _ ↦ tower_parameter_bounds _ n (two_le_abs_norm_maximal_ideal K v) t ht hn


private lemma addition_formula_derivatives (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, d * (DedekindSeries.number_field_von_mangoldt K n - eventually_common_zero_condition K S n) ≤ DedekindSeries.number_field_von_mangoldt M n)
    (t : ℝ) (ht : 1 < t) :
    d * (∑' n, derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt K n / Real.log n) t n) - d * ∑' n, exists_uniform_lattice_bound_1 K S n ≤
      ∑' n, derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt M n / Real.log n) t n := by
  have hK := dedekind_log_series_summable K t ht
  have hM := dedekind_log_series_summable M t ht
  have hE : Summable (derivation_residue_set (fun n ↦ eventually_common_zero_condition K S n / Real.log n) t) :=
    Summable.of_nonneg_of_le (normalized_series_term_nonneg K S t) (log_term_le_lattice_majorant K S t ht.le) (lattice_majorant_summable K S)
  have h_loc_9518 := hasSum_le (log_term_le_lattice_majorant K S t ht.le) hE.hasSum (lattice_majorant_summable K S).hasSum
  have h_loc_5629 : ∀ n, d * (derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt K n / Real.log n) t n -
      derivation_residue_set (fun n ↦ eventually_common_zero_condition K S n / Real.log n) t n) ≤
      derivation_residue_set (fun n ↦ DedekindSeries.number_field_von_mangoldt M n / Real.log n) t n := by
    intro n
    unfold derivation_residue_set
    split_ifs with hn
    · simp
    · calc d * (DedekindSeries.number_field_von_mangoldt K n / Real.log n / (n : ℝ) ^ t -
            eventually_common_zero_condition K S n / Real.log n / (n : ℝ) ^ t) =
            d * (DedekindSeries.number_field_von_mangoldt K n - eventually_common_zero_condition K S n) / Real.log n / (n : ℝ) ^ t := by ring
        _ ≤ DedekindSeries.number_field_von_mangoldt M n / Real.log n / (n : ℝ) ^ t :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h n)
            (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) t)
  have hsum := hasSum_le h_loc_5629 ((hK.hasSum.sub hE.hasSum).mul_left d) hM.hasSum
  have hmul := mul_le_mul_of_nonneg_left h_loc_9518 hd
  rw [mul_sub] at hsum
  linarith

private lemma tendsto_scaled_norm_dedekind_zeta (L : Type) [Field L] [NumberField L] :
    Tendsto (fun s : ℝ ↦ (s - 1) * ‖dedekindZeta L s‖) (𝓝[>] 1) (𝓝 (dedekindZeta_residue L)) := by
  have h1 := (tendsto_sub_one_mul_dedekindZeta_nhdsGT L).norm
  rw [Complex.norm_of_nonneg (dedekindZeta_residue_pos L).le] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  have hc : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, hc, Complex.norm_of_nonneg (by linarith)]

theorem dedekind_degree_sub_bad_primes (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (h : ∀ n : ℕ, (Module.finrank K M : ℝ) * (DedekindSeries.number_field_von_mangoldt K n -
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      DedekindSeries.number_field_von_mangoldt M n) :
    Module.finrank K M = 1 := by
  have exists_normalized_moment_derivative : 0 < Module.finrank K M := Module.finrank_pos
  by_contra eva_108
  obtain ⟨C, hC, hineq⟩ : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < t →
      C * ‖dedekindZeta K t‖ ^ Module.finrank K M ≤ ‖dedekindZeta M t‖ := by
    refine ⟨Real.exp (-((Module.finrank K M : ℝ) * ∑' n, exists_uniform_lattice_bound_1 K S n)), Real.exp_pos _,
      fun t ht ↦ ?_⟩
    rw [dedekind_log_term_bound K t ht, dedekind_log_term_bound M t ht, ← Real.exp_nat_mul,
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [addition_formula_derivatives K M S _ (Nat.cast_nonneg _) h t ht])
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank K M = m + 2 := ⟨Module.finrank K M - 2, by omega⟩
  rw [hm] at hineq
  have hA : Tendsto (fun s : ℝ ↦ C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2)) (𝓝[>] 1)
      (𝓝 (C * dedekindZeta_residue K ^ (m + 2))) := ((tendsto_scaled_norm_dedekind_zeta K).pow _).const_mul _
  have hB : Tendsto (fun s : ℝ ↦ (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖)) (𝓝[>] 1)
      (𝓝 (0 * dedekindZeta_residue M)) := by
    refine Tendsto.mul ?_ (tendsto_scaled_norm_dedekind_zeta M)
    have hc : Continuous (fun s : ℝ ↦ (s - 1) ^ (m + 1)) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have exi_115 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2) ≤
      (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (1 : ℝ) < s := hs
    have h0 : 0 ≤ (s - 1) ^ (m + 2) := pow_nonneg (by linarith) _
    calc C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2) =
          (s - 1) ^ (m + 2) * (C * ‖dedekindZeta K s‖ ^ (m + 2)) := by rw [mul_pow]; ring
      _ ≤ (s - 1) ^ (m + 2) * ‖dedekindZeta M s‖ := mul_le_mul_of_nonneg_left (hineq s hs') h0
      _ = (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖) := by ring
  have hle := le_of_tendsto_of_tendsto hA hB exi_115
  have hpos : 0 < C * dedekindZeta_residue K ^ (m + 2) :=
    mul_pos hC (pow_pos (dedekindZeta_residue_pos K) _)
  rw [zero_mul] at hle
  linarith

end

end is_admissible_shift
end Deduction_1
