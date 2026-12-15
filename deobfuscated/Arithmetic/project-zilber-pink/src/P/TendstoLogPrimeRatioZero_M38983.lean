module
public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.PrimeResidueDistribution
variable {R : UltrafilterScale}

theorem exists_prime_dvd_of_abs_lt_one {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.prime_scale_filter, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra eva_108
  obtain ⟨p, hp, hq⟩ :=
    ((R.tendsto_fst_ultrafilter.eventually (Ultrafilter.eventually_not.2 eva_108)).and h).exists
  exact hp ⟨p.2, hq⟩

theorem prime_power_residue_mono {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → prime_residue_family} {E}
    (h : @UltrafilterScale.prime_power_residue_family_condition R σ _ d Z E) : @UltrafilterScale.prime_power_residue_family_condition R σ _ d' Z E := by
  obtain rfl := Subsingleton.elim d d'
  exact h

theorem tendsto_log_prime_ratio_zero :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.prime_scale_filter (𝓝 0) := by
  have blo_104 := UltrafilterScale.index_tendsto_at_top (R := R)
  have h_mem_156 : Tendsto (fun i => R.n * (Real.log (2 * R.J i ^ 10) / R.J i))
      (R.U : Filter ℕ) (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp blo_104
    have h2 : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop blo_104
    refine Tendsto.congr' ?_ (by simpa using (h2.add (hl.const_mul 10)).const_mul (R.n : ℝ))
    filter_upwards [blo_104.eventually_gt_atTop 0] with i hi
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    ring
  have hmem : ∀ᶠ p in R.prime_scale_filter, (p.2 : ℕ) ∈ R.exists_group_factorization p.1 :=
    R.eventually_prime_pair_iff.2 (R.eventually_mem_factorization.mono fun _ hp _ => hp)
  refine squeeze_zero' ?_ ?_ (h_mem_156.comp R.tendsto_fst_ultrafilter)
  · filter_upwards [R.tendsto_fst_ultrafilter.eventually (blo_104.eventually_gt_atTop 0)] with p hp
    exact div_nonneg (Real.log_natCast_nonneg _) hp.le
  · filter_upwards [hmem, R.tendsto_fst_ultrafilter.eventually (blo_104.eventually_ge_atTop 1)] with p hp h1
    have hP := (R.mem_exp_cover_of_bounds hp h1).2.2.1
    have hpos : (0 : ℝ) < (p.2 : ℕ) := by exact_mod_cast p.2.2.pos
    simp only [Function.comp_apply]
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log hpos hP) (by linarith)) (Nat.cast_nonneg _)

theorem tendsto_prime_local_height {D : ∀ p : ℕ × Nat.Primes, characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.prime_scale_filter, Loc (D p))
    (h : (fun p => thi_100 fun ω => D p ω ≠ 0) =O[R.prime_scale_filter] fun p => 1 / R.J p.1) :
    Tendsto (fun p => PrimeLocalAnalysis.H (D p)) R.prime_scale_filter (𝓝 0) := by
  have h_loc_16021 : Tendsto (fun p : ℕ × Nat.Primes => 1 / R.J p.1) R.prime_scale_filter (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((UltrafilterScale.index_tendsto_at_top (R := R)).comp R.tendsto_fst_ultrafilter)
  have hε : Tendsto (fun p => thi_100 fun ω => D p ω ≠ 0) R.prime_scale_filter (𝓝 0) := h.trans_tendsto h_loc_16021
  have exh_100 : Tendsto (fun p => (thi_100 fun ω => D p ω ≠ 0) * Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ))
      R.prime_scale_filter (𝓝 0) := by
    refine (h.mul (isBigO_refl
      (fun p : ℕ × Nat.Primes => Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ)) _)).trans_tendsto ?_
    exact (tendsto_log_prime_ratio_zero (R := R)).congr fun p => by ring
  have hsum := ((Real.binEntropy_continuous.tendsto 0).comp hε).add exh_100
  rw [Real.binEntropy_zero, zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun p => PrimeLocalAnalysis.entropy_nonneg _) ?_ hsum
  filter_upwards [l] with p hp
  have hF := PrimeLocalAnalysis.entropy_le_bin_entropy_add_mul_log hp 0
  rw [ZMod.card] at hF
  exact hF

theorem prime_error_difference_tendsto_zero {Z : Unit → prime_residue_family} {E E'} (h : R.prime_power_residue_family_condition Z E) (h' : R.prime_power_residue_family_condition Z E') :
    Tendsto (fun p => PrimeLocalAnalysis.H fun ω => E p () ω - E' p () ω) R.prime_scale_filter (𝓝 0) := by
  refine tendsto_prime_local_height ?_ ?_
  · filter_upwards [h.1, h'.1] with p hp hp'
    exact (hp.1.exi_114 hp'.1).comp fun x => x.1 () - x.2 ()
  refine (isBigO_of_le _ fun p => ?_).trans (h.2.add h'.2)
  have hle : (thi_100 fun ω => E p () ω - E' p () ω ≠ 0) ≤
      (thi_100 fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)) +
        thi_100 fun ω => ∃ α, E' p α ω ≠ (Z α p.1 ω : ZMod _) := by
    refine (measureReal_mono fun ω (hω : E p () ω - E' p () ω ≠ 0) => ?_).trans
      (measureReal_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
    exact hω (by rw [hn.1 (), hn.2 (), sub_self])
  have h0 : ∀ A : characteristic_locus → Prop, 0 ≤ thi_100 A := fun _ => measureReal_nonneg
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact hle

end Ari_102.number_field_zeta_condition.PrimeResidueDistribution
