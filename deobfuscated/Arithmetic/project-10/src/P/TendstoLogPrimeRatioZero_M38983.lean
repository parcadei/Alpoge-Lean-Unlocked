module

public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.PrimeResidueDistribution
variable {R : UltrafilterScale}

theorem exists_prime_dvd_of_abs_lt_one {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.prime_scale_filter, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendsto_fst_ultrafilter.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem prime_power_residue_mono {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → prime_residue_family} {E}
    (h : @UltrafilterScale.prime_power_residue_family_condition R σ _ d Z E) : @UltrafilterScale.prime_power_residue_family_condition R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem tendsto_log_prime_ratio_zero :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.prime_scale_filter (𝓝 0) := by
  have blo_104 := UltrafilterScale.index_tendsto_at_top.comp R.tendsto_fst_ultrafilter
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp blo_104
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [blo_104.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [blo_104.eventually_ge_atTop 1, FinitePrimeMeasures.eventually_prime_scale_bound (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem tendsto_prime_local_height {D : ∀ p : ℕ × Nat.Primes, characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.prime_scale_filter, Loc (D p))
    (h : (fun p => thi_100 fun ω => D p ω ≠ 0) =O[R.prime_scale_filter] fun p => 1 / R.J p.1) :
    Tendsto (fun p => PrimeLocalAnalysis.H (D p)) R.prime_scale_filter (𝓝 0) := by
  have small : Tendsto (fun p => thi_100 fun ω => D p ω ≠ 0) R.prime_scale_filter (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (UltrafilterScale.index_tendsto_at_top.comp R.tendsto_fst_ultrafilter))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (thi_100 fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.prime_scale_filter (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendsto_log_prime_ratio_zero.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => PrimeLocalAnalysis.entropy_nonneg _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using PrimeLocalAnalysis.entropy_le_bin_entropy_add_mul_log hp 0

theorem prime_error_difference_tendsto_zero {Z : Unit → prime_residue_family} {E E'} (h : R.prime_power_residue_family_condition Z E) (h' : R.prime_power_residue_family_condition Z E') :
    Tendsto (fun p => PrimeLocalAnalysis.H fun ω => E p () ω - E' p () ω) R.prime_scale_filter (𝓝 0) := by
  refine tendsto_prime_local_height ((h.1.and h'.1).mono fun p hp => (hp.1.1.exi_114 hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine FinitePrimeMeasures.is_big_o_of_nonneg_of_eventually_le (h.2.add h'.2) (fun _ => FinitePrimeMeasures.frame_weight_nonneg _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end Ari_102.number_field_zeta_condition.PrimeResidueDistribution
