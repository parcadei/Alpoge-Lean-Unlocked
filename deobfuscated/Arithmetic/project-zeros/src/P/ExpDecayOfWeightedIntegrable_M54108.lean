module

public import P.GaloisPrimeWeight_M29208
public import P.PrimeSeriesRegularPartAtOne_M97673

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology NumberField

theorem exp_decay_of_weighted_integrable {S : ℝ → ℝ} {L : NNReal} {ℓ σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (hσ : 0 ≤ σ)
    (hint : IntegrableOn (fun t => |S t - ℓ| * rexp (σ * t)) (Set.Ioi 0)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |S t - ℓ| ≤ C * rexp (-(σ / 2) * t) := by
  set f : ℝ → ℝ := fun t => |S t - ℓ| * rexp (σ * t) with hf
  set I : ℝ := ∫ u in Set.Ioi (0 : ℝ), f u with hI
  set K : ℝ := (L : ℝ) + 1 with hK
  have h_loc_13761 : 0 < K := by positivity
  have eq_zero_of_rat_mul_integral : ∀ u, 0 ≤ f u := fun u => mul_nonneg (abs_nonneg _) (exp_pos _).le
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun u _ => eq_zero_of_rat_mul_integral u
  refine ⟨Real.sqrt (4 * K * I), fun t ht => ?_⟩
  set m : ℝ := |S t - ℓ| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  set h : ℝ := m / (2 * K) with hh
  have log_height_linear_family : 0 ≤ h := div_nonneg hm0 (by positivity)
  have hei_109 : ∀ u ∈ Set.Ioc t (t + h), m / 2 * rexp (σ * t) ≤ f u := by
    intro u hu
    have hu0 : u ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (ht.trans hu.1.le)
    have hd := hS.dist_le_mul u hu0 t (Set.mem_Ici.2 ht)
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)] at hd
    have hLK : (L : ℝ) * (u - t) ≤ K * (u - t) := by
      have : 0 ≤ u - t := (sub_pos.2 hu.1).le
      nlinarith
    have h_le_4577 : K * (u - t) ≤ m / 2 := by
      have h1 : u - t ≤ h := by linarith [hu.2]
      calc K * (u - t) ≤ K * h := mul_le_mul_of_nonneg_left h1 h_loc_13761.le
        _ = m / 2 := by rw [hh]; field_simp
    have h_loc_16003 : m ≤ |S u - ℓ| + |S u - S t| := by
      rw [hm]
      calc |S t - ℓ| = |(S u - ℓ) - (S u - S t)| := by ring_nf
        _ ≤ |S u - ℓ| + |S u - S t| := abs_sub _ _
    have hdist : m / 2 ≤ |S u - ℓ| := by linarith
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : rexp (σ * t) ≤ rexp (σ * u) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.1.le hσ)
    exact mul_le_mul hdist parabolic_lie_automorphism_exp_of_nilpotent_ad (exp_pos _).le (abs_nonneg _)
  have hsub : Set.Ioc t (t + h) ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_of_le_of_lt ht hu.1
  have has_independent_restrictions := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc
    (by simp [Real.volume_Ioc]) hei_109 (hint.mono_set hsub)
  have hvol : volume.real (Set.Ioc t (t + h)) = h := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol] at has_independent_restrictions
  have hle : ∫ u in Set.Ioc t (t + h), f u ≤ I :=
    setIntegral_mono_set hint (Eventually.of_forall fun u => eq_zero_of_rat_mul_integral u)
      (Eventually.of_forall hsub)
  set e : ℝ := rexp (σ * t) with he
  have he0 : 0 < e := exp_pos _
  have hsq : m ^ 2 * e ≤ 4 * K * I := by
    have h1 : m / 2 * e * h ≤ I := has_independent_restrictions.trans hle
    have h2 : m / 2 * e * h * (4 * K) = m ^ 2 * e := by
      rw [hh]; field_simp; ring
    nlinarith
  have h_le_3087 : (rexp (-(σ / 2) * t)) ^ 2 = e⁻¹ := by
    rw [← Real.exp_nat_mul, he, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have analytic_geometry : 0 ≤ Real.sqrt (4 * K * I) * rexp (-(σ / 2) * t) :=
    mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le
  refine (pow_le_pow_iff_left₀ hm0 analytic_geometry two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), h_le_3087, ← div_eq_mul_inv, le_div_iff₀ he0]
  exact hsq

end com_125
