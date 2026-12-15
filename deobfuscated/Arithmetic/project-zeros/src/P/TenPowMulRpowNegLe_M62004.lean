module
public import P.BilinearOperationBound_M26065

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeFiberMeasure
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem siegel_scale_estimate_congr_uniform {τ' e : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp h_arg_1564 : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : siegel_scale_estimate sc τ' y yp e) (heq : ∀ P E, siegel_uniformization_1 E → yp P E = h_arg_1564 P E) : siegel_scale_estimate sc τ' y h_arg_1564 e :=
  fun X hX => indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hτ => by
    rw [← heq P E hE]
    exact hP E hE hτ

theorem siegel_scale_estimate_congr_on {τ' e : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp h_arg_1564 : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : siegel_scale_estimate sc τ' y yp e) (heq : ∀ P ∈ sc.ω.S, h_arg_1564 P = yp P) : siegel_scale_estimate sc τ' y h_arg_1564 e :=
  fun X hX => indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (h X hX) le_rfl fun P hP hQ => by
    rw [heq P hP]
    exact hQ

theorem siegel_scale_estimate_mono {τ' e e' : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : siegel_scale_estimate sc τ' y yp e) (he : e ≤ e') : siegel_scale_estimate sc τ' y yp e' :=
  fun X hX => indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (h X hX) he fun P _ hQ E hE hτ => (hQ E hE hτ).trans he

theorem ten_pow_mul_rpow_neg_le {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hba : b ≤ a) {k : ℕ}
    (hk : (k : ℝ) ≤ 5000 * (a - b)) : (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (-b) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ k ≤ T ^ (a - b) := by
    calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (10 : ℝ) ^ (5000 * (a - b)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ (a - b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow (by positivity) hT (by linarith)
  calc (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (a - b) * T ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg adj_101.le _)
    _ = T ^ (-b) := by
        rw [← Real.rpow_add adj_101]
        ring_nf

theorem neg_mul_error_le_rpow_1 {Θ : ℝ} (hΘ : 1 ≤ Θ) {N : ℕ} (h : Θ ^ (729 * N) ≤ sc.T) : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ Θ ^ (-(N : ℝ)) := by
  have h_le_3767 : 0 < Θ := by linarith
  have hpos : 0 < Θ ^ (729 * N) := by positivity
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ (729 * N)) ^ (-((1 / 3 : ℝ) ^ 6)) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by norm_num)
    _ = Θ ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le]
        push_cast
        ring_nf

theorem inverse_scale_error_bounds_1 (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ∧
      1 / sc.T ≤ 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h1 := ten_pow_mul_rpow_neg_le (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := 1 / 400) (by norm_num) (by norm_num)
  have h2 := ten_pow_mul_rpow_neg_le (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  rw [pow_one] at h1 h2
  have h5 : sc.T ^ (-(1 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  rw [Real.rpow_neg adj_101.le, Real.rpow_one] at h5
  have h_le_825 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by positivity
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  refine ⟨h1, h2, ?_⟩
  rw [one_div]
  linarith

theorem nested_error_le_scale_error (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Z x : ℝ} {r : ℕ} (h_loc_6922 : Z ≤ sc.T ^ (1 / 1000 : ℝ)) (h_linIndep_34 : (r : ℝ) ≤ Z)
    (hx0 : 0 ≤ x) (h_loc_21712 : x ≤ Z) : 2 * (((10 * r : ℝ≥0) : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * x)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_diff : 0 ≤ Z := hr0.trans h_linIndep_34
  have hZ2 : Z ^ 2 ≤ sc.T ^ (1 / 500 : ℝ) := by
    calc Z ^ 2 ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ h_diff h_loc_6922 2
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_mul_natCast adj_101.le]; norm_num
  have h_le_335 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
  have h_loc_6512 : sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) = sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by
    rw [← Real.rpow_add adj_101]
    norm_num
  have hfin := ten_pow_mul_rpow_neg_le (k := 2) hT.1 (a := 1 / 3 - 1 / 500) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  have hm : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := by positivity
  have hp : 0 ≤ sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by positivity
  have hrx : (r : ℝ) * x ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul h_linIndep_34 h_loc_21712 hx0 h_diff
  have key : 2 * (((10 * r : ℝ≥0) : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * x)) = 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) := by
    rw [h_le_335]
    push_cast
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_right (hrx.trans hZ2) hm
  calc 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) ≤ 20 * (sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ))) := by
        linarith
    _ = 20 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by rw [h_loc_6512]
    _ ≤ (10 : ℝ) ^ 2 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := hfin
    _ = prime_power_residue_family_condition.neg_mul_error_bound sc 6 := rfl

theorem scale_le_prime_parameter {c : ℕ} {g : FiniteSetWithZeroAndFinset} (hW : AdmissibleScale c sc g sc.T) (hc : 2 ≤ c) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    {ϖ : ℝ≥0} {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) :
    sc.T ≤ (ϖ : ℝ) ∧ (ϖ : ℝ) ≤ sc.G ∧ ∃ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 4 := by
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, h_loc_12435, h_loc_22088, -, -, -, -, -⟩ := hW
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_2083).trans hG
  have h_loc_8597 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast le_trans (Nat.le_add_right _ _) hK
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have h_le_7712 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_loc_8597 g.inv_sq_pos.le)).trans h_loc_12435
  have h_le_4122 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ pol_110 hc).trans h_loc_22088
  have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right (by linarith) h_le_5400
  have h_loc_10516 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_22210 adj_101.le
  have h_le_632 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_loc_12198 : (ϖ : ℝ) ≤ sc.G := by
    have hb : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_7712 (by linarith)
    have h_loc_21736 := (pow_le_pow_right₀ h_mem_2083 (by omega : 1 ≤ c)).trans hG
    rw [pow_one] at h_loc_21736
    rw [hϖ]
    linarith
  refine ⟨h_le_632, h_loc_12198, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (ϖ : ℝ) * sc.G ^ 2)
  have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_loc_12198 (sq_nonneg sc.G)
    exact this.trans (le_of_eq (by ring))
  have lift_compatibility_1 : 1 ≤ sc.G ^ 3 := one_le_pow₀ continuous_matrix_eq
  have h_le_50 : (100 : ℝ) ≤ sc.G := le_trans h_loc_22210 sc.cubic_splitting_bound
  have h4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right h_le_50 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
  linarith

theorem lt_prime_of_le_scale {c : ℕ} {g : FiniteSetWithZeroAndFinset} (hW : AdmissibleScale c sc g sc.T) (hc : 1 ≤ c) {r : ℕ} (hr : (r : ℝ) ≤ sc.T) :
    ∀ P ∈ sc.ω.S, r < (P : ℕ) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, -, h_loc_22088, h_le_6179, -, hlo, h_loc_5707, -⟩ := hW
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_8613 := pow_le_pow_right₀ h_mem_2083 hc
  rw [pow_one] at h_le_8613
  have h_le_2001 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_loc_19221 : (r : ℝ) ≤ sc.lo := by linarith
  intro P hP
  have h2 := (h_loc_5707 P hP).1
  have h3 : r ≤ ⌊sc.lo⌋₊ := by
    have : (r : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by rw [← hlo]; exact h_loc_19221
    exact_mod_cast this
  omega

theorem neg_rpow_add_five_le {Θ : ℝ} (h_loc_18083 : 100 ≤ Θ) (A : ℕ) :
    1000 * Θ ^ (-((A + 5 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) ∧ Θ ^ (-(A : ℝ)) ≤ 1 := by
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have hu0 : 0 ≤ Θ ^ (-(A : ℝ)) := by positivity
  have wed_100 : Θ ^ (-((A + 5 : ℕ) : ℝ)) = Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹ := by
    rw [show (-((A + 5 : ℕ) : ℝ)) = -(A : ℝ) + -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add h_le_3767, Real.rpow_neg h_le_3767.le ((5 : ℕ) : ℝ), Real.rpow_natCast]
  have h_le_1837 : (1000 : ℝ) ≤ Θ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_18083 5)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith)⟩
  rw [wed_100]
  calc 1000 * (Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹) = Θ ^ (-(A : ℝ)) * (1000 / Θ ^ 5) := by ring
    _ ≤ Θ ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_le_1837) hu0
    _ = Θ ^ (-(A : ℝ)) := mul_one _

end ExtendedRiemannHypothesis_1.Full_1.PrimeFiberMeasure
