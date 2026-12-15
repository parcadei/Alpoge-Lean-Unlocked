module
public import P.SmallRangeSequence_M63347
import P.IntegralBlockFormInjective_M84051
import P.TranscendentalSecondCoordinate_M78494
import P.EventuallyLambdaPos_M94976

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidues_6
open number_field_zeta_condition MetricCone

theorem weight_integral_eq_double_sum (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : number_field_zeta_condition.paired_integrals_eq_diagonal n κ a = number_field_zeta_condition.paired_integrals_eq_diagonal n 1 a * κ := by
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem norm_sq_eq_gram_sum {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : IndependentSumAdditivity ζ κ κ₁ l) {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    isi_100 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * sum_100 σ n 1 x y * a y) * κ := by
  rw [← pairing_self_eq_norm_sq, h.gram E a a hE]
  simp only [Finset.sum_mul, PrimeResidueDistribution.exists_nonzero_eval_factor σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem uniform_approximation_bound {ζ ζ' : IndependentSum W n} {κ κ' e δ r : ℝ} {α γ : σ} (eva_108 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (mab_100 : ∀ E : σ → characteristic_locus → ZMod (p ^ n), (siegel_uniformization_1 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → characteristic_locus → ZMod (p ^ n), (siegel_uniformization_1 fun ω α => E α ω) → isi_100 (ζ E a) ≤ r)
    (h : independent_sum_pair_condition ζ κ α γ a k e) :
    independent_sum_pair_condition ζ' κ' α γ a k (e + (number_field_zeta_condition.paired_integrals_eq_diagonal n 1 (fun j => a (α, j)) - number_field_zeta_condition.paired_integrals_eq_diagonal n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, siegel_uniformization_1 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using ResidueIntegration_1.siegel_uniformization_unit_shear hE eva_108 isUnit_one (N v)
  have test := ResidueIntegration_1.siegel_uniformization_unit_shear hE eva_108 hβ χ
  have inj : Function.Injective fun v => residue_point_over_closure (reduce_mod_prime (N v)) := ResidueIntegration_1.injective_of_injective_mod.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (mab_100 E hE)
  have hr : 0 ≤ r := (matrix_norm_nonneg _).trans (size E hE)
  have valuation_condition_add_log : ∀ E : σ → characteristic_locus → ZMod (p ^ n), (siegel_uniformization_1 fun ω α => E α ω) → isi_100 (ζ' E a) ≤ isi_100 (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [mab_100 E hE, show dist (ζ E a) 0 = isi_100 (ζ E a) from rfl])
  obtain ⟨exists_eval_growth_lipschitz, bound⟩ := interpolate_dist_and_size_le W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (residue_point_over_closure s)
  have h_loc_17669 := exists_eval_growth_lipschitz.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (mab_100 _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_loc_17669 bound'
  set h := perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (residue_point_over_closure s)
  set h' := perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (residue_point_over_closure s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : matrix_family_bilinear_form h w - matrix_family_bilinear_form h w' ≤ k * r * δ := (pairing_sub_le_dist_mul_norm h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ mab_100 _ test) dist_nonneg (by positivity))
  have second : matrix_family_bilinear_form w' h - matrix_family_bilinear_form w' h' ≤ (r + δ) * (k * δ) := (pairing_sub_le_dist_mul_norm w' h h').trans
    (mul_le_mul ((valuation_condition_add_log _ test).trans (by linarith [size _ test])) h_loc_17669 dist_nonneg (by positivity))
  have square : isi_100 (ζ' E a) ^ 2 ≤ isi_100 (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (matrix_norm_nonneg _) (valuation_condition_add_log E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [matrix_family_pairing_comm w' h, matrix_family_pairing_comm w' h'] at second
  rw [weight_integral_eq_double_sum n κ, weight_integral_eq_double_sum n κ] at main
  rw [weight_integral_eq_double_sum n κ', weight_integral_eq_double_sum n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : UltrafilterScale} (S : ResidueDerivationData R) {ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (S.A.res p.2) R.n}

abbrev prime_independent_family (ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.prime_scale_filter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), siegel_uniformization_1 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem uniform_norm_le_scale {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.prime_scale_filter,
    ∀ E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n), (siegel_uniformization_1 fun ω α => E α ω) → isi_100 (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.limit_value.comp R.tendsto_fst_ultrafilter).const_mul g).eventually_le_const (lt_add_one _), S.moment_bounds_of_normalization,
    PrimeResidueDistribution.eventually_lambda_pos (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← norm_sq_eq_gram_sum hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem prime_scale_weight_estimate {valuation_specialization_of_integral_generator : ℕ → ℝ} (lim : Tendsto (fun i => valuation_specialization_of_integral_generator i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (mab_100 : prime_independent_family S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (eva_108 : α ≠ γ) (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.prime_scale_filter, independent_sum_pair_condition (ζ p) (valuation_specialization_of_integral_generator p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := uniform_norm_le_scale S a
  set t := ∑ q, (a q : ℝ)
  set m := number_field_zeta_condition.paired_integrals_eq_diagonal R.n 1 (fun j => a (α, j)) - number_field_zeta_condition.paired_integrals_eq_diagonal R.n 1 fun j => a (γ, j)
  have analytic_coordinates_of_denominator_ne_zero : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const analytic_coordinates_of_denominator_ne_zero).and self_mem_nhdsWithin).exists
  have local_log_height := ((S.limit_value.sub lim).const_mul m).comp R.tendsto_fst_ultrafilter
  rw [sub_self, mul_zero] at local_log_height
  filter_upwards [S.stable_lift_of_fibre_and_high α γ a k _ eva_108 ha analytic_coordinates_of_denominator_ne_zero, mab_100 x hx, size, local_log_height.eventually_le_const analytic_coordinates_of_denominator_ne_zero, PrimeResidueDistribution.eventually_lambda_pos (S := S)]
    with p padic_complex_valuation_partial_deriv mab_100 size local_log_height pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (uniform_approximation_bound eva_108 (fun E => mab_100 E a) size padic_complex_valuation_partial_deriv E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at local_log_height
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem single_coordinate_dist_limit (mab_100 : prime_independent_family S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [mab_100 ε hε, hE] with p mab_100 hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (mab_100 (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem residue_character_reduction (mab_100 : prime_independent_family S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (single_coordinate_dist_limit mab_100 hE j))

end Ari_102.Pri_101.PrimeResidues_6
