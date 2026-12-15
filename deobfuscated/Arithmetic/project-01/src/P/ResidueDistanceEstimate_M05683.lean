module

public import P.DistLeOfRareResidueError_M51086
public import P.FinitePolynomialSystemEstimate_M61676

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeResidues_4
variable {R : UltrafilterScale} (S : ResidueDerivationData R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family}
  (E : ∀ p : ℕ × Nat.Primes, σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev local_integer_parameter (u : ℤ) : S.local_approximation_bound := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev local_pair_bound (s₁ s₂ : prime_measure_index_1) : S.local_approximation_bound := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : prime_measure_index_1}

theorem equivariant_row_update (hE : R.prime_power_residue_family_condition Z E) (eva_108 : α ≠ γ) (u : ℤ) :
    R.prime_power_residue_family_condition (Function.update Z α (Z α + (fun _ => u : prime_measure_index_1) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.finite_polynomial_system_estimate eva_108 (β := 1) (χ := fun _ => u) (UltrafilterScale.finite_family_count_const 1) (.of_forall fun _ => one_ne_zero)

theorem eventually_dist_and_weight_le_sum (hN : Function.Injective N) (u u' : Fin k → S.local_approximation_bound) (s₁ s₂ : prime_measure_index_1) : ∀ᶠ p in R.prime_scale_filter,
    dist (growth_sub_sq_le_sub_dist_sq N u s₁ s₂ p) (growth_sub_sq_le_sub_dist_sq N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      MetricCone.isi_100 (growth_sub_sq_le_sub_dist_sq N u s₁ s₂ p) ≤ ∑ v, MetricCone.isi_100 (u v p) :=
  (eventually_injective_mod_prime R hN).mono fun p hp =>
    interpolate_dist_and_size_le (S.A.res p.2).mass p.2 (injective_of_injective_mod.comp hp) (fun v => u v p) (fun v => u' v p) (residue_point_over_closure (finsum_over_fiber_eq_base_add_ite s₁ s₂ p))

theorem residue_distance_estimate (hE : R.prime_power_residue_family_condition Z E) (eva_108 : α ≠ γ) (hN : Function.Injective N) (h₂ : R.finite_family_count_condition s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.prime_scale_filter,
    MetricCone.isi_100 (growth_sub_sq_le_sub_dist_sq N (fun v => local_integer_parameter S E α γ w (N v)) s₁ s₂ p) ≤ k * MetricCone.isi_100 (local_pair_bound S E α γ w s₁ s₂ p) := by
  filter_upwards [eventually_dist_and_weight_le_sum S hN (fun v => local_integer_parameter S E α γ w (N v)) 0 s₁ s₂, S.moment_bounds_of_normalization,
    eventually_all.2 fun v => (equivariant_row_update hE eva_108 (N v)).1, (hE.finite_polynomial_system_estimate eva_108 (χ := s₁) h₂ unit).1] with p exists_eval_growth_lipschitz zeta node point
  refine exists_eval_growth_lipschitz.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => metric_cone_of_uniformizations zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem eventually_ratio_approximation (hn : 0 < R.n) (hE : R.prime_power_residue_family_condition Z E) (eva_108 : α ≠ γ) (hN : Function.Injective N)
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.finite_family_count_condition s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.prime_scale_filter,
    k * MetricCone.isi_100 (local_pair_bound S E α γ w s₁ s₂ p) ^ 2 -
        (paired_integrals_eq_diagonal R.n (S.valuation_specialization_of_integral_generator p.1) (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n (S.valuation_specialization_of_integral_generator p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      MetricCone.matrix_family_bilinear_form (growth_sub_sq_le_sub_dist_sq N (fun v => local_integer_parameter S E α γ w (N v)) s₁ s₂ p) (local_pair_bound S E α γ w s₁ s₂ p) := by
  filter_upwards [S.stable_lift_of_fibre_and_high α γ w k ε eva_108 hw hε, S.moment_bounds_of_normalization, hE.1, (hE.finite_polynomial_system_estimate eva_108 (χ := s₁) h₂ unit).1,
    eventually_injective_mod_prime R hN, eventually_ne_zero_mod_prime h₂ unit, R.eventually_prime_not_dvd s₂ h₂ unit] with p c2 zeta eventually_norm_sub_fderiv_le_second_variable point inj ne padic_norm_le_of_dvd
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 padic_norm_le_of_dvd).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (finsum_over_fiber_eq_base_add_ite s₁ s₂ p) eventually_norm_sub_fderiv_le_second_variable
    (by simpa only [reduce_mod_prime_int_cast hn] using inj) isUnit
    (by rw [reduce_mod_prime_int_cast hn, reduce_mod_prime_int_cast hn, div_mul_cancel₀ _ ne])
  simp only [reduce_mod_prime_int_cast hn] at bound
  rwa [metric_cone_of_uniformizations zeta point eventually_norm_sub_fderiv_le_second_variable w]

end Ari_102.number_field_zeta_condition.PrimeResidues_4
