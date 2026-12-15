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
  S.ζ p (Function.update (E p) α fun ω =>
    (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : prime_measure_index_1}

theorem equivariant_row_update (hE : R.prime_power_residue_family_condition Z E) (eva_108 : α ≠ γ) (u : ℤ) :
    R.prime_power_residue_family_condition (Function.update Z α (Z α + (fun _ => u : prime_measure_index_1) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa using hE.finite_polynomial_system_estimate eva_108 (β := 1) (UltrafilterScale.finite_family_count_const 1) (.of_forall fun _ => one_ne_zero)
    (χ := fun _ => u)

theorem eventually_dist_and_weight_le_sum (hN : Function.Injective N) (u u' : Fin k → S.local_approximation_bound) (s₁ s₂ : prime_measure_index_1) :
    ∀ᶠ p in R.prime_scale_filter, dist (growth_sub_sq_le_sub_dist_sq N u s₁ s₂ p) (growth_sub_sq_le_sub_dist_sq N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      MetricCone.isi_100 (growth_sub_sq_le_sub_dist_sq N u s₁ s₂ p) ≤ ∑ v, MetricCone.isi_100 (u v p) := by
  filter_upwards [eventually_injective_mod_prime R hN] with p inj
  exact interpolate_dist_and_size_le (S.A.res p.2).mass p.2 (injective_of_injective_mod.comp inj) _ _ _

theorem residue_distance_estimate (hE : R.prime_power_residue_family_condition Z E) (eva_108 : α ≠ γ) (hN : Function.Injective N) (h₂ : R.finite_family_count_condition s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.prime_scale_filter,
    MetricCone.isi_100 (growth_sub_sq_le_sub_dist_sq N (fun v => local_integer_parameter S E α γ w (N v)) s₁ s₂ p) ≤
      k * MetricCone.isi_100 (local_pair_bound S E α γ w s₁ s₂ p) := by
  filter_upwards [eventually_dist_and_weight_le_sum S hN (fun v => local_integer_parameter S E α γ w (N v)) 0 s₁ s₂, S.moment_bounds_of_normalization,
    (hE.finite_polynomial_system_estimate eva_108 h₂ unit (χ := s₁)).1, eventually_all.2 fun v => (equivariant_row_update hE eva_108 (N v)).1]
    with p exists_eval_growth_lipschitz hζ exists_ad_nilpotent_eigenvector_of_row_pairings wed_100
  simpa [fun v => metric_cone_of_uniformizations hζ (wed_100 v) exists_ad_nilpotent_eigenvector_of_row_pairings w] using exists_eval_growth_lipschitz.2

theorem eventually_ratio_approximation (hn : 0 < R.n) (hE : R.prime_power_residue_family_condition Z E) (eva_108 : α ≠ γ) (hN : Function.Injective N)
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.finite_family_count_condition s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.prime_scale_filter,
    k * MetricCone.isi_100 (local_pair_bound S E α γ w s₁ s₂ p) ^ 2 - (paired_integrals_eq_diagonal R.n (S.valuation_specialization_of_integral_generator p.1) (fun j => w (α, j)) -
        paired_integrals_eq_diagonal R.n (S.valuation_specialization_of_integral_generator p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.matrix_family_bilinear_form
      (growth_sub_sq_le_sub_dist_sq N (fun v => local_integer_parameter S E α γ w (N v)) s₁ s₂ p) (local_pair_bound S E α γ w s₁ s₂ p) := by
  filter_upwards [S.stable_lift_of_fibre_and_high α γ w k ε eva_108 hw hε, S.moment_bounds_of_normalization, hE.1, eventually_injective_mod_prime R hN,
    (hE.finite_polynomial_system_estimate eva_108 h₂ unit (χ := s₁)).1, eventually_ne_zero_mod_prime h₂ unit, FinitePrimeMeasures.eventually_is_unit_prime_power h₂ unit]
    with p bound hζ hu inj exists_ad_nilpotent_eigenvector_of_row_pairings ne h_arg_2824
  simpa [reduce_mod_prime_int_cast hn, metric_cone_of_uniformizations hζ exists_ad_nilpotent_eigenvector_of_row_pairings hu w] using bound (E p) (N ·) (s₂ p.1) (s₁ p.1)
    (finsum_over_fiber_eq_base_add_ite s₁ s₂ p) hu (by simpa [reduce_mod_prime_int_cast hn] using inj) h_arg_2824
    (by rw [reduce_mod_prime_int_cast hn, reduce_mod_prime_int_cast hn, finsum_over_fiber_eq_base_add_ite, div_mul_cancel₀ _ ne])

end Ari_102.number_field_zeta_condition.PrimeResidues_4
