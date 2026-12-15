module

public import P.ImageTopEqPower_M50779
import P.MaskedCoefficientBot_M86432
import P.MeasureSpanEq_M21700

@[expose] public section

open scoped ENNReal

noncomputable section

namespace Ari_102.FinitePrimeBounds_1
open Con_101

variable {A : DenseRationalPlaceSystem} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev subspace_pair_weight (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ U) ((A.pl ℓ).T.exists_group_factorization φ (A.disjoint_average_norm_dist_bounds ℓ U'))).toReal

private theorem integral_factor_of_commuting_transform (U : A.M.Sub ι) : (A.pl ℓ).T.PrincipalPartBasis (A.disjoint_average_norm_dist_bounds ℓ U) := (A.prime_congruence_1 ℓ U).1

private theorem factor_measure_ne_top (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ U) ((A.pl ℓ).T.exists_group_factorization φ (A.disjoint_average_norm_dist_bounds ℓ U')) ≠ ∞ :=
  relative_measure_ne_top_1 (integral_factor_of_commuting_transform ℓ U).2.1 hφ _

private theorem average_distance_ne_top (d : SubspaceDegree A) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.disjoint_average_norm_dist_bounds ℓ U ⊔ A.disjoint_average_norm_dist_bounds ℓ U') ≠ ∞ := by
  classical
  rw [← DenseRationalPlaceSystem.average_bounds_sup]
  exact DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable _ _ (DenseRationalPlaceSystem.generated_sublattice_combine h h'))

theorem summable_log_prime_discrepancy (d : SubspaceDegree A) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
  classical
  simp only [DenseRationalPlaceSystem.discrepancy_eq_block_weight]
  exact DenseRationalPlaceSystem.summable_log_prime_matrix_measure (d.summable _ _ (DenseRationalPlaceSystem.generated_sublattice_combine h h'))

theorem subspace_pair_weight_le (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : subspace_pair_weight ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Fin_101.rel_ne_top_of_generic_fiberwise U U'))
    ((A.prime_measure_data_1 ℓ).principal_basis_estimate U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, Fin_101.rel_to_real_eq_sub] at le

theorem subspace_pair_weight_triangle (hφ : 0 ≤ φ) (U U' h_arg_1029 : A.M.Sub ι) :
    subspace_pair_weight ℓ φ U h_arg_1029 ≤ subspace_pair_weight ℓ φ U U' + subspace_pair_weight ℓ φ U' h_arg_1029 :=
  ENNReal.toReal_le_add (relative_factorization_triangle φ _ _ _) (factor_measure_ne_top ℓ hφ U U') (factor_measure_ne_top ℓ hφ U' h_arg_1029)

private theorem to_real_le_sum_three {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem pair_weight_sup_left_le (d : SubspaceDegree A) (hφ : 0 ≤ φ) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') (V : A.M.Sub ι) :
    subspace_pair_weight ℓ φ (U ⊔ U') V ≤ subspace_pair_weight ℓ φ U V + subspace_pair_weight ℓ φ U' V + A.prime_local_discrepancy ℓ U U' :=
  to_real_le_sum_three (rel_le_add_rel_sup _ _ _ _) (factor_measure_ne_top ℓ hφ U V) (factor_measure_ne_top ℓ hφ U' V) (average_distance_ne_top ℓ d h h')

theorem pair_weight_inf_right_le (d : SubspaceDegree A) (hφ : 0 ≤ φ) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') (V : A.M.Sub ι) :
    subspace_pair_weight ℓ φ V (U ⊓ U') ≤ subspace_pair_weight ℓ φ V U + subspace_pair_weight ℓ φ V U' + A.prime_local_discrepancy ℓ U U' := by
  refine to_real_le_sum_three ?_ (factor_measure_ne_top ℓ hφ V U) (factor_measure_ne_top ℓ hφ V U') (average_distance_ne_top ℓ d h h')
  rw [DenseRationalPlaceSystem.prime_map_inf]
  refine relative_factorization_inf_le (integral_factor_of_commuting_transform ℓ U) (integral_factor_of_commuting_transform ℓ U') (integral_factor_of_commuting_transform ℓ _) ?_ hφ _
  simp only [← DenseRationalPlaceSystem.prime_map_inf, (A.prime_congruence_1 ℓ _).2, Fin_101.weight_sup_add_weight_inf]

theorem mul_rel_le_pair_weight_add_discrepancy (d : SubspaceDegree A) (hφ : 0 ≤ φ) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') :
    φ * rel U U' ≤ subspace_pair_weight ℓ φ U U' + A.prime_local_discrepancy ℓ U U' := by
  have le := ENNReal.toReal_le_add (relative_factorization_sup_bound (integral_factor_of_commuting_transform ℓ U') (integral_factor_of_commuting_transform ℓ (U ⊔ U')) ((A.disjoint_average_norm_dist_bounds ℓ).mono le_sup_right) hφ _)
    (factor_measure_ne_top ℓ hφ U U') (average_distance_ne_top ℓ d h h')
  rwa [(A.prime_congruence_1 ℓ _).2, (A.prime_congruence_1 ℓ _).2, ← Fin_101.val_eq_ratio_multiplier, ← Fin_101.val_eq_ratio_multiplier, ← rel_eq_val_sup_sub,
    ENNReal.toReal_ofReal (mul_nonneg hφ (rel_nonneg U U'))] at le

end Ari_102.FinitePrimeBounds_1
