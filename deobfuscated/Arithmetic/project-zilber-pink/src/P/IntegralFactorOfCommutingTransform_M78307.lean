module
public import P.ImageTopEqPower_M50779
import P.MaskedCoefficientBot_M86432
import P.MeasureSpanEq_M21700

@[expose] public section

open scoped ENNReal

noncomputable section

namespace Ari_102.FinitePrimeBounds_1
open Con_101 Closed_1 valuation_descent

variable {A : DenseRationalPlaceSystem} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev subspace_pair_weight (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ U) ((A.pl ℓ).T.exists_group_factorization φ (A.disjoint_average_norm_dist_bounds ℓ U'))).toReal

variable {ℓ} in
private theorem factor_measure_ne_top (hφ : 0 ≤ φ) :
    (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ U) ((A.pl ℓ).T.exists_group_factorization φ (A.disjoint_average_norm_dist_bounds ℓ U')) ≠ ∞ :=
  relative_measure_ne_top_1 (A.prime_congruence_1 ℓ U).1.2.1 hφ _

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
  have nn : ∀ V : A.M.Sub ι, 0 ≤ φ * Fin_101.eta_100 V := fun V => mul_nonneg hφ (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one V)
  have e := congrArg ENNReal.toReal
    (relative_add_of_le ((A.disjoint_average_norm_dist_bounds ℓ).mono (inf_le_left (a := U) (b := U'))) φ)
  simp only [rel_shift_eq (A.prime_congruence_1 ℓ _).1 hφ, principal_part_measure_formula (A.prime_congruence_1 ℓ _).1 hφ,
    (A.prime_congruence_1 ℓ _).2, ENNReal.toReal_ofReal (nn _),
    ENNReal.toReal_add (factor_measure_ne_top (U' := U ⊓ U') hφ) ENNReal.ofReal_ne_top] at e
  have le : subspace_pair_weight ℓ φ U U' ≤ subspace_pair_weight ℓ φ U (U ⊓ U') := ENNReal.toReal_mono (factor_measure_ne_top hφ)
    ((A.pl ℓ).T.rel_antitone_right_1 _ (sup_le_sup_right ((A.disjoint_average_norm_dist_bounds ℓ).mono inf_le_right) _))
  show _ ≤ φ * (Fin_101.eta_100 U - Fin_101.eta_100 (U ⊓ U'))
  linarith

theorem subspace_pair_weight_triangle (hφ : 0 ≤ φ) (U U' h_arg_1029 : A.M.Sub ι) :
    subspace_pair_weight ℓ φ U h_arg_1029 ≤ subspace_pair_weight ℓ φ U U' + subspace_pair_weight ℓ φ U' h_arg_1029 :=
  ENNReal.toReal_le_add (relative_factorization_triangle φ _ _ _) (factor_measure_ne_top hφ) (factor_measure_ne_top hφ)

private theorem to_real_le_sum_three {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) : a.toReal ≤ b.toReal + c.toReal + e.toReal :=
  (ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he).trans_eq
    (by rw [ENNReal.toReal_add hb hc])

theorem pair_weight_sup_left_le (d : SubspaceDegree A) (hφ : 0 ≤ φ) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') (V : A.M.Sub ι) :
    subspace_pair_weight ℓ φ (U ⊔ U') V ≤ subspace_pair_weight ℓ φ U V + subspace_pair_weight ℓ φ U' V + A.prime_local_discrepancy ℓ U U' :=
  to_real_le_sum_three (rel_le_add_rel_sup _ _ _ _) (factor_measure_ne_top hφ) (factor_measure_ne_top hφ)
    (average_distance_ne_top ℓ d h h')

theorem pair_weight_inf_right_le (d : SubspaceDegree A) (hφ : 0 ≤ φ) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') (V : A.M.Sub ι) :
    subspace_pair_weight ℓ φ V (U ⊓ U') ≤ subspace_pair_weight ℓ φ V U + subspace_pair_weight ℓ φ V U' + A.prime_local_discrepancy ℓ U U' := by
  have key := relative_factorization_inf_le (A.prime_congruence_1 ℓ U).1 (A.prime_congruence_1 ℓ U').1 (A.prime_congruence_1 ℓ (U ⊔ U')).1
    (by simp only [← DenseRationalPlaceSystem.prime_map_inf, (A.prime_congruence_1 ℓ _).2, Fin_101.weight_sup_add_weight_inf]) hφ (A.disjoint_average_norm_dist_bounds ℓ V)
  rw [← DenseRationalPlaceSystem.prime_map_inf] at key
  exact to_real_le_sum_three key (factor_measure_ne_top hφ) (factor_measure_ne_top hφ) (average_distance_ne_top ℓ d h h')

theorem mul_rel_le_pair_weight_add_discrepancy (d : SubspaceDegree A) (hφ : 0 ≤ φ) (h : A.GeneratedSublattice U) (h' : A.GeneratedSublattice U') :
    φ * rel U U' ≤ subspace_pair_weight ℓ φ U U' + A.prime_local_discrepancy ℓ U U' := by
  have key := relative_factorization_sup_bound (A.prime_congruence_1 ℓ U').1 (A.prime_congruence_1 ℓ (U ⊔ U')).1 ((A.disjoint_average_norm_dist_bounds ℓ).mono le_sup_right)
    hφ (A.disjoint_average_norm_dist_bounds ℓ U)
  simp only [(A.prime_congruence_1 ℓ _).2, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.2 ⟨factor_measure_ne_top hφ, average_distance_ne_top ℓ d h h'⟩)] at key
  show φ * (Fin_101.eta_100 U - Fin_101.eta_100 (U ⊓ U')) ≤ _
  exact (le_of_eq (by linear_combination -φ * Fin_101.weight_sup_add_weight_inf U U')).trans
    (key.trans ENNReal.toReal_add_le)

end Ari_102.FinitePrimeBounds_1
