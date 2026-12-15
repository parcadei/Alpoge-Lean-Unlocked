import P.PrimeConditionOverNumberFields_M35333

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

variable {A₀ : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] (B : PrimeLocalModels A₀ F)

private theorem prime_operator_sup_bound (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U) (B.disjoint_average_norm_dist_bounds ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MatrixSubspaces_1.rel_antitone_right_1 _ _ le_sup_right)
  rw [B.scalar_test_bound ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem prime_submodule_distance_triangle (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' h_arg_1029 : B.M.Sub Unit) :
    B.prime_submodule_distance ℓ a U h_arg_1029 ≤ B.prime_submodule_distance ℓ a U U' + B.prime_submodule_distance ℓ a U' h_arg_1029 := by
  unfold PrimeLocalModels.prime_submodule_distance
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U' ⊔ o) (B.disjoint_average_norm_dist_bounds ℓ h_arg_1029 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U') (B.disjoint_average_norm_dist_bounds ℓ h_arg_1029 ⊔ o) := by
    have h := MatrixSubspaces_1.rel_finset_sup_le_integral (B.pl ℓ).T.toRelativeSubmoduleMeasure (B.disjoint_average_norm_dist_bounds ℓ U') (B.disjoint_average_norm_dist_bounds ℓ h_arg_1029 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U) (B.disjoint_average_norm_dist_bounds ℓ h_arg_1029 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U) (B.disjoint_average_norm_dist_bounds ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U') (B.disjoint_average_norm_dist_bounds ℓ h_arg_1029 ⊔ o) :=
    (MatrixSubspaces_1.rel_triangle_1 _ _ (B.disjoint_average_norm_dist_bounds ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (prime_operator_sup_bound B ℓ ha U U')
      (prime_operator_sup_bound B ℓ ha U' h_arg_1029)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨prime_operator_sup_bound B ℓ ha U U', prime_operator_sup_bound B ℓ ha U' h_arg_1029⟩) hle

theorem number_field_prime_size_estimate : prime_pair_weight_triangle := by
  intro A q a U U' h_arg_1029 ha
  unfold PrimeLocalModels.prime_pair_weight_2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (prime_submodule_distance_triangle A.B ℓ ha U U' h_arg_1029) (Real.log_natCast_nonneg _)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
