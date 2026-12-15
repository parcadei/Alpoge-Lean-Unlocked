import P.NumberFieldPrimeBound_M99255
import P.RelSupAddRelInf_M21322

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace subobject_lattice_and_prime_index_laws
variable {A : MaskedCoefficientBounds}

theorem prime_map_inf (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.disjoint_average_norm_dist_bounds ℓ (S ⊓ S') = A.B.disjoint_average_norm_dist_bounds ℓ S ⊓ A.B.disjoint_average_norm_dist_bounds ℓ S' := by
  have h1 : cast_int_matrix A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, int_102.Sub.comap_valuation_eq_one_iff_3] using A.B.local_lattice_map_eq_inf ℓ 1 S S'

theorem average_norm_sup_bound (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.local_matrix_error ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.sum_index_submodule S') =
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (S ⊔ S')) (A.B.disjoint_average_norm_dist_bounds ℓ S ⊔ A.B.disjoint_average_norm_dist_bounds ℓ S') := by
  have : cast_int_matrix A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [cast_int_matrix]
  rw [PrimeLocalModels.local_matrix_error, this, A.B.prime_comparison_eq, int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_sum_index_from_cols]
  simp only [int_102.Sub.map_one_1]

theorem prime_bound_sup {S S' : A.M.Sub Unit} (h : A.GeneratedSublattice S) (h' : A.GeneratedSublattice S') :
    is_admissible_prime_weight fun ℓ => (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (S ⊔ S')) (A.B.disjoint_average_norm_dist_bounds ℓ S ⊔ A.B.disjoint_average_norm_dist_bounds ℓ S') := by
  simp only [← average_norm_sup_bound]
  exact A.dg.summable _ _ (int_102.GeneratedSublattice.sum_index_submodule h h')

theorem transfer_index_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (transfer_coordinates S).index ℓ = 0 :=
  (A.exi_101 ℓ).T.ree_100 le_rfl

theorem prime_power_window_of_generated {S : A.M.Sub Unit} (h : A.GeneratedSublattice S) : (transfer_coordinates S).Num_100 :=
  ⟨h, fun _ => le_rfl, is_admissible_prime_weight.exists_bounded_local_ideal_expansion.mono fun ℓ => (transfer_index_eq_zero S ℓ).le⟩

variable {a b : threshold_vanishing_and_translation A}

theorem prime_bound_subtype_sup (ha : a.Num_100) (hb : b.Num_100) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (a.1 ⊔ b.1)) (A.B.disjoint_average_norm_dist_bounds ℓ a.1 ⊔ A.B.disjoint_average_norm_dist_bounds ℓ b.1) := by
  have hle : A.B.disjoint_average_norm_dist_bounds ℓ a.1 ⊔ A.B.disjoint_average_norm_dist_bounds ℓ b.1 ≤ A.B.disjoint_average_norm_dist_bounds ℓ (a.1 ⊔ b.1) := (A.B.disjoint_average_norm_dist_bounds ℓ).mono.le_map_sup _ _
  simp only [threshold_vanishing_and_translation.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [prime_map_inf, (A.exi_101 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.exi_101 ℓ).T.rel_sup_add_rel_inf (ha.le ℓ) (hb.le ℓ), add_comm]

theorem Num_100.ana_100 (ha : a.Num_100) (hb : b.Num_100) : (a ⊔ b).Num_100 where
  word := int_102.GeneratedSublattice.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (prime_bound_sup ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (prime_bound_subtype_sup ha hb ℓ).le

theorem Num_100.log_quadratic_bound (ha : a.Num_100) (hb : b.Num_100) : (a ⊓ b).Num_100 where
  word := int_102.GeneratedSublattice.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (prime_map_inf ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (prime_bound_sup ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (prime_bound_subtype_sup ha hb ℓ).le

theorem weighted_index_modular_identity (ha : a.Num_100) (hb : b.Num_100) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.prime_local_discrepancy ℓ a.1 b.1 := by
  have hs := prime_bound_sup ha.word hb.word
  have hsup := Num_100.ana_100 ha hb
  have hinf := Num_100.log_quadratic_bound ha hb
  rw [← (hsup.fin.summable_weighted_prime_measure hw).tsum_add (hinf.fin.summable_weighted_prime_measure hw),
    ← (ha.fin.summable_weighted_prime_measure hw).tsum_add (hb.fin.summable_weighted_prime_measure hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_weighted_prime_measure hw).add (hb.fin.summable_weighted_prime_measure hw)).tsum_add (hs.summable_weighted_prime_measure hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.valuation_subring_ne_top ℓ) (hinf.fin.valuation_subring_ne_top ℓ),
    prime_bound_subtype_sup ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).valuation_subring_ne_top ℓ) (hs.valuation_subring_ne_top ℓ),
    ENNReal.toReal_add (ha.fin.valuation_subring_ne_top ℓ) (hb.fin.valuation_subring_ne_top ℓ), mul_add, mul_add]
  rfl

end subobject_lattice_and_prime_index_laws

open subobject_lattice_and_prime_index_laws in
theorem prime_distribution_holds : subobject_lattice_and_prime_index_laws := fun _ =>
  ⟨fun _ h => prime_power_window_of_generated h, fun _ _ ha hb =>
    ⟨Num_100.ana_100 ha hb, Num_100.log_quadratic_bound ha hb, fun _ _ hw => weighted_index_modular_identity ha hb hw⟩⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
