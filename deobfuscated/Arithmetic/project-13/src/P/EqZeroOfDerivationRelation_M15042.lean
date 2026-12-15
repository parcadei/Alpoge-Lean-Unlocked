import P.NumberFieldMeasureHypothesis_M21912
import P.LocalSubspaceMassEq_M35938

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 MetricCone w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace prime_norm_condition_2

theorem eq_zero_of_derivation_relation (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) : (A.exi_101 q).b 0 n = 0 := by
  have h := (A.exi_101 q).bound_smul 0 0 (0 : A.M.F) n
  rwa [Mri_100.scalar_action_zero, MetricCone.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem residue_value_lipschitz (A : MaskedCoefficientBounds) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.projective_residue_value q n T - A.projective_residue_value q n' T| ≤ Real.log q * dist n n' := by
  have exh_100 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := Closed_1.LatticeSubobjectRepresentation.relative_weight_sub_le_dist (T := (A.exi_101 q).T) (A.B.prime_congruence_1 q T).1 n n'
  rw [MaskedCoefficientBounds.projective_residue_value, MaskedCoefficientBounds.projective_residue_value, show A.finrank_adjoin_le_card_of_galois_labels T + Real.log q * A.B.local_subspace_mass q T
      n - (A.finrank_adjoin_le_card_of_galois_labels T + Real.log q * A.B.local_subspace_mass q T n') =
      Real.log q * (A.B.local_subspace_mass q T n - A.B.local_subspace_mass q T n') by ring, abs_mul, abs_of_nonneg exh_100]
  exact mul_le_mul_of_nonneg_left h exh_100

theorem valuation_distance_bound (A : MaskedCoefficientBounds) (q : Nat.Primes) (n n' : A.X q) (hn : (A.exi_101 q).compact_chart_density_gluing n = 0)
    (hn' : (A.exi_101 q).compact_chart_density_gluing n' = 0) (y : A.M.F) :
    |A.prime_local_weight_1 q n y - A.prime_local_weight_1 q n' y| ≤ Real.log q * (isi_100 y.exists_maximal_ideal_of_valuation * dist n n') := by
  have exh_100 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.exi_101 q).filtration_projection_properties y 0).2.2.2.2 n n' hn hn'
  rw [eq_zero_of_derivation_relation, eq_zero_of_derivation_relation, sub_zero, sub_zero, Mri_100.valuation_zero_2] at h
  rw [MaskedCoefficientBounds.prime_local_weight_1, MaskedCoefficientBounds.prime_local_weight_1, show A.D y - Real.log q *
      (A.exi_101 q).b y n - (A.D y - Real.log q * (A.exi_101 q).b y n') =
      -(Real.log q * ((A.exi_101 q).b y n - (A.exi_101 q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg exh_100]
  exact mul_le_mul_of_nonneg_left h exh_100

theorem weighted_product_distance_bound (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (hn : (A.exi_101 q).compact_chart_density_gluing n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.local_subspace_mass q S n - A.B.local_subspace_mass q T n| ≤ √(Con_101.is_term_conditional_prod S T) * dist n ProjectiveKobayashiChain.o := by
  have h := ((A.exi_101 q).filtration_projection_properties (Mri_100.algebraic_independent_of_adjoin_eq_top S) (Mri_100.algebraic_independent_of_adjoin_eq_top T)).2.2.2.2 n ProjectiveKobayashiChain.o hn (A.exi_101 q).map_origin_eq_zero
  rw [(A.exi_101 q).base_value_eq_zero, (A.exi_101 q).base_value_eq_zero, sub_zero, sub_zero, scaled_residue_weight_identity.local_subspace_mass_eq A q n S hn,
    scaled_residue_weight_identity.local_subspace_mass_eq A q n T hn] at h
  have hc : dist (Mri_100.algebraic_independent_of_adjoin_eq_top S).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ √(Con_101.is_term_conditional_prod S T) := by
    refine (Mri_100.dist_normalize_le_of_zero (A.exi_101 q).pairing_singleton_eq_integral _ _).trans_eq ?_
    rw [← Mri_100.dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end prime_norm_condition_2

theorem prime_norm_condition_holds_1 : prime_norm_condition_2 := fun A q n n' hn hn' =>
  ⟨prime_norm_condition_2.residue_value_lipschitz A q n n', prime_norm_condition_2.valuation_distance_bound A q n n' hn hn',
      prime_norm_condition_2.weighted_product_distance_bound A q n hn⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
