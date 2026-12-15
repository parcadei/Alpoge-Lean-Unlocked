module
public import P.ModelFiberLeRestrictedSpace_M87424

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem paired_integrals_coefficient_independent (Z : GradedCoefficientSystem B ι R) : R.paired_integrals_eq_diagonal = M.paired_integrals_eq_diagonal := by
  have h := Z.eventually_exists_bounded_ratio_multiplier_1 (⊤ : M.Sub Unit)
  rw [Z.red_top] at h
  exact h

theorem reduction_top_2 (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := Fin_101.subspace_measure_strict_mono hlt
  rw [Z.eventually_exists_bounded_ratio_multiplier_1, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, paired_integrals_coefficient_independent Z] at h
  exact lt_irrefl _ h

theorem reduction_bot_2 (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := Fin_101.subspace_measure_strict_mono hlt
  rw [Z.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero] at h
  exact lt_irrefl _ h

theorem model_fiber_map_trunc (𝔟 : SaturatedSiegelFamilyData M) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) :
    (Z.model_fiber_subspace 𝔟 x (q + 1)).map (trunc (prime_field_alg_closure P) q (q + 1)) = Z.model_fiber_subspace 𝔟 x q := by
  have h_loc_16547 : ∀ e, trunc (prime_field_alg_closure P) q (q + 1) * trunc (prime_field_alg_closure P) (q + 1) e = trunc (prime_field_alg_closure P) q e := by
    intro e
    ext i j
    simp only [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · have hn : (i : ℕ) < q + 1 := by omega
      rw [Finset.sum_eq_single ⟨i, hn⟩]
      · simp [hij]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (i : ℕ) = k
      · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
        simp [this]
      · simp [hk]
  unfold model_fiber_subspace
  rw [Fin_101.map_isup]
  refine iSup_congr fun e => ?_
  rw [int_102.Sub.ring_map_comp_compatible]
  unfold induced_rectangular_matrix
  rw [← Matrix.mul_assoc, h_loc_16547]

theorem valuation_exponent_nonneg {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) : 0 ≤ Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by
  have hg : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have h1 := Fin_101.subspace_measure_strict_mono.monotone (Z.model_fiber_le_restricted_space h x q)
  rw [(Z.restrict_model 𝔟).rank_glued_eq_mul hg q, (Z.model_transform_bounds h).2.1] at h1
  unfold valuation_pow_degree_le_of_total_degree_le
  linarith

theorem valuation_exponent_mono {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (x : OnePoint (prime_field_alg_closure P)) : Monotone fun q => Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by
  have hg : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := Fin_101.weight_eq_map_add_inf_ker (trunc (prime_field_alg_closure P) q (q + 1)) (Z.model_fiber_subspace 𝔟 x (q + 1))
  rw [Z.model_fiber_map_trunc] at hsplit
  have blo_104 := Fin_101.weight_eq_map_add_inf_ker (trunc (prime_field_alg_closure P) q (q + 1)) ((Z.restrict_model 𝔟).exists_glued_residue_data (projective_point_matrix x) (q + 1))
  rw [(Z.restrict_model 𝔟).map_trunc_residue_data hg (Nat.le_succ q), (Z.restrict_model 𝔟).rank_glued_eq_mul hg, (Z.restrict_model 𝔟).rank_glued_eq_mul hg,
    (Z.model_transform_bounds h).2.1] at blo_104
  have hk := Fin_101.subspace_measure_strict_mono.monotone
    (inf_le_inf_right (int_102.Sub.exi_108 (trunc (prime_field_alg_closure P) q (q + 1)) ⊥) (Z.model_fiber_le_restricted_space h x (q + 1)))
  push_cast at blo_104
  show Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q ≤ Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x (q + 1)
  unfold valuation_pow_degree_le_of_total_degree_le
  push_cast
  linarith

theorem valuation_exponent_const_top (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) : Z.valuation_pow_degree_le_of_total_degree_le (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)) x q = 0 := by
  have hu := isUnit_iff_ne_zero.2
    (det_symmetric_power_ne_zero (by rw [det_projective_point_matrix]; exact one_ne_zero : (projective_point_matrix x).det ≠ 0) q)
  have hF : Z.restrict_siegel_family (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)) q = ⊤ := by
    simp only [restrict_siegel_family, SaturatedSiegelFamilyData.const_top_apply, reduction_top_2]
  have polynomial_criterion_of_level_bounds : trunc (prime_field_alg_closure P) q q = 1 := by
    ext i j
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have blo_104 : Z.model_fiber_subspace (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF]
    unfold induced_rectangular_matrix
    rw [← int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_eq_comap_of_inverse_2 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      int_102.Sub.matrix_comap_top, polynomial_criterion_of_level_bounds, int_102.Sub.map_one_1]
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [blo_104, Fin_101.rank_top_eq_card, SaturatedSiegelFamilyData.const_rank_eq, Fin_101.rank_top_eq_card, paired_integrals_coefficient_independent Z]
  simp

theorem valuation_exponent_const_bot (x : OnePoint (prime_field_alg_closure P)) (q : ℕ) : Z.valuation_pow_degree_le_of_total_degree_le (SaturatedSiegelFamilyData.const (⊥ : M.Sub Unit)) x q = 0 := by
  have blo_104 : Z.model_fiber_subspace (SaturatedSiegelFamilyData.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [restrict_siegel_family, SaturatedSiegelFamilyData.const_bot_apply, reduction_bot_2, int_102.Sub.map_bot_1]
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [blo_104, SaturatedSiegelFamilyData.const_rank_eq]
  simp [Fin_101.bottom_weight_eq_zero]

end GradedCoefficientSystem

end com_125.Field
