module

public import P.IntegrableCompStep_M80470
public import P.MatrixAtInfty_M49035
public import P.ResidueMapPreservesInvariants_M93060
public import P.BoundedFiltrationResidue_M22073
public import P.RankGluedEqMul_M16932
public import P.OnePointFactorNeZero_M86677
public import P.IntegrableAndPairingEqIntegral_M76341
public import P.TendstoBilinearForm_M31527
public import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem measure_map_difference_bound {K : Type} [CommRing K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : M.Sub ι) (L : M.Sub κ) :
    Fin_101.eta_100 (A ⊓ L.exi_108 t) = Fin_101.eta_100 A - Fin_101.eta_100 (A.map t) + Fin_101.eta_100 (A.map t ⊓ L) := by
  have h1 := Fin_101.weight_eq_map_add_inf_ker t (A ⊓ L.exi_108 t)
  have h2 := Fin_101.weight_eq_map_add_inf_ker t A
  rw [int_102.Sub.map_inf_comap] at h1
  have h3 : A ⊓ L.exi_108 t ⊓ int_102.Sub.exi_108 t ⊥ = A ⊓ int_102.Sub.exi_108 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (int_102.Sub.monotone_setoid_comap t bot_le)]
  rw [h3] at h1
  linarith

theorem map_le_glued_residue {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (induced_rectangular_matrix g q e) ≤ 𝔟.exists_glued_residue_data g q := by
  have hF : IsUnit (symmetric_power_matrix g e).det := isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg e)
  have h1 : (symmetric_power_matrix g e)⁻¹ * symmetric_power_matrix g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : symmetric_power_matrix g e * (symmetric_power_matrix g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold induced_rectangular_matrix
  rw [← int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_eq_comap_of_inverse_2 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix g e)).map (trunc K q e)) e

theorem det_map_eq_one_2 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem reduction_inf_preimage_le {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : M.Sub κ)
    (L : M.Sub κ') : Z.red (A ⊓ L.exi_108 (toF t)) ≤ Z.red A ⊓ (Z.red L).exi_108 (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((int_102.Sub.map_comap_galois_connection _).le_iff_le.1 ?_)
  refine (Z.relation_bound_map_int_matrix t _).trans (Z.red.mono ?_)
  exact (int_102.Sub.map_monomial_1 _ inf_le_right).trans ((int_102.Sub.map_comap_galois_connection _).l_u_le L)

theorem matrix_action_weight_bound {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {z : M.F} {n : ℕ} (hz : is_bounded_integral_filtration z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    𝔟.matrix_action_weight (toF g) z n ≤ (Z.restrict_model 𝔟).matrix_action_weight (projective_point_matrix x) (Z.map_105 z) n + Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := by
  have h_loc_10630 := det_map_eq_one_2 (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.model_transform_bounds h
  have hL : Z.red (exists_common_integral_basis z n) = exists_common_integral_basis (Z.map_105 z) n := (Z.basis_reduction_commutes z n).symm
  have key : ∀ e, Fin_101.eta_100 (𝔟.exists_glued_residue_data (toF g) (2 * n) ⊓ exists_common_integral_basis z n) ≤
      Fin_101.eta_100 (𝔟.exists_glued_residue_data (toF g) (2 * n)) +
        Fin_101.eta_100 (M := R) ((Z.restrict_model 𝔟).exists_glued_residue_data (projective_point_matrix x) (2 * n) ⊓ exists_common_integral_basis (Z.map_105 z) n) -
        Fin_101.eta_100 (M := R) ((Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * symmetric_power_matrix g.adjugate e with ht
    have hj : induced_rectangular_matrix (toF (𝔽 := 𝔽) g) (2 * n) e = toF t := induced_matrix_det_one hg (2 * n) e
    have h_loc_6251 : induced_rectangular_matrix (projective_point_matrix x) (2 * n) e = t.map ι := by
      rw [← hgx]; exact map_symmetric_power_adjugate ι hg (2 * n) e
    have e1 := measure_map_difference_bound (toF (𝔽 := 𝔽) t) (𝔟.b e) (exists_common_integral_basis z n)
    have e2 : Fin_101.eta_100 (𝔟.b e ⊓ (exists_common_integral_basis z n).exi_108 (toF t)) ≤
        Fin_101.eta_100 (M := R) (Z.red (𝔟.b e) ⊓ (exists_common_integral_basis (Z.map_105 z) n).exi_108 (t.map ι)) := by
      rw [← Z.eventually_exists_bounded_ratio_multiplier_1 (𝔟.b e ⊓ (exists_common_integral_basis z n).exi_108 (toF t)), ← hL]
      exact Fin_101.ratio_multiplier_mono (Z.reduction_inf_preimage_le t _ _)
    have spe_100 := measure_map_difference_bound (t.map ι) (Z.red (𝔟.b e)) (exists_common_integral_basis (Z.map_105 z) n)
    have hsub : (Z.red (𝔟.b e)).map (t.map ι) ≤ (Z.restrict_model 𝔟).exists_glued_residue_data (projective_point_matrix x) (2 * n) := by
      rw [← h_loc_6251]
      exact (le_iSup (fun e => (Z.restrict_siegel_family 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix x) (2 * n) e)) e).trans
        (Z.model_fiber_le_restricted_space h x (2 * n))
    have finite_prime_condition_of_max_valuation_diff : Fin_101.eta_100 (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ exists_common_integral_basis (Z.map_105 z) n) ≤
        Fin_101.eta_100 (M := R) ((Z.restrict_model 𝔟).exists_glued_residue_data (projective_point_matrix x) (2 * n) ⊓ exists_common_integral_basis (Z.map_105 z) n) :=
      Fin_101.ratio_multiplier_mono (inf_le_inf_right _ hsub)
    have integral_polynomial_hypothesis_of_aux_conditions := Z.eventually_exists_bounded_ratio_multiplier_1 (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.exists_glued_residue_data (toF g) (2 * n) := by
      rw [← hj]; exact map_le_glued_residue 𝔟 h_loc_10630 (2 * n) e
    have hm := Fin_101.weight_sup_add_weight_inf ((𝔟.b e).map (toF t)) (𝔟.exists_glued_residue_data (toF g) (2 * n) ⊓ exists_common_integral_basis z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.exists_glued_residue_data (toF g) (2 * n) ⊓ exists_common_integral_basis z n) =
        (𝔟.b e).map (toF t) ⊓ exists_common_integral_basis z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h_loc_9582 : Fin_101.eta_100 ((𝔟.b e).map (toF t) ⊔ (𝔟.exists_glued_residue_data (toF g) (2 * n) ⊓ exists_common_integral_basis z n)) ≤
        Fin_101.eta_100 (𝔟.exists_glued_residue_data (toF g) (2 * n)) := Fin_101.ratio_multiplier_mono (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - Fin_101.eta_100 (M := R) ((Z.red (𝔟.b e)).map (induced_rectangular_matrix (projective_point_matrix x) (2 * n) e))
    rw [h_loc_6251]
    linarith
  have hlim := (Z.tendsto_finite_rank_measure_2 𝔟 x (2 * n)).const_sub
    (Fin_101.eta_100 (𝔟.exists_glued_residue_data (toF g) (2 * n)) +
      Fin_101.eta_100 (M := R) ((Z.restrict_model 𝔟).exists_glued_residue_data (projective_point_matrix x) (2 * n) ⊓ exists_common_integral_basis (Z.map_105 z) n))
  have blo_104 := ge_of_tendsto' hlim key
  have h_loc_11173 := SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 h_loc_10630 (2 * n)
  have hom : Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x (2 * n) ≤ Z.valuation_pow_degree_le_of_total_degree_le 𝔟 x q := Z.valuation_exponent_mono h x hq
  unfold SaturatedSiegelFamilyData.matrix_action_weight
  unfold valuation_pow_degree_le_of_total_degree_le at hom
  rw [hrk]
  unfold valuation_pow_degree_le_of_total_degree_le
  push_cast at h_loc_11173 hom ⊢
  linarith

theorem matrix_action_weight_le_restriction (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (prime_field_alg_closure P)} (hgx : g.map ι = projective_point_matrix x) {z : M.F} {n : ℕ} (hz : is_bounded_integral_filtration z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrix_action_weight (toF g) z n ≤ (Z.restrict_fixed_pair c).matrix_action_weight (projective_point_matrix x) (Z.map_105 z) n + Z.valuation_neighborhood_condition c x q := by
  have h_loc_10630 := det_map_eq_one_2 (𝔽 := 𝔽) hg
  have hdx : (projective_point_matrix x).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hz' := Z.bounded_filtration_residue hz
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrix_action_weight (toF g) z n - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 => 𝔟.matrix_action_weight (toF g) z n)
      (by rw [PolynomialIntegrals.const_model_transform_eq h_loc_10630 hz, MeasureDifferentiation.bilinear_bot_left])
      (by rw [PolynomialIntegrals.const_model_transform_eq h_loc_10630 hz, Mri_100.pairing_top_eq])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.restrict_fixed_pair c).step a).matrix_action_weight (projective_point_matrix x) (Z.map_105 z) n - if a < 0 then (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average else 0 :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 (Z.restrict_fixed_pair c) (fun 𝔟 => 𝔟.matrix_action_weight (projective_point_matrix x) (Z.map_105 z) n)
      (by rw [PolynomialIntegrals.const_model_transform_eq hdx hz', MeasureDifferentiation.bilinear_bot_left])
      (by rw [PolynomialIntegrals.const_model_transform_eq hdx hz', Mri_100.pairing_top_eq])
  have hO := Z.integrable_step_valuation c x q
  have hm : (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average := (Z.residue_map_preserves_invariants z).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ((c.step a).matrix_action_weight (toF g) z n - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) ≤
      (((Z.restrict_fixed_pair c).step a).matrix_action_weight (projective_point_matrix x) (Z.map_105 z) n - if a < 0 then (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average else 0) +
        Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q := by
    intro a
    have hs := Z.matrix_action_weight_bound (c.deg a) hg hgx hz hq
    have hst : (Z.restrict_fixed_pair c).step a = Z.restrict_model (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.matrix_action_weight (toF g) z n = ∫ a, ((c.step a).matrix_action_weight (toF g) z n - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) := rfl
    _ ≤ ∫ a, ((((Z.restrict_fixed_pair c).step a).matrix_action_weight (projective_point_matrix x) (Z.map_105 z) n -
          if a < 0 then (Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average else 0) + Z.valuation_pow_degree_le_of_total_degree_le (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = (Z.restrict_fixed_pair c).matrix_action_weight (projective_point_matrix x) (Z.map_105 z) n + Z.valuation_neighborhood_condition c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end GradedCoefficientSystem

end com_125.Field
