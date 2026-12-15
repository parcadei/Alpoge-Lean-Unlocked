module
public import P.SubmoduleMapSmul_M08807
public import P.RationalMapModelBound_M85003
import P.SemilinearDegreeTransfer_M75643
import P.ProjectiveCombinationCommutesWithMap_M57807

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone

section Curves_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

abbrev lift_residue_polynomial (f : (ZMod p)[X]) : (padic_matrix_set_transform p)[X] := f.map (algebraMap (ZMod p) (padic_matrix_set_transform p))

def factorization_residue_coordinates (f g : (ZMod p)[X]) (s : OnePoint (padic_matrix_set_transform p)) : OnePoint (padic_matrix_set_transform p) := rational_map_apply (lift_residue_polynomial f) (lift_residue_polynomial g) s

def local_polynomial_order (f g : (ZMod p)[X]) (s : OnePoint (padic_matrix_set_transform p)) : ℕ :=
  finite_place_order s (polynomial_pair_index f g) (projective_polynomial_combination (factorization_residue_coordinates f g s) (lift_residue_polynomial f) (lift_residue_polynomial g))

namespace PrimePolynomial_3

theorem exists_ring_hom_iterate {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) :
    ∃ τ : K →+* K, ⇑τ = (⇑σ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨σ.toRingHom.comp τ, by rw [Function.iterate_succ', ← hτ]; rfl⟩

theorem lift_residue_polynomial_map (τ : padic_matrix_set_transform p →+* padic_matrix_set_transform p) (f : (ZMod p)[X]) : (lift_residue_polynomial f).map τ = lift_residue_polynomial f := by
  simp only [lift_residue_polynomial, Polynomial.map_map]
  congr 1
  exact RingHom.ext_zmod _ _

theorem coprime_lift_residue_polynomial {f g : (ZMod p)[X]} (hfg : IsCoprime f g) : IsCoprime (lift_residue_polynomial f) (lift_residue_polynomial g) :=
  hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (padic_matrix_set_transform p)))

theorem polynomial_pair_index_lift (f g : (ZMod p)[X]) : polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g) = polynomial_pair_index f g :=
  PolynomialMatrices_4.polynomial_pair_index_map _ f g

variable (Λ : ThresholdIndexedPath (padic_matrix_set_transform p)) (f g : (ZMod p)[X])

theorem specialization_rational_map (n : ℕ) (s : OnePoint (padic_matrix_set_transform p)) :
    Λ.coordinate_derivative_of_simple_root n (factorization_residue_coordinates f g s) = rational_map_apply (lift_residue_polynomial f) (lift_residue_polynomial g) (Λ.coordinate_derivative_of_simple_root n s) := by
  obtain ⟨τ, hτ⟩ := exists_ring_hom_iterate Λ.φ.symm n
  have h := PolynomialMatrices_4.rational_map_apply_map τ (lift_residue_polynomial f) (lift_residue_polynomial g) s
  rw [lift_residue_polynomial_map, lift_residue_polynomial_map] at h
  show OnePoint.map _ (rational_map_apply (lift_residue_polynomial f) (lift_residue_polynomial g) s) = _
  rw [ThresholdIndexedPath.coordinate_derivative_of_simple_root, ← hτ, h]

theorem local_order_specialization (n : ℕ) (s : OnePoint (padic_matrix_set_transform p)) : local_polynomial_order f g (Λ.coordinate_derivative_of_simple_root n s) = local_polynomial_order f g s := by
  obtain ⟨τ, hτ⟩ := exists_ring_hom_iterate Λ.φ.symm n
  have h := PolynomialMatrices_4.projective_combination_commutes_with_map τ (factorization_residue_coordinates f g s) (lift_residue_polynomial f) (lift_residue_polynomial g)
  rw [lift_residue_polynomial_map, lift_residue_polynomial_map] at h
  have hr := specialization_rational_map Λ f g n s
  unfold local_polynomial_order
  change finite_place_order (Λ.coordinate_derivative_of_simple_root n s) (polynomial_pair_index f g) (projective_polynomial_combination (rational_map_apply (lift_residue_polynomial f) (lift_residue_polynomial g) (Λ.coordinate_derivative_of_simple_root n s)) (lift_residue_polynomial f) (lift_residue_polynomial g)) = _
  rw [← hr]
  rw [ThresholdIndexedPath.coordinate_derivative_of_simple_root, ← hτ, h, PolynomialMatrices_4.finite_place_order_map_eq]

theorem local_order_lift (t : OnePoint (padic_matrix_set_transform p)) :
    finite_place_order t (polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g)) (projective_polynomial_combination (rational_map_apply (lift_residue_polynomial f) (lift_residue_polynomial g) t) (lift_residue_polynomial f) (lift_residue_polynomial g)) =
      local_polynomial_order f g t := by
  rw [polynomial_pair_index_lift]
  rfl

theorem residue_transform_apply (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) {𝔟 : SaturatedSiegelFamilyData M} (h_loc_701 : 𝔟.polynomial_measure_principle) (n : ℕ)
    (s : OnePoint (padic_matrix_set_transform p)) :
    (transform_model_data (lift_residue_polynomial f) (lift_residue_polynomial g) (polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g)) 𝔟).at Λ n s = 𝔟.at Λ n (factorization_residue_coordinates f g s) := by
  have prime_measure_eq_3 : 1 ≤ polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g) := by rw [polynomial_pair_index_lift]; exact hδ
  unfold SaturatedSiegelFamilyData.at
  rw [transform_model_fiber (coprime_lift_residue_polynomial hfg) prime_measure_eq_3 h_loc_701, specialization_rational_map]

theorem residue_transform_model (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) {x : OnePoint (padic_matrix_set_transform p) → M.Sub Unit} {n : ℕ}
    {𝔟 : SaturatedSiegelFamilyData M} {ε : ℝ} (h : weighted_atlas_transform.SquareCornerBounds Λ x n 𝔟 ε) :
    weighted_atlas_transform.SquareCornerBounds Λ (fun s => x (factorization_residue_coordinates f g s)) n (transform_model_data (lift_residue_polynomial f) (lift_residue_polynomial g) (polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g)) 𝔟) ε := by
  have prime_measure_eq_3 : 1 ≤ polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g) := by rw [polynomial_pair_index_lift]; exact hδ
  refine ⟨transform_model_measure_principle (coprime_lift_residue_polynomial hfg) prime_measure_eq_3 h.1, fun s => ?_⟩
  rw [residue_transform_apply Λ f g hfg hδ h.1]
  exact h.2 (factorization_residue_coordinates f g s)

end PrimePolynomial_3

variable (f g : (ZMod p)[X])

theorem residue_coordinate_pullback (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (x : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M) :
    projective_family_condition_1 (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) fun s => x.1 (factorization_residue_coordinates f g s) := by
  intro ε hε
  obtain ⟨n, 𝔟, h⟩ := x.2 ε hε
  exact ⟨n, _, PrimePolynomial_3.residue_transform_model _ f g hfg hδ h⟩

def iterate_growth_transform (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (x : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M) :
    IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M :=
  ⟨_, residue_coordinate_pullback f g hfg hδ x⟩

theorem monotone_polynomial_pullback (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) :
    Monotone (iterate_growth_transform (M := M) f g hfg hδ) :=
  fun _ _ h s => h (factorization_residue_coordinates f g s)

theorem val_polynomial_pullback (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (x : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M) :
    val (iterate_growth_transform f g hfg hδ x) = val x := by
  rw [← IterateGrowthBounds.eval_aeval_eq OnePoint.infty (iterate_growth_transform f g hfg hδ x), ← IterateGrowthBounds.eval_aeval_eq (factorization_residue_coordinates f g OnePoint.infty) x]
  rfl

theorem polynomial_pullback_eq (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) :
    iterate_growth_transform (M := M) f g hfg hδ ⊤ = ⊤ :=
  IterateGrowthBounds.ext fun s => (IterateGrowthBounds.top_filtration_apply (factorization_residue_coordinates f g s)).trans (IterateGrowthBounds.top_filtration_apply s).symm

theorem coefficient_bound_map_ennreal (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (x : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M) :
    (iterate_growth_transform f g hfg hδ x).coefficient_bound_of_algebraic_independence ≤ (polynomial_pair_index f g : ℝ≥0∞) * x.coefficient_bound_of_algebraic_independence := by
  have prime_measure_eq_3 : 1 ≤ polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g) := by rw [PrimePolynomial_3.polynomial_pair_index_lift]; exact hδ
  have h := ExtendedMatrixNorm.coefficient_bound_le_mul (x := x) (y := iterate_growth_transform f g hfg hδ x) (a := 1) (b := polynomial_pair_index f g) one_ne_zero
    (by omega) (fun ε n 𝔟 hn => ⟨n, _, PrimePolynomial_3.residue_transform_model _ f g hfg hδ hn, by
      have hd := transform_model_coefficient_bound (PrimePolynomial_3.coprime_lift_residue_polynomial hfg) prime_measure_eq_3 hn.1
      rw [show ((polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g) : ℕ) : ℝ) = (polynomial_pair_index f g : ℝ) by rw [PrimePolynomial_3.polynomial_pair_index_lift]] at hd
      rw [Nat.cast_one, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hd (NNReal.coe_nonneg _)⟩)
  simpa using h

theorem pullback_model_generator_bound (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (n : ℕ) {𝔟 : SaturatedSiegelFamilyData M} (h_loc_701 : 𝔟.polynomial_measure_principle) :
    iterate_growth_transform f g hfg hδ (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) n 𝔟 h_loc_701) =
      IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) n (transform_model_data (lift_residue_polynomial f) (lift_residue_polynomial g) (polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g)) 𝔟)
        (transform_model_measure_principle (PrimePolynomial_3.coprime_lift_residue_polynomial hfg) (by rw [PrimePolynomial_3.polynomial_pair_index_lift]; exact hδ) h_loc_701) :=
  IterateGrowthBounds.ext fun s => (PrimePolynomial_3.residue_transform_apply _ f g hfg hδ h_loc_701 n s).symm

theorem controlled_product_pullback_le (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (x y : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M) :
    Con_101.is_term_conditional_prod (iterate_growth_transform f g hfg hδ x) (iterate_growth_transform f g hfg hδ y) ≤ Con_101.is_term_conditional_prod x y :=
  (IterateGrowthBounds.product_bound_iff _ _ _).2 fun s => (IterateGrowthBounds.product_bound_iff x y _).1 le_rfl (factorization_residue_coordinates f g s)

theorem local_order_depth_estimate (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (x : IterateGrowthBounds (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) M)
    (s : OnePoint (padic_matrix_set_transform p)) (z : M.F) :
    (local_polynomial_order f g s : ℝ) * IterateGrowthBounds.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z x ≤ IterateGrowthBounds.estimate_of_single_depth_weight s ((local_polynomial_order f g s : ℝ≥0) • z) (iterate_growth_transform f g hfg hδ x) := by
  have prime_measure_eq_3 : 1 ≤ polynomial_pair_index (lift_residue_polynomial f) (lift_residue_polynomial g) := by rw [PrimePolynomial_3.polynomial_pair_index_lift]; exact hδ
  refine ExtendedMatrixNorm.generator_bound_mono_1 (c := fun x => (local_polynomial_order f g s : ℝ) * IterateGrowthBounds.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z x)
    (c' := fun x => IterateGrowthBounds.estimate_of_single_depth_weight s ((local_polynomial_order f g s : ℝ≥0) • z) (iterate_growth_transform f g hfg hδ x))
    (A := local_polynomial_order f g s * isi_100 z) (A' := isi_100 ((local_polynomial_order f g s : ℝ≥0) • z))
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg) dist_nonneg ?_ ?_ ?_ x
  · intro x y
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (IterateGrowthBounds.weight_sub_le_bilinear _ _ _ _) (Nat.cast_nonneg _)
  · intro x y
    exact (IterateGrowthBounds.weight_sub_le_bilinear _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (controlled_product_pullback_le f g hfg hδ x y)) dist_nonneg)
  · intro n 𝔟 h
    rw [pullback_model_generator_bound f g hfg hδ n h, IterateGrowthBounds.single_depth_weight_gen, IterateGrowthBounds.single_depth_weight_gen]
    simp only [SaturatedSiegelFamilyData.backward_orbit_weight_1]
    have hc := rational_map_model_bound (PrimePolynomial_3.coprime_lift_residue_polynomial hfg) prime_measure_eq_3 h ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p).coordinate_derivative_of_simple_root n s)
      ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p).Q n • z)
    rw [PrimePolynomial_3.local_order_lift, PrimePolynomial_3.local_order_specialization] at hc
    have hs : (local_polynomial_order f g s : ℝ≥0) • ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p).Q n • z) =
        (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p).Q n • ((local_polynomial_order f g s : ℝ≥0) • z) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hs] at hc
    rw [PrimePolynomial_3.specialization_rational_map, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (NNReal.coe_nonneg _)

def extend_scalar_point (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) (ξ : scalar_extension_condition_1 p M) : scalar_extension_condition_1 p M :=
  Mri_100.ultraproduct_order_hom_transfer ⟨iterate_growth_transform f g hfg hδ, monotone_polynomial_pullback f g hfg hδ⟩ (val_polynomial_pullback f g hfg hδ) (polynomial_pullback_eq f g hfg hδ) ξ

end Curves_1

end ExtendedRiemannHypothesis_1.ring_lift_compatible
