import P.RadicalModuleHypotheses_M20782
import P.ScalarTowerPolynomialComparison_M38388
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing

namespace ProjectiveVarieties_1
open prime_finset_condition_6

theorem valuation_ideal_of_linear_independent : nonzero_val_witness_condition → integral_tangent_generators_exist := by
  intro vb N n a b e A F _ _ O f I γ x can ⟨l, ul⟩ level_coordinate_comparison
  have on : ∀ {K : Type} [Field K] (j : O →+* K), power_series_evaluation_condition I (j.comp f) fun i => j (x i) := fun j =>
    ⟨fun w => (ul.map j).ne_zero (congrFun w l), fun q m => by rw [← hom_eval₂, level_coordinate_comparison q m, map_zero]⟩
  have cont_diff_at_smul_fderiv_apply : ∀ {K : Type} [Field K] (j : O →+* K) (q : is_polynomial_map N A) (v : Fin N → O),
      ∑ i, eval₂ (j.comp f) (fun i => j (x i)) (pderiv i q) * j (v i) = j (∑ i, eval₂ f x (pderiv i q) * v i) := fun j q v => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]
  obtain ⟨u, _, root_system_element, exists_injective_matrix_extension, -⟩ := can.2 F _ _ (on O.subtype).1 (on O.subtype).2
  obtain ⟨w, S, hS, monodromy_sup⟩ := exists_dual_coordinate_matrix O root_system_element
  have exists_ring_maps_with_nilpotent_images : ∀ i, ∀ q ∈ I, ∑ s, eval₂ f x (pderiv s q) * w i s = 0 := fun i q m =>
    O.subtype_injective ((cont_diff_at_smul_fderiv_apply O.subtype q (w i)).symm.trans ((exists_injective_matrix_extension.subset (monodromy_sup i) q m).trans (map_zero O.subtype).symm))
  have fr : ∀ {K : Type} [Field K] (j : O →+* K), IntegralDifferentialBasis I (j.comp f) (fun i => j (x i)) fun i s => j (w i s) := fun j => by
    obtain ⟨u', _, -, h_subset_138, -⟩ := can.2 _ _ _ (on j).1 (on j).2
    refine ⟨(exists_det_one_independent_family j hS).2, ?_⟩
    rw [frobenius_semilinear_generation (exists_det_one_independent_family j hS).2 fun i => h_subset_138.superset fun q m => (cont_diff_at_smul_fderiv_apply j q (w i)).trans (by rw [exists_ring_maps_with_nilpotent_images i q m, map_zero]), h_subset_138]
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ {K : Type} [Field K] (j : O →+* K), ∃ c, c ≠ 0 ∧ j (eval₂ f x (γ l fun _ => S)) = c * j (x l) ^ e ∧ ∀ l' S',
      j (eval₂ f x (γ l' S')) = c * j (x l' ^ e * ∏ t, (Matrix.of fun i s => w i (S' t s)).det) := fun {K} _ j => by
    obtain ⟨c, c0, h⟩ := ((vb N n a e A K γ (j.comp f) _ _).2.2 b I can).2 (on j) (fr j)
    refine ⟨c, c0, ?_, fun l' S' => ?_⟩
    · rw [hom_eval₂, h l fun _ => S, (exists_det_one_independent_family j hS).1, Matrix.det_one, Finset.prod_const_one, mul_one]
    · rw [hom_eval₂, h l' S', map_mul, map_pow, map_prod, mul_assoc]
      exact congrArg (fun z => c * (j (x l') ^ e * z)) (Finset.prod_congr rfl fun t _ => (j.map_det _).symm)
  obtain ⟨c, -, h1, h2⟩ := eigenvalue_valuation_eq_of_integral_left_mul O.subtype
  obtain ⟨c', c0, h3, -⟩ := eigenvalue_valuation_eq_of_integral_left_mul (residue O)
  obtain ⟨y, hy⟩ := ul.pow e
  obtain ⟨z, hz⟩ : IsUnit (eval₂ f x (γ l fun _ => S)) :=
    (residue_ne_zero_iff_isUnit _).1 (h3.trans_ne (mul_ne_zero c0 (pow_ne_zero _ (ul.map _).ne_zero)))
  have aeval_tower_eq_eval_map : O.subtype (z * y⁻¹).val = c := mul_right_cancel₀ ((ul.pow e).map O.subtype).ne_zero (by
    rw [← map_mul, ← hy, Units.val_mul, Units.inv_mul_cancel_right, hz, h1, hy, map_pow])
  refine ⟨w, z * y⁻¹, fun l' S' => O.subtype_injective (by rw [h2, mul_assoc, map_mul O.subtype (z * y⁻¹).val, aeval_tower_eq_eval_map]), fr O.subtype, fr (residue O), fun v m => ?_⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 ((fr O.subtype).2.superset m)
  refine ⟨fun i => v (S i), funext fun s => O.subtype_injective ((congrFun hr s).symm.trans ?_)⟩
  rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← scalar_tower_polynomial_comparison (w := fun i s => O.subtype (w i s)) (exists_det_one_independent_family O.subtype hS).1 r i, hr]
    exact (map_mul O.subtype _ _).symm

end ProjectiveVarieties_1
