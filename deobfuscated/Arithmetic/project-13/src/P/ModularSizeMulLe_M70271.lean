import P.LogResidueNormAndArithmeticBounds_M47644
import P.AevalTernarySpecialization_M10020
import P.WeightedNormMulLe_M35917
import P.ExpBoundOfScaleSeparation_M08771

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open MvPolynomial

theorem arithmetic_polynomial_family_holds : arithmetic_polynomial_family := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [witt_lift_of_bivariate_polynomial, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open NumberField w_arith.translated_modular_norm

variable {F : Type} [Field F] [NumberField F]

private theorem max_one_house_pos (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem max_one_mul_le {u v : ℝ} (wed_100 : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) wed_100 (zero_le_one.trans (le_max_left _ _)))

private theorem modular_size_mul_le (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (max_one_house_pos _).ne' (max_one_house_pos _).ne']
  refine Real.log_le_log (max_one_house_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (max_one_mul_le (house_nonneg _))

private theorem abs_norm_le_house_pow (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem log_residue_norm_le (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm derivation_finset_prod lie_hom_of_commutator
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_norm_le_house_pow x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem prime_norm_bound_holds_1 : log_residue_norm_and_arithmetic_bounds := fun _ _ _ x y => ⟨modular_size_mul_le x y, log_residue_norm_le x⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace unit_power_eval_nonvanishing_condition

theorem eval_witt_variable_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : WittCoordinateLift p ι K)
    (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [disjoint_average_norm_dist_bounds, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_variable (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem witt_coeff_zero_ne_zero_of_mul_eq_one {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K}
    (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end unit_power_eval_nonvanishing_condition

theorem unit_power_eval_nonvanishing : unit_power_eval_nonvanishing_condition := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, unit_power_eval_nonvanishing_condition.eval_witt_variable_2]
  exact pow_ne_zero _ (pow_ne_zero _ (unit_power_eval_nonvanishing_condition.witt_coeff_zero_ne_zero_of_mul_eq_one ha))

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open MvPolynomial NumberField w_arith.translated_modular_norm w_arith.ridout_form_condition

theorem derivative_bezout_constant_bound : binary_form_bezout_constant_bound := by
  intro F _ _ q j G B hq hG hsq hei_103 hB h_loc_16179
  have h_exists_63 : binary_polynomial_component j G = finite_polynomial_system_estimate (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, is_unit_of_matrix_base_change, -⟩ := ridout_polynomial_bound_1 (𝓞 F) (j : 𝓞 F) G
  have h_le_1978 : Squarefree (map (algebraMap (𝓞 F) F) (binary_polynomial_component j G)) := by
    rw [h_exists_63, is_unit_of_matrix_base_change, map_natCast]
    exact polynomial_estimate_transfer ridout_polynomial_bound_1 F _ _ hsq
  exact number_field_polynomial_reduction_of_height_data bounded_height_point_exists number_field_height_condition_holds_3 number_field_degree_condition_holds F q (binary_polynomial_component j G) B hq
      (hhom q hG) h_le_1978 hei_103 hB h_loc_16179

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open MvPolynomial w_arith.ridout_form_condition

namespace exists_witt_parameters_with_distinct_residues

theorem eval_zero_one_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end exists_witt_parameters_with_distinct_residues

open exists_witt_parameters_with_distinct_residues in
theorem polynomial_evaluation_estimate_1 : exists_witt_parameters_with_distinct_residues := by
  intro F _ _ p _ σ q G h_loc_24364 u w hq hG hrel hg hΔ
  have exi_115 : eval_bivariate (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_zero_one_map σ G
  have is_unit_of_matrix_base_change : u.map σ * bivariate_specialization (map σ G) + w.map σ * Polynomial.derivative
      (bivariate_specialization (map σ G)) =
      Polynomial.C (σ h_loc_24364) := by
    rw [has_bounded_height_point.bivariate_specialization_map, Polynomial.derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := witt_linear_factorization p q (map σ G) hq (hG.map σ) (exi_115 ▸ hg) (σ h_loc_24364) (u.map σ)
      (w.map σ) hΔ is_unit_of_matrix_base_change
  exact ⟨θ, hinj, by rw [hfac, exi_115]; rfl⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

end
