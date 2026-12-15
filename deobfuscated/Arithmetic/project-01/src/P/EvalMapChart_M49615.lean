import Mathlib
import P.WedgeDerivativePullbackSmul_M55095
import P.MulHeightAlgebraMapEqPowFinrank_M97642

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.M
open NumberField Height Module Filter Topology

section Lift
variable {K L : Type} [Field K] [Field L]

theorem eval₂_comp (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval₂ s (fun i => s (w i)) F = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_map_chart (s : K →+* L) (F : MvPolynomial (Fin 2) K) (w : Fin 2 → K) :
    MvPolynomial.eval (fun i => s (w i)) (F.map s) = s (MvPolynomial.eval w F) := by
  rw [MvPolynomial.eval_map, eval₂_comp]

theorem arithmetic_action_base_change {de : ℕ} (s : K →+* L) (f : HomogeneousBinaryMap K de) (g : HomogeneousBinaryMap L de) (c : L)
    (hF : g.F = MvPolynomial.C c * f.F.map s) (hG : g.G = MvPolynomial.C c * f.G.map s)
    (w : Fin 2 → K) : g.arithmeticAction_1 (fun i => s (w i)) = c • fun i => s (f.arithmeticAction_1 w i) := by
  funext i
  fin_cases i <;> simp [HomogeneousBinaryMap.arithmeticAction_1, hF, hG, eval₂_comp]

theorem iterate_action_eq_nonzero_smul (first_period_eq : NumberFieldPolynomials_1.RationalBoxApproximation.integer_exponent_data) {de : ℕ} (s : K →+* L) (f : HomogeneousBinaryMap K de)
    (g : HomogeneousBinaryMap L de) (hl : NumberFieldPolynomials_1.RationalBoxApproximation.CompatibleReductionLift s f g) (v : Fin 2 → K) :
    ∀ n : ℕ, ∃ c : L, c ≠ 0 ∧ g.arithmeticAction_1^[n] (fun i => s (v i)) = c • fun i => s (f.arithmeticAction_1^[n] v i)
  | 0 => ⟨1, one_ne_zero, by simp⟩
  | n + 1 => by
    obtain ⟨c, hc, h⟩ := iterate_action_eq_nonzero_smul first_period_eq s f g hl v n
    obtain ⟨a, ha, hF, hG⟩ := hl
    have hom := (first_period_eq L de g).2.2.2.2.2.2.2.2
    refine ⟨c ^ de * a, mul_ne_zero (pow_ne_zero _ hc) ha, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, hom,
      arithmetic_action_base_change s f g a hF hG, smul_smul]

theorem matrix_substitution_map (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (j : Fin 2) :
    matrix_substitution_1 (M.map s) j = (matrix_substitution_1 M j).map s := by
  simp [matrix_substitution_1, Matrix.map_apply]

theorem matrix_substitution_map_scalar (s : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (a : L)
    (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.bind₁ (matrix_substitution_1 (M.map s)) (MvPolynomial.C a * F.map s) =
      MvPolynomial.C a * (MvPolynomial.bind₁ (matrix_substitution_1 M) F).map s := by
  have hA : matrix_substitution_1 (M.map s) = fun j => (matrix_substitution_1 M j).map s := funext (matrix_substitution_map s M)
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.map_bind₁, hA]

theorem binary_pair_transform_scaled_map (s : K →+* L) (u : GL (Fin 2) K) (a : L) (F G : MvPolynomial (Fin 2) K)
    (i : Fin 2) :
    transform_binary_pair_1 (Matrix.GeneralLinearGroup.map s u) (MvPolynomial.C a * F.map s)
        (MvPolynomial.C a * G.map s) i =
      MvPolynomial.C a * (transform_binary_pair_1 u F G i).map s := by
  have hinv : (((Matrix.GeneralLinearGroup.map s u)⁻¹ : GL (Fin 2) L) :
      Matrix (Fin 2) (Fin 2) L) = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).map s := by
    rw [← map_inv]
    rfl
  simp only [transform_binary_pair_1, hinv]
  rw [matrix_substitution_map_scalar, matrix_substitution_map_scalar]
  simp only [map_add, map_mul, MvPolynomial.map_C, Matrix.GeneralLinearGroup.map_apply]
  ring

section NF
variable [NumberField K] [NumberField L]

theorem binary_pair_height_base_change (s : K →+* L) (de : ℕ) (a : L) (ha : a ≠ 0)
    (P : Fin 2 → MvPolynomial (Fin 2) K) (Q : Fin 2 → MvPolynomial (Fin 2) L)
    (hQ : ∀ i, Q i = MvPolynomial.C a * (P i).map s) :
    (finrank ℚ K : ℝ) * binary_pair_height de Q = finrank ℚ L * binary_pair_height de P := by
  have hc : indexed_coefficients de Q = a • fun p => s (indexed_coefficients de P p) := by
    funext p
    simp [indexed_coefficients, hQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [binary_pair_height]
  rw [hc, logHeight_smul_eq_logHeight _ ha]
  exact free_graded_generators K L _ s _

theorem homogeneous_bound_base_change {de : ℕ} (s : K →+* L) (f : HomogeneousBinaryMap K de) (g : HomogeneousBinaryMap L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * NumberFieldPolynomials_1.RationalBoxApproximation.hom_100 g = finrank ℚ L * NumberFieldPolynomials_1.RationalBoxApproximation.hom_100 f := by
  have h := binary_pair_height_base_change s de a ha ![f.F, f.G] ![g.F, g.G] (by
    intro i
    fin_cases i <;> simp [hF, hG])
  simp only [NumberFieldPolynomials_1.RationalBoxApproximation.hom_100]
  rw [mul_add, mul_add, h]
  ring

theorem size_base_change_le {de : ℕ} (s : K →+* L) (f : HomogeneousBinaryMap K de) (g : HomogeneousBinaryMap L de) (a : L) (ha : a ≠ 0)
    (hF : g.F = MvPolynomial.C a * f.F.map s) (hG : g.G = MvPolynomial.C a * f.G.map s) :
    (finrank ℚ K : ℝ) * size g ≤ finrank ℚ L * size f := by
  have transform_generated_degree : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have inst_normalized_inverse_data_linear : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hu : ∀ u : GL (Fin 2) K, (finrank ℚ K : ℝ) *
      binary_pair_height de (transform_binary_pair_1 (Matrix.GeneralLinearGroup.map s u) g.F g.G) =
        finrank ℚ L * binary_pair_height de (transform_binary_pair_1 u f.F f.G) := by
    intro u
    refine binary_pair_height_base_change s de a ha _ _ fun i => ?_
    rw [hF, hG, binary_pair_transform_scaled_map]
  have hbdd : BddBelow (Set.range fun u : GL (Fin 2) L => binary_pair_height de (transform_binary_pair_1 u g.F g.G)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact logHeight_nonneg _
  have hinf : (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, binary_pair_height de (transform_binary_pair_1 u g.F g.G)) /
      finrank ℚ L ≤ ⨅ u : GL (Fin 2) K, binary_pair_height de (transform_binary_pair_1 u f.F f.G) := by
    refine le_ciInf fun u => ?_
    rw [div_le_iff₀ inst_normalized_inverse_data_linear]
    calc (finrank ℚ K : ℝ) * (⨅ u : GL (Fin 2) L, binary_pair_height de (transform_binary_pair_1 u g.F g.G))
        ≤ finrank ℚ K * binary_pair_height de (transform_binary_pair_1 (Matrix.GeneralLinearGroup.map s u) g.F g.G) :=
          mul_le_mul_of_nonneg_left (ciInf_le hbdd _) transform_generated_degree.le
      _ = finrank ℚ L * binary_pair_height de (transform_binary_pair_1 u f.F f.G) := hu u
      _ = binary_pair_height de (transform_binary_pair_1 u f.F f.G) * finrank ℚ L := mul_comm _ _
  rw [div_le_iff₀ inst_normalized_inverse_data_linear] at hinf
  simp only [size]
  rw [mul_add, mul_add]
  nlinarith [hinf]

theorem compatible_lift_height_bound (first_period_eq : NumberFieldPolynomials_1.RationalBoxApproximation.integer_exponent_data) (hM3 : NumberFieldPolynomials_1.RationalBoxApproximation.lie_word_functional_list) {de : ℕ} (hde : 2 ≤ de) (s : K →+* L)
    (f : HomogeneousBinaryMap K de) (g : HomogeneousBinaryMap L de) (hl : NumberFieldPolynomials_1.RationalBoxApproximation.CompatibleReductionLift s f g) (v : Fin 2 → K)
    (height_cons_one_le_sum : v ≠ 0) :
    (finrank ℚ K : ℝ) * NumberFieldPolynomials_1.RationalBoxApproximation.wed_100 g (fun i => s (v i)) = finrank ℚ L * NumberFieldPolynomials_1.RationalBoxApproximation.wed_100 f v := by
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have intermediate_field_valuation_condition_holds_3 : (fun i => s (v i)) ≠ 0 := by
    intro h
    apply height_cons_one_le_sum
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    exact s.injective (by rw [hi]; simp)
  have h_loc_24011 := ((hC L g _ intermediate_field_valuation_condition_holds_3).1).const_mul (finrank ℚ K : ℝ)
  have conjugate_field_at := ((hC K f v height_cons_one_le_sum).1).const_mul (finrank ℚ L : ℝ)
  have hseq : (fun n : ℕ => (finrank ℚ K : ℝ) *
      (logHeight (g.arithmeticAction_1^[n] (fun i => s (v i))) / (de : ℝ) ^ n)) =
      fun n : ℕ => (finrank ℚ L : ℝ) * (logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n) := by
    funext n
    obtain ⟨c, hc, h⟩ := iterate_action_eq_nonzero_smul first_period_eq s f g hl v n
    rw [h, logHeight_smul_eq_logHeight _ hc, mul_div_assoc', mul_div_assoc',
      free_graded_generators K L (Fin 2) s _]
  rw [hseq] at h_loc_24011
  exact tendsto_nhds_unique h_loc_24011 conjugate_field_at

end NF

end Lift

theorem box_field_condition_of_analytic_indices (first_period_eq : NumberFieldPolynomials_1.RationalBoxApproximation.integer_exponent_data) (h_arg_3768 : NumberFieldPolynomials_1.RationalBoxApproximation.FreeGradedGenerators) (hM3 : NumberFieldPolynomials_1.RationalBoxApproximation.lie_word_functional_list) : NumberFieldPolynomials_1.RationalBoxApproximation.number_field_polynomial_lifting := by
  intro de hde K L _ _ _ _ s f g hl
  obtain ⟨a, ha, hF, hG⟩ := hl
  exact ⟨homogeneous_bound_base_change s f g a ha hF hG, size_base_change_le s f g a ha hF hG, fun v height_cons_one_le_sum =>
    ⟨compatible_lift_height_bound first_period_eq hM3 hde s f g ⟨a, ha, hF, hG⟩ v height_cons_one_le_sum, iterate_action_eq_nonzero_smul first_period_eq s f g ⟨a, ha, hF, hG⟩ v⟩⟩

end NumberFieldPolynomials_1.M
