import P.IntegralMatrixRelation_M97191
import P.Kappa31_M73054
import P.FieldTowerDerivationPropertyOfUniformi_M59609
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial _root_.NumberField w_arith

def kappa29_1 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22_1 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem uniform_bounds_of_parameter_estimates {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → uniform_parameter_bounds d (polynomial_index_family_1 N q d (kappa5_1 N t)) (polynomial_entry_index N q d (kappa5_1 N t))
      (kappa10_1 N q t + 1) (d + 1) (5 * kappa22_1 N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : fueter_polya_parameters_of_uniform_bounds) (hP : matrix_entry_polynomial_total_degree_bound) (hD : log_discr_le_packing_height_condition) (hF : five_parameter_bound_condition cF) (hA : number_field_equation_condition) :
    complex_transform_bound_spec fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd pair_indexed_matrix hB T h_loc_6440 arithmetic_parameter_bound_3 y hy c a J hc nonvanishing_on_closed_ball_of_frequently height_bihomogeneous_le polynomial_differentiation exh_100 h_arg_5422 log_height_le_of_size_bound h_loc_11950 hvol blo_104
      ξ hξ h_loc_14558
  by_contra hcon
  push_neg at hcon
  have exists_normalized_moment_derivative : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨extension_size_le, hcR, hdk, uniform_intermediate_valuation_condition_1, hgk, exists_weighted_homogeneous_monic_relation⟩ := hP N q d t u hN exists_normalized_moment_derivative
  obtain ⟨hD0, hD1⟩ := hD F q N pair_indexed_matrix
  have matrix_comparison_of_local_data : 0 < kappa22_1 N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * packing_matrix_height pair_indexed_matrix := ⟨_, rfl⟩
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have h_le_3732 : (1 : ℝ) ≤ packing_matrix_height pair_indexed_matrix := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * packing_matrix_height pair_indexed_matrix ≤ J := by
    simp only [← hQ] at blo_104
    push_cast at blo_104
    exact blo_104
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * packing_matrix_height pair_indexed_matrix =
      Q * o + Q * packing_matrix_height pair_indexed_matrix + o + packing_matrix_height pair_indexed_matrix := by rw [ho]; ring
  have h_le_1001 : 0 ≤ o := by rw [ho]; positivity
  have h_loc_6632 : (Q : ℝ) ≤ Q * packing_matrix_height pair_indexed_matrix := le_mul_of_one_le_right h_ne_zero_368 h_le_3732
  have group_admissibility : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * packing_matrix_height pair_indexed_matrix := mul_le_mul_of_nonneg_left
      hD1 h_ne_zero_368
  have hsum : (Q : ℝ) * o + Q * packing_matrix_height pair_indexed_matrix + o + packing_matrix_height pair_indexed_matrix ≤ J := e1 ▸ hJ'
  have h_le_1836 : 0 ≤ (Q : ℝ) * packing_matrix_height pair_indexed_matrix := mul_nonneg h_ne_zero_368 (by linarith only [h_le_3732])
  have h_le_2428 : 0 ≤ (Q : ℝ) * o := mul_nonneg h_ne_zero_368 h_le_1001
  have h_loc_1754 : (Q : ℝ) * o ≤ J := by linarith only [hsum, h_le_1836, h_le_1001, h_le_3732]
  have h_loc_10616 : (Q : ℝ) ≤ J := by linarith only [hsum, h_loc_6632, h_le_2428, h_le_1001, h_le_3732]
  have h_loc_5792 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
      linarith only [hsum, group_admissibility, h_le_2428, h_le_1001, h_le_3732]
  have h_loc_36 : o ≤ J := by linarith only [hsum, h_le_2428, h_le_1836, h_le_3732]
  obtain ⟨z, h_loc_13883, M, M₀, sec_103, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd pair_indexed_matrix hB T h_loc_6440 arithmetic_parameter_bound_3 y hy c a J hc nonvanishing_on_closed_ball_of_frequently height_bihomogeneous_le polynomial_differentiation exh_100 h_arg_5422 log_height_le_of_size_bound h_loc_11950 hvol (ho ▸
        h_loc_36) ξ hξ h_loc_14558 hcon
  rw [← ho] at fd
  have torsion_points := hO N q d t u hN exists_normalized_moment_derivative
  rw [← hQ] at torsion_points
  obtain ⟨p, hp, σ, h_loc_18412, hkp, hσ, h_loc_5765⟩ := hW d (polynomial_index_family_1 N q d (kappa5_1 N t)) (polynomial_entry_index N q d (kappa5_1 N
      t)) (kappa10_1 N q t + 1) (d + 1) (kappa22_1 N q d t u) Q Q
    matrix_comparison_of_local_data torsion_points F hd J z (matrix_entry_polynomial_1 N q d t (𝓞 F) pair_indexed_matrix h_loc_13883 M M₀ sec_103 j₁ j₂) polynomial_index_sequence (recursive_kappa_bound N q d t u)
    (polynomial_index_weight N q d t c' h') (recursive_height_bound_1 N q d t u h') (integral_matrix_statistic z pair_indexed_matrix M M₀) h_loc_10616 h_loc_5792 (fun l => ⟨fd.size l,
        fd.weight l⟩)
    (fun i => ⟨exists_weighted_homogeneous_monic_relation _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) h_ne_zero_368).trans h_loc_1754, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.height_data_reindex j (by omega)).1, (fd.height_data_reindex j (by omega)).2.1,
      (fd.height_data_reindex j (by omega)).2.2⟩) fd.ne fd.small
  have matrix_directional_derivative : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ integral_matrix_statistic z pair_indexed_matrix M M₀) → False := fun h1 h2 => h_loc_18412 (h1.trans h2)
  have h_loc_17359 : ¬ (p : ℤ) ∣ M := fun h => matrix_directional_derivative h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have h_loc_7399 : ¬ (p : ℤ) ∣ M₀ := fun h => matrix_directional_derivative h ((dvd_mul_left _ _).mul_right _)
  have dif_105 : ∀ i f, (σ i (pair_indexed_matrix f).det).coeff 0 ≠ 0 := fun i f =>
    translated_modular_norm.coeff_zero_ne_zero_of_prod_eq_int (hσ (pair_indexed_matrix f).det) (fun h => matrix_directional_derivative h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN exists_normalized_moment_derivative p hkp (𝓞 F) σ pair_indexed_matrix h_loc_13883 M M₀ sec_103 j₁ j₂ fd.valuation_automorphy_factor_le fd.derivation_criterion_of_generators h_loc_17359
      h_loc_7399 dif_105
    c' h' fd.valuation_det_le_of_span fd.hb
  have hz := h_loc_5765 _ hmem
  have up := translated_modular_norm.coeff_zero_ne_zero_of_prod_eq_int (hσ (z polynomial_index_family_1.exists_bounded_degree_map)) (fun h => matrix_directional_derivative h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have invariant_form_functional := translated_modular_norm.coeff_zero_ne_zero_of_prod_eq_int (hσ (z polynomial_index_family_1.g)) (fun h => matrix_directional_derivative h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have unit_of_sub_mem_nonunits := translated_modular_norm.coeff_zero_ne_zero_of_prod_eq_int (hσ (z polynomial_index_family_1.block_mem_lie_algebra_iff)) (fun h => matrix_directional_derivative h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, translated_modular_norm.eval_witt_variable_2] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (invariant_form_functional i)))) (pow_ne_zero _ (pow_ne_zero _ (unit_of_sub_mem_nonunits i)))) hz

theorem linear_independence_bound_of_matrix {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : faltings_coset_bound_1 B)
    (hW : fueter_polya_parameters_of_uniform_bounds) (hP : matrix_entry_polynomial_total_degree_bound) (hD : log_discr_le_packing_height_condition) (hF : five_parameter_bound_condition cF) (hA : number_field_equation_condition) :
    complex_transform_bound_spec (kappa29_1 B cF) := by
  refine uniform_bounds_of_parameter_estimates (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hd, hm, -⟩ := hP N q d t u hN hd
  have h : kappa22_1 N q d t u ≤ 5 * kappa22_1 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h)
    (hd.trans h)

theorem fueter_polya_bound_of_linear_bound {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : faltings_coset_bound_1 B) (hW : fueter_polya_parameters_of_uniform_bounds)
    (hP : matrix_entry_polynomial_total_degree_bound) (hD : log_discr_le_packing_height_condition) (hF : five_parameter_bound_condition cF) (hA : number_field_equation_condition) (hR : fueter_polya_of_complex_transform_spec) :
    fueter_polya_bound_spec (kappa30_1 (kappa29_1 B cF)) :=
  hR _ (linear_independence_bound_of_matrix hO hW hP hD hF hA)

theorem fueter_polya_bound_of_independence {B blockSize_1 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : polynomial_bound_condition B) (hO :
    block_size_condition blockSize_1)
    (torsion_points : fueter_polya_conjecture_1) (hW : fueter_polya_parameters_of_uniform_bounds) (hP : matrix_entry_polynomial_total_degree_bound) (hD : log_discr_le_packing_height_condition) (hF : five_parameter_bound_condition cF)
    (hA : number_field_equation_condition) (hR : fueter_polya_of_complex_transform_spec) : fueter_polya_bound_spec (kappa30_1 (kappa29_1 (kappa31_1 B blockSize_1) cF)) :=
  fueter_polya_bound_of_linear_bound (torsion_points B blockSize_1 hB hO) hW hP hD hF hA hR

end ExplicitBounds_1.EffectiveSubspace_1
