module
public import P.HolomorphicExt_M90009

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
open MvPolynomial Matrix w_arith.AnalyticHypotheses Complex

private theorem theta_coordinate_derivative_formula {g M : ℕ} (p : complex_coordinate_domain g) (c : Der_100 g M) (t : polynomial_grid g) :
    holomorphic_subalgebra.value_1 p (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M c)) =
      t.elim (theta_value_at_level M (matrix_of_coordinates p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * theta_partial_derivative {q.1.1, q.1.2} M (matrix_of_coordinates p.1) 0 c := by
  rw [theta_constant, Derivation.leibniz, single_distinguished_apply]
  cases t with
  | none =>
    rw [polynomial_index_none_eq_zero, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show theta_partial_derivative 0 M (matrix_of_coordinates p.1) 0 c = theta_value_at_level M (matrix_of_coordinates p.1) c
    rw [theta_value_at_level, theta_value_eq_zero_shift]
  | some q =>
    rw [polynomial_index_pair_insert, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * theta_partial_derivative (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_of_coordinates p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * theta_partial_derivative (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_of_coordinates p.1) 0 c
    ring

private theorem det_mul_symmetric_row_pairing {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (w w' : Fin g → ℂ) (j k : Fin g) :
    N.det * (w j * w' k + w k * w' j) = ∑ i, (N.updateRow i w).det * (N i j * w' k + N i k * w' j) := by
  have h₁ := det_mul_eq_sum_update_row N w j
  have h₂ := det_mul_eq_sum_update_row N w k
  calc N.det * (w j * w' k + w k * w' j) = (N.det * w j) * w' k + (N.det * w k) * w' j := by ring
    _ = (∑ i, (N.updateRow i w).det * N i j) * w' k + (∑ i, (N.updateRow i w).det * N i k) * w' j := by
      rw [h₁, h₂]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

public theorem polynomial_complexity_condition_3 : grid_derivation_coordinate_pair_condition := by
  intro g M s T R U _ _ hR _ t
  obtain ⟨h_loc_23986, h_loc_16294⟩ : ∃ h_loc_23986 : Der_100 g M → polynomial_index_space_1 g,
      ∀ c, h_loc_23986 c = holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M c) := ⟨_, fun _ => rfl⟩
  have hu : ∀ c, grid_derivation_2 g t (T.ρ (X (.inl c))) =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (h_loc_23986 (T.index_equiv_3 c)) := fun c => by
    rw [T.map_X_inl, h_loc_16294]
    exact w_arith.AnalyticHypotheses.Derivation.square_zero_lift_algebra_map _ _
  obtain ⟨PB, h_loc_24806⟩ : ∃ PB : Der_100 g M → (framed_cone_polynomial_condition T R U).E → (framed_cone_polynomial_condition T R U).E → polynomial_index_space_1 g,
      ∀ a e e', PB a e e' = ∑ c, rank_condition_polynomial_index R a e e' c * h_loc_23986 c := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ (a : T.cone.θ) (e e' : (framed_cone_polynomial_condition T R U).E), (framed_cone_polynomial_condition T R U).conjugate_dual_list_criterion (fun l => T.ρ (X l)) a
      (fun l => grid_derivation_2 g t (T.ρ (X l))) e e' =
        algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (PB (T.index_equiv_3 a) e e') := by
    intro a e e'
    rw [h_loc_24806, map_sum, ← Equiv.sum_comp T.index_equiv_3]
    unfold ConePolynomialSystem.conjugate_dual_list_criterion
    exact Finset.sum_congr rfl fun c _ => by
      rw [← rho_eq_aeval_variables, rho_framed_relation T U a e e' c]
      dsimp only
      rw [hu, map_mul]
  have h_loc_20527 : ∀ (p : complex_coordinate_domain g) (a : Der_100 g M) (e e' : (framed_cone_polynomial_condition T R U).E),
      holomorphic_subalgebra.value_1 p (PB a e e') = t.elim 0 fun q => p.1 none ^ 4 * (2 * Real.pi * I) *
        (2 ^ g * theta_value_at_level M (matrix_of_coordinates p.1) a ^ 2 *
          (period_polynomial_coordinate (matrix_of_coordinates p.1) e q.1.1 * period_polynomial_coordinate (matrix_of_coordinates p.1) e' q.1.2 +
            period_polynomial_coordinate (matrix_of_coordinates p.1) e q.1.2 * period_polynomial_coordinate (matrix_of_coordinates p.1) e' q.1.1)) := by
    intro p a e e'
    have hτ : Siegel_1 (matrix_of_coordinates p.1) := p.2
    have h_le_4187 := (hR a e e').2 _ hτ
    have h₁ : ∑ c, aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M)
        (theta_value_at_level M (matrix_of_coordinates p.1))) (R a e e' c) * theta_value_at_level M (matrix_of_coordinates p.1) c = 0 := h_le_4187.1
    have h₂ : ∀ j k, 2 ^ g * theta_value_at_level M (matrix_of_coordinates p.1) a ^ 2 *
        (period_polynomial_coordinate (matrix_of_coordinates p.1) e j * period_polynomial_coordinate (matrix_of_coordinates p.1) e' k +
          period_polynomial_coordinate (matrix_of_coordinates p.1) e k * period_polynomial_coordinate (matrix_of_coordinates p.1) e' j) =
        ∑ c, aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M)
          (theta_value_at_level M (matrix_of_coordinates p.1))) (R a e e' c) * theta_partial_derivative {j, k} M (matrix_of_coordinates p.1) 0 c := h_le_4187.2
    rw [h_loc_24806, map_sum]
    have h_loc_5629 : ∀ c, holomorphic_subalgebra.value_1 p (rank_condition_polynomial_index R a e e' c * h_loc_23986 c) = p.1 none ^ 3 *
        (aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) (theta_value_at_level M (matrix_of_coordinates p.1)))
          (R a e e' c) * holomorphic_subalgebra.value_1 p (h_loc_23986 c)) := fun c => by
      rw [map_mul, theta_eval_framed_relation hR p a e e' c, mul_assoc]
    simp only [h_loc_5629]
    simp only [h_loc_16294, theta_coordinate_derivative_formula, ← Finset.mul_sum]
    cases t with
    | none =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₁, mul_zero]
    | some q =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₂ q.1.1 q.1.2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  intro a e e'
  refine ⟨?_, fun b => ?_, fun E₀ => ?_⟩
  ·
    rw [hP, hP]
    congr 1
    apply holomorphic_ext_1
    intro p
    rw [h_loc_20527, h_loc_20527]
    cases t with
    | none => rfl
    | some q => simp only [Option.elim_none, Option.elim_some]; ring
  ·
    have hB : theta_constant M (T.index_equiv_3 b) ^ 2 * PB (T.index_equiv_3 a) e e' = theta_constant M (T.index_equiv_3 a) ^ 2 * PB (T.index_equiv_3 b) e e' := by
      apply holomorphic_ext_1
      intro p
      simp only [map_mul, map_pow, theta_constant_value]
      rw [h_loc_20527, h_loc_20527]
      cases t with
      | none => simp
      | some q => simp only [Option.elim_none, Option.elim_some]; ring
    have h := congrArg (algebraMap (polynomial_index_space_1 g) (relative_polynomial g)) hB
    simp only [map_mul, map_pow] at h
    rw [hP, hP]
    show T.ρ (X (.inl b)) ^ 2 * _ = T.ρ (X (.inl a)) ^ 2 * _
    rw [T.map_X_inl, T.map_X_inl]
    exact h
  ·
    let h_loc_16032 : complex_coordinate_domain g → Matrix (Fin g) (Fin g) ℂ := fun p =>
      Matrix.of fun i j => period_polynomial_coordinate (matrix_of_coordinates p.1) (E₀ i) j
    have h_loc_12675 : ∀ (p : complex_coordinate_domain g) j, theta_matrix_value M (matrix_of_coordinates p.1) (Subtype.val ∘ Function.update E₀ j e) =
        ((h_loc_16032 p).updateRow j fun k => period_polynomial_coordinate (matrix_of_coordinates p.1) e k).det := by
      intro p j
      unfold theta_matrix_value
      congr 1
      ext i k
      simp only [of_apply, updateRow_apply, Function.comp_apply]
      split_ifs with h
      · subst h
        show theta_partial_derivative {k} M (matrix_of_coordinates p.1) 0 (Function.update E₀ i e i).1 =
          theta_partial_derivative {k} M (matrix_of_coordinates p.1) 0 e.1
        simp
      · show theta_partial_derivative {k} M (matrix_of_coordinates p.1) 0 (Function.update E₀ j e i).1 =
          theta_partial_derivative {k} M (matrix_of_coordinates p.1) 0 (E₀ i).1
        simp [h]
    have hB : rank_index_polynomial M (Subtype.val ∘ E₀) * PB (T.index_equiv_3 a) e e' =
        ∑ j, rank_index_polynomial M (Subtype.val ∘ Function.update E₀ j e) * PB (T.index_equiv_3 a) (E₀ j) e' := by
      apply holomorphic_ext_1
      intro p
      rw [map_mul, map_sum]
      simp only [map_mul, eval_rank_index_polynomial, h_loc_12675, h_loc_20527]
      have hA : theta_matrix_value M (matrix_of_coordinates p.1) (Subtype.val ∘ E₀) = (h_loc_16032 p).det := rfl
      rw [hA]
      cases t with
      | none => simp
      | some q =>
        simp only [Option.elim_none, Option.elim_some]
        have hc := det_mul_symmetric_row_pairing (h_loc_16032 p) (fun k => period_polynomial_coordinate (matrix_of_coordinates p.1) e k)
          (fun k => period_polynomial_coordinate (matrix_of_coordinates p.1) e' k) q.1.1 q.1.2
        calc p.1 none ^ (g + 2) * (h_loc_16032 p).det * (p.1 none ^ 4 * (2 * Real.pi * I) *
              (2 ^ g * theta_value_at_level M (matrix_of_coordinates p.1) (T.index_equiv_3 a) ^ 2 *
                (period_polynomial_coordinate (matrix_of_coordinates p.1) e q.1.1 * period_polynomial_coordinate (matrix_of_coordinates p.1) e' q.1.2 +
                  period_polynomial_coordinate (matrix_of_coordinates p.1) e q.1.2 * period_polynomial_coordinate (matrix_of_coordinates p.1) e' q.1.1)))
            = (p.1 none ^ (g + 2) * (p.1 none ^ 4 * (2 * Real.pi * I) *
                (2 ^ g * theta_value_at_level M (matrix_of_coordinates p.1) (T.index_equiv_3 a) ^ 2))) *
              ((h_loc_16032 p).det * (period_polynomial_coordinate (matrix_of_coordinates p.1) e q.1.1 * period_polynomial_coordinate (matrix_of_coordinates p.1) e' q.1.2 +
                period_polynomial_coordinate (matrix_of_coordinates p.1) e q.1.2 * period_polynomial_coordinate (matrix_of_coordinates p.1) e' q.1.1)) := by ring
          _ = _ := by
            rw [hc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [h_loc_16032, of_apply]; ring
    have h := congrArg (fun z => (T.c : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) z) hB
    simp only [map_mul, map_sum, Finset.mul_sum] at h
    have hD : ∀ E : Fin g → (framed_cone_polynomial_condition T R U).E, aeval (fun l => T.ρ (X l)) ((framed_cone_polynomial_condition T R U).D E) =
        T.c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M (Subtype.val ∘ E)) := fun E => by
      rw [← rho_eq_aeval_variables]
      exact T.map_matrix_element _
    simp only [ConePolynomialSystem.exists_torsion_scalar_translate, hD, hP]
    rw [mul_assoc, h]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
