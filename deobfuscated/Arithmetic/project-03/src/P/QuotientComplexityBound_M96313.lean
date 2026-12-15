module
public import P.HolomorphicExt_M90009

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
open MvPolynomial Matrix w_arith.AnalyticHypotheses

public theorem quotient_complexity_bound : QuotientComplexityBound := by
  intro g M s T R U hM _ hR _
  have hg : 0 < g := by have := hM.1; omega
  have hmem : ∀ P, T.ρ P = 0 → P ∈ T.cone.I := fun P h => by rw [← T.evaluation_identity_1]; exact h
  let h_loc_10808 : relative_polynomial g := (T.c : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (distinguished_polynomial_index g ^ (g + 2))
  let V : rank_condition_space g M → Fin g → relative_polynomial g :=
    fun e j => algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiset {j} M e.1)
  have hD : ∀ E : Fin g → (framed_cone_polynomial_condition T R U).E, T.ρ ((framed_cone_polynomial_condition T R U).D E) =
      h_loc_10808 * (Matrix.of fun i j => V (E i) j).det := by
    intro E
    change T.ρ (T.D (Subtype.val ∘ E)) = _
    rw [T.map_matrix_element, rank_index_polynomial, map_mul, RingHom.map_det, mul_assoc]
    rfl
  refine ⟨fun E₀ E => hmem _ ?_, fun E₀ i j hij => hmem _ ?_, fun a e e' => hmem _ ?_⟩
  ·
    let A₀ : Matrix (Fin g) (Fin g) (relative_polynomial g) := Matrix.of fun i j => V (E₀ i) j
    let B : Matrix (Fin g) (Fin g) (relative_polynomial g) := Matrix.of fun i j => V (E i) j
    have height_bihomogeneous_le : ∀ i j, (Matrix.of fun i' j' => V (Function.update E₀ j (E i) i') j') = A₀.updateRow j (B i) := by
      intro i j
      ext i' j'
      by_cases h : i' = j
      · subst h
        simp [A₀, B]
      · simp [A₀, B, updateRow_apply, Function.update_apply, h]
    have hC : T.ρ.mapMatrix (Matrix.of fun i j => (framed_cone_polynomial_condition T R U).D (Function.update E₀ j (E i))) =
        h_loc_10808 • Matrix.of fun i j => (A₀.updateRow j (B i)).det := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hD, height_bihomogeneous_le, Matrix.smul_apply, of_apply, smul_eq_mul]
    have ten_101 : ∀ y : relative_polynomial g, y ^ g = y * y ^ (g - 1) := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, RingHom.map_det, hC, det_smul, det_row_replacements,
      Fintype.card_fin, hD, hD]
    change (h_loc_10808 * A₀.det) ^ g * (h_loc_10808 * B.det) = h_loc_10808 * A₀.det * (h_loc_10808 ^ g * (B.det * A₀.det ^ (g - 1)))
    rw [mul_pow, ten_101 A₀.det]
    ring
  ·
    rw [hD, Matrix.det_zero_of_row_eq hij, mul_zero]
    ext j'
    simp [Function.update_apply, hij]
  ·
    have hρ : T.ρ (∑ c, (framed_cone_polynomial_condition T R U).R a e e' c * X (.inl c)) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
        (∑ c, rank_condition_polynomial_index R (T.index_equiv_3 a) e e' (T.index_equiv_3 c) * theta_constant M (T.index_equiv_3 c)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, rho_framed_relation, T.map_X_inl]
    rw [hρ]
    convert map_zero (algebraMap (polynomial_index_space_1 g) (relative_polynomial g))
    apply holomorphic_ext_1
    intro p
    have hτ : Siegel_1 (matrix_of_coordinates p.1) := p.2
    have h : ∑ c', aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M)
        (theta_value_at_level M (matrix_of_coordinates p.1))) (R (T.index_equiv_3 a) e e' c') * theta_value_at_level M (matrix_of_coordinates p.1) c' = 0 :=
      ((hR (T.index_equiv_3 a) e e').2 _ hτ).1
    rw [map_sum, map_zero]
    simp only [map_mul]
    rw [Equiv.sum_comp T.index_equiv_3 (fun c' => holomorphic_subalgebra.value_1 p (rank_condition_polynomial_index R (T.index_equiv_3 a) e e' c') *
      holomorphic_subalgebra.value_1 p (theta_constant M c'))]
    simp only [theta_constant_value]
    have hsum : ∑ c', holomorphic_subalgebra.value_1 p (rank_condition_polynomial_index R (T.index_equiv_3 a) e e' c') *
        (p.1 none * theta_value_at_level M (matrix_of_coordinates p.1) c') = p.1 none ^ 4 * ∑ c', aeval (fun o : Option (Der_100 g M) =>
          o.elim (residue_character_component M) (theta_value_at_level M (matrix_of_coordinates p.1))) (R (T.index_equiv_3 a) e e' c') *
            theta_value_at_level M (matrix_of_coordinates p.1) c' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by rw [theta_eval_framed_relation hR p (T.index_equiv_3 a) e e' c']; ring
    rw [hsum, h, mul_zero]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
