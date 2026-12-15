module

public import P.PowMulModByMonic_M83759
public import P.TrdegOfIndependentCoordinatePolynomial_M18193
public import P.MeasureMapDifferenceBound_M60017

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem aeval_ne_zero_of_invariant_specialization (v : Fin k) : F.scaled_ball_mean_le_integral v ≠ 0 := by
  unfold IntegralNodeData.scaled_ball_mean_le_integral IntegralNodeData.indexed_int_polynomial
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem shifted_basis_coeff (i : ℕ) (v : Fin k) : ∃ q : ℚ[X], ∀ j < i,
    (q * ((F.indexed_int_polynomial v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0 := by
  set p : ℚ[X] := ((F.indexed_int_polynomial v).map (Int.castRingHom ℚ)).comp
    (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i with hp
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.eval_intCast_map]
    exact pow_ne_zero _ (by simpa [IntegralNodeData.scaled_ball_mean_le_integral] using aeval_ne_zero_of_invariant_specialization F v)
  have hcop : IsCoprime (Polynomial.X ^ i) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2
      (by rwa [Polynomial.X_dvd_iff])).pow_left
  obtain ⟨a, c, h⟩ := hcop
  refine ⟨c, fun j hj => ?_⟩
  have e : c * p = 1 - a * Polynomial.X ^ i := by rw [← h]; ring
  rw [e, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj),
    sub_zero]

theorem map_basis_le_model {b : ℕ} (B : ℕ → SaturatedSiegelFamilyData A.M) {i : ℕ} (hi : i ∈ pair_prime_index_set F.local_pair_relation b) (q : Fin k → ℚ[X])
    (e : ℕ) : ((B i).b e).map (RationalPlaceMatrix.polynomial_pair_matrix_2 F q i e) ≤ F.model_pair_submodule b B := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [IntegralNodeData.model_pair_submodule, int_102.Sub.mem_weighted_product_iff]
  intro v
  have hg : (F.E.g v).det ≠ 0 := by
    rw [F.E.cast v, F.node_value_eq v]
    simp [gal_200, Matrix.det_fin_two]
  have wed_100 : ((B i).b e).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation) *
      rectangular_polynomial_matrix (q v) i i * induced_rectangular_matrix (F.E.g v) i e) ≤ F.model_pair_subobject b B v := by
    rw [← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible]
    refine le_trans (int_102.Sub.map_monomial_1 _ (le_trans (int_102.Sub.map_monomial_1 _
      (com_125.map_le_glued_residue (B i) hg i e)) ((B i).analytic_expansion_mul hg (q v) i))) ?_
    unfold IntegralNodeData.model_pair_subobject paired_model_subobject
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ pair_prime_index_set F.local_pair_relation b) =>
      ((B i).exists_glued_residue_data (F.E.g v) i).map (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation))) i hi le_rfl
  exact int_102.Sub.le_iff_pointwise.1 wed_100 (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, by funext j; rfl⟩)

theorem lift_image_le_model_pair_image {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation) (B : ℕ → SaturatedSiegelFamilyData A.M) {i : ℕ}
    (hi : i ∈ pair_prime_index_set F.local_pair_relation b) (e : ℕ) :
    ((B i).b e).map (cast_int_matrix ℚ (lift F (2 * F.local_pair_relation - i) e)) ≤ (F.model_pair_submodule b B).map (cast_int_matrix ℚ F.lie_coordinate_transform) := by
  have h_loc_23023 : i ≤ 2 * F.local_pair_relation := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at ht
    calc t * b ≤ 2 * F.local_pair_relation / b * b := Nat.mul_le_mul_right b ht.2
      _ = 2 * F.local_pair_relation := Nat.div_mul_cancel h_mem_1178
  choose q hq using fun v => shifted_basis_coeff F i v
  rw [RationalPlaceMatrix.node_interpolation_of_inverse F h_loc_23023 q hq e, ← int_102.Sub.ring_map_comp_compatible]
  exact int_102.Sub.map_monomial_1 _ (map_basis_le_model F B hi q e)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors
