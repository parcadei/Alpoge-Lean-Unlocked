module

public import P.IndexedAuxiliaryPolynomial_M67033
public import P.CastIntMatrixFromCols_M85005
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

theorem shift_matrix_entry_eq_coeff {K : Type} [Field K] (c : K) (e : ℕ) (i j : Fin e) :
    symmetric_power_matrix !![1, -c; 0, 1] e i j = ((Polynomial.X - Polynomial.C c) ^ (j : ℕ)).coeff i := by
  have h0 : matrix_row_polynomial !![1, -c; 0, 1] 0 = Polynomial.X - Polynomial.C c := by
    simp [matrix_row_polynomial, sub_eq_add_neg]
  have h1 : matrix_row_polynomial !![1, -c; 0, 1] 1 = 1 := by
    simp [matrix_row_polynomial]
  simp only [symmetric_power_matrix, h0, h1, one_pow, mul_one]

theorem sum_shift_coeff_mul_binomial {K : Type} [Field K] (c : K) (n i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((Polynomial.X - Polynomial.C c) ^ j).coeff i * ((n.choose j : K) * c ^ (n - j)) =
      if i = n then 1 else 0 := by
  have h_loc_10850 : (Polynomial.X : K[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C c) ^ j * Polynomial.C ((n.choose j : K) * c ^ (n - j)) := by
    have hX : (Polynomial.X : K[X]) = (Polynomial.X - Polynomial.C c) + Polynomial.C c := by ring
    conv_lhs => rw [hX]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, C_pow, map_natCast]
    ring
  have h := congrArg (fun p : K[X] => p.coeff i) h_loc_10850
  simp only [coeff_X_pow, finset_sum_coeff, coeff_mul_C] at h
  exact h.symm

theorem shift_matrix_mul_cast_eq_one {K : Type} [Field K] (c : ℤ) (e : ℕ) :
    symmetric_power_matrix !![1, -(c : K); 0, 1] e * cast_int_matrix K (integer_coefficient_matrix_1 c e e) = 1 := by
  ext i n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [shift_matrix_entry_eq_coeff, cast_int_matrix, Matrix.map_apply, integer_coefficient_matrix_1, Matrix.of_apply]
  push_cast
  let g : ℕ → K := fun j =>
    ((Polynomial.X - Polynomial.C (c : K)) ^ j).coeff (i : ℕ) * (((n : ℕ).choose j : K) * (c : K) ^ ((n : ℕ) - j))
  have hsum : ∑ j : Fin e, g j = ∑ j ∈ Finset.range (n + 1), g j := by
    rw [(Finset.sum_range g).symm]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
    · simp only [Finset.mem_range] at hj ⊢
      omega
    · simp only [Finset.mem_range, not_lt] at hj
      simp only [g]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  refine (hsum.trans (sum_shift_coeff_mul_binomial (c : K) (n : ℕ) (i : ℕ))).trans ?_
  simp [Fin.ext_iff]

theorem cast_translation_matrix {K : Type} [Field K] (c : ℤ) (b e : ℕ) :
    cast_int_matrix K (integer_coefficient_matrix_1 c b e) = induced_rectangular_matrix !![1, -(c : K); 0, 1] b e := by
  have hinv : (symmetric_power_matrix !![1, -(c : K); 0, 1] e)⁻¹ = cast_int_matrix K (integer_coefficient_matrix_1 c e e) :=
    Matrix.inv_eq_right_inv (shift_matrix_mul_cast_eq_one c e)
  rw [induced_rectangular_matrix, hinv]
  ext j n
  rw [Matrix.mul_apply]
  simp only [trunc, cast_int_matrix, Matrix.map_apply, integer_coefficient_matrix_1, Matrix.of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have : (j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · have hc : (n : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz : ∀ k : Fin e, (if (j : ℕ) = k then (1 : K) else 0) = 0 := fun k => by
      have : (j : ℕ) ≠ k := by omega
      simp [this]
    simp [hz, hc]

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem node_valuation_exponent_bound (ℓ : Nat.Primes) {𝔟 : SaturatedSiegelFamilyData A.M} (h_loc_701 : 𝔟.polynomial_measure_principle) (b : ℕ) (m : Fin k) :
    Filter.Tendsto (fun e => (A.pl ℓ).T.exi_111 (local_model_submodule_1 F ℓ 𝔟 b e m)) Filter.atTop
      (nhds (b * 𝔟.exi_111 - com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b)) := by
  have hkv : com_125.kronecker_mul_vec_apply_1 ℓ (F.node m : ZMod ℓ) = ((F.node m : ℤ) : prime_field_alg_closure ℓ) := by
    rw [com_125.kronecker_mul_vec_apply_1, ZMod.natCast_val, ZMod.cast_intCast]
    exact dvd_refl _
  have wed_100 : projective_point_matrix (com_125.exists_complex_point_of_maximal_ideal ℓ (F.node m : ZMod ℓ)) = !![1, -((F.node m : ℤ) : prime_field_alg_closure ℓ); 0, 1] := by
    simp only [projective_point_matrix, com_125.exists_complex_point_of_maximal_ideal, OnePoint.elim_some, hkv]
  have hrk : ∀ e, Fin_101.eta_100 (M := (A.res ℓ).M) ((com_125.restrict_siegel_family ℓ 𝔟 e).map
      (induced_rectangular_matrix (projective_point_matrix (com_125.exists_complex_point_of_maximal_ideal ℓ (F.node m : ZMod ℓ))) b e)) = (A.pl ℓ).T.exi_111 (local_model_submodule_1 F ℓ 𝔟 b e m) := by
    intro e
    rw [local_model_submodule_1, ← com_125.submodule_measure_matrix_bound ℓ (integer_coefficient_matrix_1 (F.node m) b e) (𝔟.b e), wed_100, cast_translation_matrix]
    rfl
  have hlim : (b : ℝ) * 𝔟.exi_111 - com_125.valuation_pow_degree_le_of_total_degree_le ℓ 𝔟 (F.node m : ZMod ℓ) b =
      Fin_101.eta_100 (com_125.model_fiber_subspace ℓ 𝔟 (F.node m : ZMod ℓ) b) := by
    unfold com_125.valuation_pow_degree_le_of_total_degree_le
    ring
  rw [hlim]
  exact (com_125.tendsto_finite_rank_measure_2 ℓ 𝔟 (F.node m : ZMod ℓ) b).congr hrk

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors
