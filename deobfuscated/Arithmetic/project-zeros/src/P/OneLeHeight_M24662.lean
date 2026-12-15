module

public import P.MapRationalBinaryMonomialRow_M15869
public import P.SublatticeInjectiveMatrixBound_M48806
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.ExistsMarkedCurveFamily_M13905
public import P.PowUnit_M60539
public import P.BasePowMono_M19577
public import P.RatioMultiplierMono_M87874
public import P.ExistsFactorialMatrixInverse_M26866
public import P.RatioMultiplierMono_M85829
public import P.LogQuadraticBound_M35134

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.CoordinateFrameHypotheses
open Ari_102 MetricCone PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem generated_sublattice_unimodular_tuple (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.GeneratedSublattice (unimodular_tuple_subspace E s n e) :=
  DenseRationalPlaceSystem.generated_sublattice_finset_inf fun v => DenseRationalPlaceSystem.generated_sublattice_map_2 _ (DenseRationalPlaceSystem.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem symmetric_power_mul_inverse (g : Matrix (Fin 2) (Fin 2) ℚ) (hg : g.det ≠ 0) (e : ℕ) :
    weighted_atlas_transform.symmetric_power_matrix g e * weighted_atlas_transform.symmetric_power_matrix g⁻¹ e = 1 := by
  rw [← weighted_atlas_transform.symmetric_power_matrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), weighted_atlas_transform.symmetric_power_matrix_one]

theorem pow_le_unimodular_coordinate_submodule (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (v : Fin k) (a : ℤ) (e : ℕ) {U : A.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℕ))) : int_102.Sub.pow (Fin e) U ≤ unimodular_coordinate_submodule E v a e := by
  rw [← int_102.Sub.map_id_pow (symmetric_power_mul_inverse (E.g v) (E.det v) e) U]
  refine int_102.Sub.map_monomial_1 _ ?_
  rw [← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral]
  exact weighted_atlas_transform.submodule_family_sum_mono hU

theorem cast_smul_one_matrix {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℤ) :
    cast_int_matrix ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext i j
  simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem one_le_height_3 (hk : 1 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) : 1 ≤ E.H := by
  by_contra h
  have hH : E.H = 0 := by omega
  have hb := E.bound ⟨0, hk⟩
  rw [hH] at hb
  have hz : E.exists_factorial_unit_threshold_of_std ⟨0, hk⟩ = 0 := by
    ext i j
    have hij : (E.exists_factorial_unit_threshold_of_std ⟨0, hk⟩ i j).natAbs ≤ valued_linear_size (E.exists_factorial_unit_threshold_of_std ⟨0, hk⟩) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std ⟨0, hk⟩ p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    exact Int.natAbs_eq_zero.mp (by omega)
  have h1 := E.one ⟨0, hk⟩
  rw [hz, Matrix.det_zero] at h1
  exact zero_ne_one h1

theorem one_le_sum_filtration_weights (hk : 1 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : WeightedLatticeFiltration E s W) : 1 ≤ ∑ v, s v :=
  (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))


theorem weighted_derivative_sum_bound (hk : 1 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : WeightedLatticeFiltration E s W) (n : ℤ) :
    Fin_101.eta_100 (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1))
        (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * Fin_101.eta_100 (W (n - 3)) := by
  have exists_square_parameter_configuration : ∀ p : (Σ v, Fin (s v)), (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [DenseRationalPlaceSystem.is_big_o_finset_sum, Fin_101.measure_sum_index_submodule, weighted_atlas_transform.rank_direct_sum_eq_sum]
  have h1 := tuple_rank_upper_bound E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), Fin_101.eta_100 ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) ≤
      ∑ _p : (Σ v, Fin (s v)), Fin_101.eta_100 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => Fin_101.ratio_multiplier_mono (exists_square_parameter_configuration p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), Fin_101.eta_100 (W (n - 3)) = (∑ v, s v : ℕ) * Fin_101.eta_100 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

theorem tuple_degree_sum_bound (d : SubspaceDegree A) (hk : 1 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : WeightedLatticeFiltration E s W) (n : ℤ) :
    d.deg (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2))) -
        36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (unimodular_tuple_subspace E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) := by
  have h_le_8156 := one_le_sum_filtration_weights hk E hW
  have hle_101 := one_le_height_3 hk E
  obtain ⟨ConvexEquivariantParametrization, hinj, hN, h_measurable_43⟩ := exists_block_matrix_extension hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  set Z := weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2) with int_109
  have h_loc_4923 : ∀ p : (Σ v, Fin (s v)), A.GeneratedSublattice ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) :=
    fun p => (E.fin p.1).2 _
  have h_loc_10887 : A.GeneratedSublattice (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) Z) :=
    DenseRationalPlaceSystem.generated_sublattice_combine (generated_sublattice_unimodular_tuple E s n _) (DenseRationalPlaceSystem.generated_sublattice_product h_loc_4923)
  have h_loc_7578 : A.GeneratedSublattice (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral]
    exact DenseRationalPlaceSystem.generated_sublattice_product fun _ => hW.word _
  have hle : int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) Z := by
    rw [int_102.Sub.pow_sum_index]
    refine int_102.Sub.sum_index_submodule_mono (le_iInf fun v => pow_le_unimodular_coordinate_submodule E v _ _ fun i => ?_) ?_
    · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
      have h2 := hW.le v n
      have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℕ)) :=
        (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
      exact h1.trans (h2.trans h3)
    · rw [← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral]
      refine weighted_atlas_transform.submodule_family_sum_mono fun p => ?_
      have h2 := hW.le p.1 (n + 1)
      rw [show n + 1 + 1 = n + 2 by ring] at h2
      refine h2.trans ((E.z p.1).anti ?_)
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]
  have hN' : rational_matrix_height_bound (cast_int_matrix ℚ ConvexEquivariantParametrization) (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
    push_cast
    exact hN
  have hN1 : 1 ≤ (2 * E.H) ^ (3 * ∑ v, s v) := Nat.one_le_pow _ _ (by omega)
  have hrel := sublattice_injective_matrix_bound d h_loc_10887 h_loc_7578 hle ConvexEquivariantParametrization hinj hN1 hN'
  rw [h_measurable_43] at hrel
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have h_loc_14793 : Fin_101.eta_100 (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix ConvexEquivariantParametrization (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      Fin_101.eta_100 (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    obtain ⟨s', q, hq, hs'⟩ := exists_factorial_matrix_inverse hinj
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    refine SubspaceMeasure.bounded_ratio_of_right_inverse (s := ((q : ℚ)⁻¹) • cast_int_matrix ℚ s') ?_ _
    rw [Matrix.smul_mul, ← FiniteMatrix_5.cast_int_matrix_mul, hs', cast_smul_one_matrix, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have h_loc_2541 : DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix ConvexEquivariantParametrization (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      int_102.Sub.pow (Fin (2 * ∑ v, s v + 1 + ∑ v, s v)) (W (n + 2)) := by
    refine Fin_101.eq_of_le_of_rank_ge (int_102.Sub.map_pow_le_pow_1 _ _) ?_
    rw [h_loc_14793, Fin_101.matrix_bounds_of_pow, Fin_101.matrix_bounds_of_pow, hcard, Fintype.card_fin]
  have h_le_2070 : d.deg (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix ConvexEquivariantParametrization (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) =
      d.deg (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) := by
    rw [h_loc_2541, ← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral, ← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral,
      d.sum_transform_degree fun _ => hW.word _, d.sum_transform_degree fun _ => hW.word _]
    simp [Finset.sum_const, hcard]
  have h_loc_11941 : d.deg (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) Z) =
      d.deg (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) +
        ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) := by
    rw [d.sum_index_submodule _ _ (generated_sublattice_unimodular_tuple E s n _) (DenseRationalPlaceSystem.generated_sublattice_product h_loc_4923), d.sum_transform_degree h_loc_4923]
  have h_le_5901 : Fin_101.eta_100 (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) Z) ≤
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * Fin_101.eta_100 (W (n - 3)) := weighted_derivative_sum_bound hk E hW n
  have h_loc_16519 : Fin_101.eta_100 (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * Fin_101.eta_100 (W (n + 2)) := by
    rw [Fin_101.matrix_bounds_of_pow, hcard]
  have h_le_5243 : Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (3 * ∑ v, s v : ℕ) * Real.log (2 * E.H) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hle_124 : 0 ≤ Real.log (2 * (E.H : ℝ)) :=
    Real.log_nonneg (by have h : (1 : ℝ) ≤ E.H := (by exact_mod_cast hle_101); linarith)
  have hΔ : 0 ≤ Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2)) :=
    sub_nonneg.2 (Fin_101.ratio_multiplier_mono (hW.anti (by omega)))
  have exists_homogeneous_specialization : 3 * scaled_observable_preserves_invariant_tensors (Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) +
      2 * Fintype.card (Fin (2 * ∑ v, s v + 1 + ∑ v, s v))) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    rw [hcard, Fintype.card_fin]
    have h1 : scaled_observable_preserves_invariant_tensors (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ scaled_observable_preserves_invariant_tensors (12 * ∑ v, s v) :=
      integral_bound_mono_1 (by omega)
    have h2 : scaled_observable_preserves_invariant_tensors (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold scaled_observable_preserves_invariant_tensors
      push_cast
      ring_nf
    linarith
  have height_bound_prod : (Fin_101.eta_100 (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) Z) -
      Fin_101.eta_100 (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) *
        Real.log (((2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) ≤
      12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2))) := by
    rw [h_le_5243, h_loc_16519]
    have hsg : (1 : ℝ) ≤ (∑ v, s v : ℕ) := by exact_mod_cast h_le_8156
    have hl : Fin_101.eta_100 (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) Z) -
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * Fin_101.eta_100 (W (n + 2)) ≤
        ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2))) := by
      linarith
    have hc : (0 : ℝ) ≤ ((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by positivity
    calc _ ≤ ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * (Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2))) *
          (((3 * ∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H)) := mul_le_mul_of_nonneg_right hl hc
      _ ≤ _ := by
        have hS : (1 : ℝ) ≤ ∑ v, (s v : ℝ) := by exact_mod_cast h_le_8156
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ)) (mul_nonneg hle_124 hΔ))
          (by linarith : (0 : ℝ) ≤ ∑ v, (s v : ℝ) - 1), mul_nonneg hle_124 hΔ]
  rw [h_le_2070, h_loc_11941] at hrel
  have hP := height_bound_prod
  have hM := exists_homogeneous_specialization
  linarith

end com_125.CoordinateFrameHypotheses
