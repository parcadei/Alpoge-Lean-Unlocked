module
public import P.MultisetIndexedSubspaceZero_M52913
public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
public import P.MapAddLeSup_M69789
public import P.MatrixActionMemOfMapsLe_M07785
public import P.RelSupAddRelInf_M21322
public import P.RatioMultiplierMono_M87874

@[expose] public section

open Polynomial
open scoped ENNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.weighted_atlas_transform

theorem subspace_measure_bound {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.PrincipalPartBasis X) (hY : T.PrincipalPartBasis Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ int_102.Sub.exi_108 t ⊥ ≤ Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q X) :
    ENNReal.ofReal (q * (T.exi_111 X - T.exi_111 Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [RelativeSubmoduleMeasure.relative_measure_map T.toRelativeSubmoduleMeasure t hYX]
  refine le_trans ?_ (RelativeSubmoduleMeasure.rel_antitone_right_1 T.toRelativeSubmoduleMeasure X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.exi_111 X) ≤ T.rel X (Y ⊔ T.exists_uniform_valuation_bound_of_is_algebraic q X) + ENNReal.ofReal (q * T.exi_111 Y) := by
    rw [← PolynomialMatrixMethods.principal_basis_power_measure hX hYX hq, ← T.toRelativeSubmoduleMeasure.rel_inf_right Y (T.exists_uniform_valuation_bound_of_is_algebraic q (T.o.pow ι)), hY.2.2 q hq, hY.rel_transform_eq hq]
  have hrk : 0 ≤ q * T.exi_111 Y := mul_nonneg hq (by unfold Closed_1.exi_111; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel

theorem linear_form_matrix_expansion {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (p : ℤ × ℤ) (d : ℕ) :
    linear_form_mul_matrix p.2 (-p.1) d = (p.2 * g 1 1 + p.1 * g 1 0) • linear_form_mul_matrix (g 0 0) (g 0 1) d +
      (-(g 0 0 * p.1 + g 0 1 * p.2)) • linear_form_mul_matrix (g 1 0) (g 1 1) d := by
  rw [Matrix.det_fin_two] at hg
  have e1 : p.2 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 0 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 0 := by
    linear_combination (-p.2) * hg
  have e2 : -p.1 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 1 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 1 := by
    linear_combination p.1 * hg
  ext i j
  simp only [linear_form_mul_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · omega
  · linear_combination e1
  · linear_combination e2
  · ring

theorem padic_multiset_weight {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) :
    ENNReal.ofReal (padicValInt ℓ (E.u v p) * (Fin_101.eta_100 (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)) -
        Fin_101.eta_100 (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1)))) ≤
      (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))).map (binary_monomial_row p (d + 1)))
        ((A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))).map (binary_monomial_row p (d + 1))) := by
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  have h_loc_8203 : E.toData_1.uniform_polynomial_criterion (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hoff.1 ?_, fun w h => hoff.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      show ((p.1 : ℚ), (p.2 : ℚ)) = 0
      rw [h1, h2]
      rfl
    · simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, eventually_bounded_family_relation_of_mem_adjoin] at h ⊢
      linear_combination -h
  have hBc : (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)).exi_108 (linear_form_mul_matrix (p.2 : ℚ) (-(p.1 : ℚ)) d) =
      multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d :=
    linear_form_map_eq_subspace E.toData_1 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ)) h_loc_8203 hcard
  have exists_det_difference_representation : DenseRationalPlaceSystem.local_bound_matrix_image (binary_monomial_row p (d + 1)) (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)) =
      DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (linear_form_mul_matrix p.2 (-p.1) d) (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d) := by
    simp only [DenseRationalPlaceSystem.local_bound_matrix_image, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix]
    rw [PrimeMatrixConstructions.cast_binary_monomial_row, binary_monomial_bound_of_ne_zero hoff.1 d, PrimeMatrixConstructions.cast_linear_form_matrix, Int.cast_neg, ← hBc,
      int_102.Sub.map_inf_preimage_eq, inf_comm]
    rfl
  obtain ⟨s, hs⟩ := PrimeMatrixConstructions.exists_left_inverse_linear_form_matrix hp.symm.neg_right d
  have h_loc_1268 : A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)) ⊓ int_102.Sub.exi_108 (binary_monomial_row p (d + 1)) ⊥ =
      (A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d)).map (linear_form_mul_matrix p.2 (-p.1) d) := by
    rw [← DenseRationalPlaceSystem.map_inf_int_matrix_ker, exists_det_difference_representation, DenseRationalPlaceSystem.map_split_matrix_image ℓ hs]
  have h_loc_23310 : linear_form_mul_matrix p.2 (-p.1) d = (p.2 * E.exists_factorial_unit_threshold_of_std v 1 1 + p.1 * E.exists_factorial_unit_threshold_of_std v 1 0) • linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 0 0) (E.exists_factorial_unit_threshold_of_std v 0 1) d +
      (-E.u v p) • linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 1 0) (E.exists_factorial_unit_threshold_of_std v 1 1) d := linear_form_matrix_expansion (E.one v) p d
  have h_loc_19980 := (A.prime_congruence_1 ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d)).1
  have hX := A.prime_congruence_1 ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))
  have hY := A.prime_congruence_1 ℓ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))
  have h1 : (A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d)).map (linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 0 0) (E.exists_factorial_unit_threshold_of_std v 0 1) d) ≤
      A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1)) := by
    refine (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone ?_)
    have symplectic_entry_eq_dot_product : ((E.exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : ℚ) = E.toData_1.g v 0 0 := by rw [E.cast v]; rfl
    have h_loc_17818 : ((E.exists_factorial_unit_threshold_of_std v 0 1 : ℤ) : ℚ) = E.toData_1.g v 0 1 := by rw [E.cast v]; rfl
    rw [PrimeMatrixConstructions.cast_linear_form_matrix, indexed_subspace_linear_image E.toData_1 (d + 1) v m d, symplectic_entry_eq_dot_product, h_loc_17818]
    exact int_102.Sub.map_comap_le_1 _ _
  have h2 : (A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d)).map (linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 1 0) (E.exists_factorial_unit_threshold_of_std v 1 1) d) ≤
      A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)) := by
    refine (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone ?_)
    rw [PrimeMatrixConstructions.cast_linear_form_matrix]
    exact map_linear_form_le_succ E.toData_1 hcard _ _
  have finite_group_eq : (A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d)).map (linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 1 0) (E.exists_factorial_unit_threshold_of_std v 1 1) d) ∈
      (A.pl ℓ).T.C (Fin (d + 1)) := (A.pl ℓ).T.matrix_mem_1 _ _ h_loc_19980.1
  have hu0 : -E.u v p ≠ 0 := neg_ne_zero.2 (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hoff v)
  have com_102 : padicValInt ℓ (-E.u v p) = padicValInt ℓ (E.u v p) := by simp [padicValInt]
  have h2' : (A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d)).map
        ((-E.u v p) • linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 1 0) (E.exists_factorial_unit_threshold_of_std v 1 1) d) ≤
      (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ (E.u v p)) (A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))) := by
    have eval2_smul_of_is_homogeneous : (-E.u v p) • linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 1 0) (E.exists_factorial_unit_threshold_of_std v 1 1) d =
        ((-E.u v p) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) * linear_form_mul_matrix (E.exists_factorial_unit_threshold_of_std v 1 0) (E.exists_factorial_unit_threshold_of_std v 1 1) d := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [eval2_smul_of_is_homogeneous, ← int_102.Sub.ring_map_comp_compatible, A.exists_monic_annihilator_of_commute ℓ _ finite_group_eq _ hu0, com_102]
    exact (Closed_1.transform_le_transform_iff _ finite_group_eq hX.1.1).2 h2
  have hK : A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)) ⊓ int_102.Sub.exi_108 (binary_monomial_row p (d + 1)) ⊥ ≤
      A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1)) ⊔
        (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ (E.u v p)) (A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))) := by
    rw [h_loc_1268, h_loc_23310]
    exact (PolynomialMatrixMethods.map_add_le_sup _ _ _).trans (sup_le_sup ((int_102.Sub.map_smul_le _ _ _).trans h1) h2')
  have h_loc_3471 := subspace_measure_bound hX.1 hY.1
    ((A.disjoint_average_norm_dist_bounds ℓ).monotone (multiset_indexed_subspace_le_cons E.toData_1 (by omega) v)) (binary_monomial_row p (d + 1)) (Nat.cast_nonneg _) hK
  rwa [hX.2, hY.2] at h_loc_3471

end com_125
