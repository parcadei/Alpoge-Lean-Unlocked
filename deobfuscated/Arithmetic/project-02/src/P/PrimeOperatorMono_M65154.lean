import P.HasDensityBound_M46407

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace has_density_bound

theorem singleton_matrix_mul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem singleton_matrix_mul_1 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem initial_term_expansion {R : Type} [CommRing R] (a : R) (e : ℕ) :
    weighted_atlas_transform.binary_monomial_row (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • weighted_atlas_transform.exists_geometric_bound_of_generators R e i := by
  ext x c
  simp [weighted_atlas_transform.binary_monomial_row, weighted_atlas_transform.exists_geometric_bound_of_generators, Matrix.sum_apply, Fin.val_inj]

theorem map_weighted_sum_le {K : Type} [Field K] {M : Fin_101.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V).map (weighted_atlas_transform.exists_geometric_bound_of_generators K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (weighted_atlas_transform.mem_coordinate_product_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [binary_map_apply_eq_sum, weighted_atlas_transform.exists_geometric_bound_of_generators, Fin.val_inj]

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes)

theorem prime_operator_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101) {S S' : (A.exi_101 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem average_operator_le {ι : Type} [Fintype ι] (t : Matrix Unit ι A.Pol_101) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ S) ≤ (A.exi_101 ℓ).T.o := by
  refine (A.B.matrix_bound ℓ t S).trans ?_
  rw [← (A.exi_101 ℓ).image_top_eq_power, ← A.B.pointwise_eq]
  exact (A.B.disjoint_average_norm_dist_bounds ℓ).mono le_top

theorem map_scalar_matrix_le_1 (a : A.Pol_101) (V : A.M.Sub Unit) : V.map (integer_matrix_to_field (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction_1 A.M.W (integer_matrix_to_field (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [binary_map_apply_eq_sum]
  rw [e]
  exact V.1.smul_mem _ hx

end has_density_bound

open has_density_bound in
theorem density_bound_of_finite_condition : ∀ (h : number_field_prime_condition_3), has_density_bound := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.exi_113 ((s : A.F), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : A.F), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.exi_101 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.Pol_101 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.Pol_101 := fun i => weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 (j + 1) i * weighted_atlas_transform.symmetric_power_matrix g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))) ≤ A.B.disjoint_average_norm_dist_bounds ℓ (V i) := by
    intro i
    refine (A.B.matrix_bound ℓ _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ((int_102.Sub.map_monomial_1 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.Pol_101 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 (j + 1) i).map (algebraMap A.Pol_101 A.F) = weighted_atlas_transform.exists_geometric_bound_of_generators A.F (j + 1) i := by
      ext x c
      simp [weighted_atlas_transform.exists_geometric_bound_of_generators, apply_ite (algebraMap A.Pol_101 A.F)]
    have ht : integer_matrix_to_field (C i) * weighted_atlas_transform.symmetric_power_matrix !![1, -(s : A.F); 0, 1] (j + 1) = weighted_atlas_transform.exists_geometric_bound_of_generators A.F (j + 1) i := by
      rw [integer_matrix_to_field, Matrix.map_mul, hc, weighted_atlas_transform.map_symmetric_power_matrix, Matrix.mul_assoc, ← weighted_atlas_transform.symmetric_power_matrix_mul, hg, weighted_atlas_transform.symmetric_power_matrix_one,
        Matrix.mul_one]
    rw [int_102.Sub.ring_map_comp_compatible, ht]
    exact map_weighted_sum_le _ i
  have exi_115 : cast_int_matrix A.Pol_101 (PolynomialMatrixMethods.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1) * weighted_atlas_transform.symmetric_power_matrix g (j + 1) = 1 := by
      rw [← weighted_atlas_transform.symmetric_power_matrix_mul]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, weighted_atlas_transform.symmetric_power_matrix_one]
    have h0 : cast_int_matrix A.Pol_101 (PolynomialMatrixMethods.ev 0 (j + 1)) = weighted_atlas_transform.binary_monomial_row ((0 : A.Pol_101), 1) (j + 1) := by
      simpa [cast_int_matrix] using weighted_atlas_transform.map_binary_monomial_row (Int.castRingHom A.Pol_101) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc cast_int_matrix A.Pol_101 (PolynomialMatrixMethods.ev 0 (j + 1))
        = weighted_atlas_transform.binary_monomial_row ((0 : A.Pol_101), 1) (j + 1) * weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1) * weighted_atlas_transform.symmetric_power_matrix g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = weighted_atlas_transform.binary_monomial_row (-s, 1) (j + 1) * weighted_atlas_transform.symmetric_power_matrix g (j + 1) := by
          rw [weighted_atlas_transform.binary_monomial_row_mul_symmetric_power]
          simp
      _ = _ := by
          rw [initial_term_expansion, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, singleton_matrix_mul]
  have key : (A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrix_identity_at_prime, exi_115]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.Pol_101)) (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (prime_operator_mono A ℓ _ (average_operator_le A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((prime_operator_mono A ℓ _ (coef i)).trans ((A.B.matrix_bound ℓ _ _).trans
        ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ((map_scalar_matrix_le_1 A _ _).trans (Mri_100.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, singleton_matrix_mul_1, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (prime_operator_mono A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact average_operator_le A ℓ _ _
  have e0 : (E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = (E.map_111 (j + 1)).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev 0 (j + 1))) := by
    rw [PrimeMatrixMethods.filtration_map_binary_row E.toData_1 h₀ j]
    congr 1
    simpa [cast_int_matrix] using (weighted_atlas_transform.map_binary_monomial_row (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))) Y
      ≤ (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)))
          ((A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1))) +
        (A.exi_101 ℓ).T.rel ((A.B.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1))) Y :=
        RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    _ = A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1)) := by
        rw [(A.exi_101 ℓ).T.ree_100 key, add_zero, e0]
        rfl

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
