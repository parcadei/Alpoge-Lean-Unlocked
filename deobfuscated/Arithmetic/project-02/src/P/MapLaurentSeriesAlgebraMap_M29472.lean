import P.ModelLiftingPrinciples_M83199

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.NumberFieldPolynomialEval
open Genus_1 Genus_1.OppositeUnipotentFactorization

private def map_laurent_coefficients {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

private theorem laurent_map_eq_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    map_laurent_coefficients φ y = y.map φ := rfl

private theorem map_laurent_series_algebra_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (algebraMap R R⸨X⸩ a).map φ = algebraMap R' R'⸨X⸩ (φ a) := by
  rw [algebra_map_eq_single_zero_3, algebra_map_eq_single_zero_3]
  ext n
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem laurent_map_id {R : Type} [CommRing R] (y : R⸨X⸩) : y.map (RingHom.id R) = y := by
  ext; simp

private theorem map_laurent_mul_vec {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (X₀ : Fin 3 → R⸨X⸩) (i : Fin 3) :
    (((M.map (algebraMap R R⸨X⸩)) *ᵥ X₀) i).map φ =
      (((M.map φ).map (algebraMap R' R'⸨X⸩)) *ᵥ fun j => (X₀ j).map φ) i := by
  rw [← laurent_map_eq_map]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, laurent_map_eq_map, map_laurent_series_algebra_map]

theorem chart_series_map (discriminant_identity_1 : number_field_absolute_value_comparison_2) {δ : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : CommonFormallyEtaleHypersurfaceChart R}
    {X : Fin 3 → R⸨X⸩} (h : chart_series_condition δ G X) (φ : R →+* R') :
    chart_series_condition δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, eval2_smul_of_is_homogeneous, hc, h0, h1, ρ, hb⟩ := h
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ σ x hx hd
    apply eval2_smul_of_is_homogeneous L (σ.comp φ) x
    · rwa [eval₂_map] at hx
    · intro i
      have := hd i
      rwa [pderiv_map, eval₂_map] at this
  · rw [coeff_map, hc, map_one]
  · ext n
    simp [h0, HahnSeries.coeff_single]
  · ext n
    simp [h1, HahnSeries.coeff_one]
  · refine ⟨ρ.map φ, ?_⟩
    have := ((discriminant_identity_1 δ R G hG).2 _ X ρ hb).2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp

private theorem map_scaled_linear_substitution {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (c : R) (G : CommonFormallyEtaleHypersurfaceChart R) :
    map φ (C c * aeval (M.map C *ᵥ MvPolynomial.X) G) =
      C (φ c) * aeval ((M.map φ).map C *ᵥ MvPolynomial.X) (map φ G) := by
  rw [map_mul, map_C]
  congr 1
  rw [← bind₁, map_bind₁]
  change bind₁ _ _ = bind₁ _ _
  congr 2
  funext i
  simp [mulVec, dotProduct, map_sum]

private theorem scaled_matrix_vector_entry_mem {E : Type} [CommRing E] (A : Subalgebra E E⸨X⸩) (N : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E⸨X⸩) (c : E⸨X⸩) (h : ∀ j, c * v j ∈ A) (i : Fin 3) :
    c * ((N.map (algebraMap E E⸨X⸩)) *ᵥ v) i ∈ A := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact A.sum_mem fun j _ => by rw [mul_left_comm]; exact A.mul_mem (A.algebraMap_mem _) (h j)

theorem exists_chart_series_of_smooth_point (discriminant_identity_1 : number_field_absolute_value_comparison_2) (position : valued_extension_bound) {δ : ℕ} {F : Type} [Field F]
    [CharZero F] (G : CommonFormallyEtaleHypersurfaceChart F) (x : Fin 3 → F) (hG : G.IsHomogeneous δ) (eval2_smul_of_is_homogeneous : IsSmoothForm_1 G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) :
    ∃ (G₀ : CommonFormallyEtaleHypersurfaceChart F) (X₀ X : Fin 3 → F⸨X⸩) (ρ : F⸨X⸩) (l : Fin 3 → F), chart_series_condition δ G₀ X₀ ∧ etale_chart_series_condition G x X ρ ∧
      ∑ i, l i * x i = 0 ∧ ∑ i, l i • X i ≠ 0 ∧
      ∀ (E : Type) [Field E] (φ : F →+* E), exists_lift_of_reduction (fun i => (X i).map φ) = exists_lift_of_reduction (fun i => (X₀ i).map φ) ∧
        ∀ c : E⸨X⸩, (∀ i, c * (X₀ i).map φ ∈ exists_lift_of_reduction (fun i => (X₀ i).map φ)) →
          ∀ i, c * (X i).map φ ∈ exists_lift_of_reduction (fun i => (X₀ i).map φ) := by
  have hunit : ∃ i, IsUnit (x i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨i, isUnit_iff_ne_zero.2 hi⟩
  have h_le_5527 : IsUnit (((δ + 2).factorial : ℕ) : F) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨M, c, X₀, h_le_69, hpos⟩ := position δ F G x hG eval2_smul_of_is_homogeneous hx hunit h_le_5527
  have hG₀ := hpos.1
  obtain ⟨ρ₀, hb₀⟩ := hpos.2.2.2.2.2
  obtain ⟨-, ρ, hb⟩ := ((discriminant_identity_1 δ F _ hG₀).2 _ X₀ ρ₀ hb₀).2.2.2.1 M c G rfl
  rw [h_le_69] at hb
  refine ⟨_, X₀, _, ρ, fun i => (M⁻¹ : GL (Fin 3) F).1 0 i, hpos, hb, ?_, ?_, ?_⟩
  · rw [← h_le_69]
    change ((M⁻¹ : GL (Fin 3) F).1 *ᵥ (M.1 *ᵥ ![0, 1, 0])) 0 = 0
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    simp
  · simp_rw [laurent_series_smul_eq_mul]
    change (((M⁻¹ : GL (Fin 3) F).1.map (algebraMap F F⸨X⸩)) *ᵥ (M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀)) 0 ≠ 0
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec,
      hpos.2.2.2.1]
    exact HahnSeries.single_ne_zero one_ne_zero
  · intro E _ φ
    have hX : (fun i => ((M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀) i).map φ) =
        ((M.1.map φ).map (algebraMap E E⸨X⸩)) *ᵥ fun j => (X₀ j).map φ := funext (map_laurent_mul_vec φ M.1 X₀)
    rw [hX]
    have h_loc_13811 := chart_series_map discriminant_identity_1 hpos φ
    obtain ⟨h_mem_215, h_loc_16184⟩ := h_loc_13811.2.2.2.2.2
    rw [map_scaled_linear_substitution] at h_loc_16184 h_loc_13811
    have hM : (Matrix.GeneralLinearGroup.map φ M).1 = M.1.map φ := rfl
    have hc : ((Units.map (φ : F →* E) c : Eˣ) : E) = φ c := rfl
    have complex_function_pairing : C (φ c) * aeval ((M.1.map φ).map C *ᵥ MvPolynomial.X) (map φ G) =
        C ((Units.map (φ : F →* E) c : Eˣ) : E) *
          aeval ((Matrix.GeneralLinearGroup.map φ M).1.map C *ᵥ MvPolynomial.X) (map φ G) := by
      rw [hM, hc]
    have hreg := (((discriminant_identity_1 δ E _ h_loc_13811.1).2 _ _ h_mem_215 h_loc_16184).2.2.2.1 (Matrix.GeneralLinearGroup.map φ M)
      (Units.map (φ : F →* E) c) (map φ G) complex_function_pairing).1
    rw [hM] at hreg
    refine ⟨hreg, ?_⟩
    intro c' hc' i
    rw [map_laurent_mul_vec φ M.1 X₀ i]
    exact scaled_matrix_vector_entry_mem (exists_lift_of_reduction fun j => (X₀ j).map φ) (M.1.map φ) (fun j => (X₀ j).map φ) c' hc' i

theorem exists_normalized_gap_basis (discriminant_identity_1 : number_field_absolute_value_comparison_2) (discriminant_index_eq : PlaneModel_1) (discriminant_identity : absolute_value_product_condition_1)
    {δ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : CommonFormallyEtaleHypersurfaceChart O} {X₀ : Fin 3 → O⸨X⸩}
    (h : chart_series_condition δ G₀ X₀) :
    ∃ D : FixedPairDecomposition O (prime_matrix_condition_of_siegel_geometry δ), D.theta_value_entry_nonvanishing ∧ D.pair_decomposition_condition (fun _ : Unit => 1) ∧
      ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = exists_lift_of_reduction fun i => (X₀ i).map φ := by
  obtain ⟨D, hD, h_loc_16034⟩ := discriminant_index_eq δ O G₀ X₀ h
  refine ⟨D, hD, ?_, h_loc_16034⟩
  intro L _ _ ρ
  rw [h_loc_16034 L ρ]
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, exists_const, true_iff]
  exact (discriminant_identity δ L _ _ (chart_series_map discriminant_identity_1 h ρ)).1 ‹_›

theorem chart_series_consequence (cells : CoreHypotheses) (discriminant_identity_1 : number_field_absolute_value_comparison_2) (discriminant_index_eq : PlaneModel_1)
    (discriminant_identity : absolute_value_product_condition_1) (finite_index_bound_5 : global_abs_value_bound) {δ : ℕ} (hδ : 3 ≤ δ) {F : Type} [Field F] [CharZero F]
    {G₀ : CommonFormallyEtaleHypersurfaceChart F} {X₀ : Fin 3 → F⸨X⸩} (h : chart_series_condition δ G₀ X₀) : laurent_genus_condition (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X₀) := by
  obtain ⟨D, hD, hdisc, h_loc_16034⟩ := exists_normalized_gap_basis discriminant_identity_1 discriminant_index_eq discriminant_identity h
  have local_valuation_transfer_of_variable_family : D.map (RingHom.id F) = D := by
    cases D
    simp only [FixedPairDecomposition.map, laurent_map_id]
  have h_loc_9630 : D.ring = exists_lift_of_reduction X₀ := by
    have := h_loc_16034 F (RingHom.id F)
    simpa only [local_valuation_transfer_of_variable_family, laurent_map_id] using this
  have hg : 0 < prime_matrix_condition_of_siegel_geometry δ := by
    unfold prime_matrix_condition_of_siegel_geometry
    exact Nat.choose_pos (by omega)
  have h_loc_18716 : IsUnit (small (prime_matrix_condition_of_siegel_geometry δ) : F) := by
    unfold small
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne')
  have eval2_smul_of_is_homogeneous := finite_index_bound_5 F (prime_matrix_condition_of_siegel_geometry δ) D hg h_loc_18716 hD hdisc
  rw [h_loc_9630] at eval2_smul_of_is_homogeneous
  obtain ⟨h_loc_11950, weight_difference_bound, -⟩ := (cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence F (prime_matrix_condition_of_siegel_geometry δ) (exists_lift_of_reduction X₀)).2 D hD h_loc_9630
  exact ⟨eval2_smul_of_is_homogeneous, h_loc_11950, weight_difference_bound⟩

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.NumberFieldPolynomialEval
