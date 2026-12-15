import P.LocalDegreeErrorBound_M18539

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace local_degree_error_bound

section Over
variable {A₀ : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] (B : PrimeLocalModels A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem map_cast_int_matrix_residue_specialization (π : Pair F) (t : Matrix κ ι ℤ) : (cast_int_matrix (𝓞 F) t).map π.exists_residue_specialization = cast_int_matrix (prime_field_alg_closure π.1) t := by
  ext i j
  simp [cast_int_matrix]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem integer_matrix_to_field_cast_int_matrix (t : Matrix κ ι ℤ) : integer_matrix_to_field (cast_int_matrix (𝓞 F) t) = cast_int_matrix F t := by
  ext i j
  simp [cast_int_matrix, integer_matrix_to_field]

theorem map_reduction_le_reduction_map (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (cast_int_matrix _ t) ≤ B.red π (S.map (cast_int_matrix F t)) := by
  simpa only [map_cast_int_matrix_residue_specialization, integer_matrix_to_field_cast_int_matrix] using B.prime_family_compatibility π (cast_int_matrix (𝓞 F) t) S

theorem red_top (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  Fin_101.eq_of_le_of_rank_ge le_top (by rw [B.eventually_exists_bounded_ratio_multiplier_1, Fin_101.rank_top_eq_card, Fin_101.rank_top_eq_card, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem cast_reindex_matrix (R : Type) [CommRing R] (f : κ → ι) : cast_int_matrix R (reindex_matrix ℤ f) = reindex_matrix R f :=
  map_reindex_matrix (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem cast_reindex_matrix_transpose (R : Type) [CommRing R] (f : κ → ι) :
    cast_int_matrix R (reindex_matrix ℤ f).transpose = (reindex_matrix R f).transpose := by
  rw [← cast_reindex_matrix R]
  rfl

private theorem weighted_transform_eq_inf {K : Type} [Field K] {M : Fin_101.{0} K} (U : ι → M.Sub Unit) :
    weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = Finset.univ.inf fun j => (U j).exi_108 (reindex_matrix K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open int_102.Sub in
theorem derivative_sum_reduction (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j => B.red π (U j) := by
  classical
  rw [weighted_transform_eq_inf, weighted_transform_eq_inf]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_matrix_bounds_le _ _ (sum_transpose_reindex_mul_reindex _ ι) fun j => ?_)
  · rw [← cast_reindex_matrix]
    exact map_le_iff_le_comap_1.1 ((map_reduction_le_reduction_map B π (reindex_matrix ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (map_le_iff_le_comap_1.2 (cast_reindex_matrix F _ ▸ Finset.inf_le hj))))
  · rw [← cast_reindex_matrix_transpose]
    exact (map_reduction_le_reduction_map B π (reindex_matrix ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (cast_reindex_matrix_transpose F _ ▸ matrix_map_inf U j))

theorem map_residue_lam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (PrimeMatrixMethods.lam z R) = PrimeMatrixMethods.lam (fun v => B.map_105 π (z v)) R := by
  rw [PrimeMatrixMethods.lam, PrimeMatrixMethods.lam, derivative_sum_reduction]
  rfl
end Over

variable (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem generated_sum_index (e : ℕ) : A.B.GeneratedSublattice ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R)) :=
  int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.top _) (by
    rw [PrimeMatrixMethods.lam, weighted_transform_eq_inf]
    exact int_102.GeneratedSublattice.ideal_condition_finset_inf _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem specialization_rank_estimate (π : A.IntegralFieldRealization) (E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k) (h : E.IsValuationRingSpecialization π E') (e : ℕ) :
    Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R)).map
          (cast_int_matrix A.F (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))).map
          (cast_int_matrix _ (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e))))).toReal := by
  have hΓ := PrimeMatrixMethods.degree_filtration_eq_matrix_image E.toData_1 E.cast E.one e
  have h_loc_25132 : E'.map_111 e = (A.B.red π (PrimeMatrixMethods.lam E.z E.R)).exi_108 (cast_int_matrix _ (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)) := by
    rw [PrimeMatrixMethods.degree_filtration_eq_matrix_image E' h.1 E.one, map_residue_lam, h.2.2, funext h.2.1]
  have g₁ := PrimeMatrixMethods.rank_comparison_eq_multiplier (cast_int_matrix A.F (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)) (PrimeMatrixMethods.lam E.z E.R)
  have g₂ := PrimeMatrixMethods.rank_comparison_eq_multiplier (cast_int_matrix (prime_field_alg_closure π.1) (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e))
    (A.B.red π (PrimeMatrixMethods.lam E.z E.R))
  unfold PrimeMatrixMethods.lattice_product_comparison at g₁ g₂
  rw [← PrimeMatrixMethods.map_residue_lifts] at g₁ g₂
  have below := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix A.F (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)))
    ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))
  have above := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix (prime_field_alg_closure π.1) (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).sum_index_submodule (A.B.red π (PrimeMatrixMethods.lam E.z E.R)) := by
    rw [A.B.scalar_extension_subspace_comparison, red_top]
  rw [Fin_101.relative_rank_eq_sub (map_reduction_le_reduction_map A.B π _ _), A.B.eventually_exists_bounded_ratio_multiplier_1, hΓ, h_loc_25132, ← g₁, ← g₂]
  rw [A.B.eventually_exists_bounded_ratio_multiplier_1] at above
  rw [sum] at above
  rw [sum]
  linarith

end local_degree_error_bound

open local_degree_error_bound in
theorem local_degree_error_estimate : local_degree_error_bound := by
  intro A k E P s E' e h
  have theta_addition_condition_of_plane_curve := fun τ (hτ : τ ∈ s) => specialization_rank_estimate A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((theta_addition_condition_of_plane_curve τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.relation_bound_map_int_matrix P s (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e))
    ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))
  rw [← PrimeLocalModels.local_matrix_error] at bound
  have fin : A.B.local_matrix_error P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e))
      ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)) _ (generated_sum_index A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => Fin_101.rel_ne_top_of_generic_fiberwise _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl theta_addition_condition_of_plane_curve, MaskedCoefficientBounds.dim]
  exact real

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
