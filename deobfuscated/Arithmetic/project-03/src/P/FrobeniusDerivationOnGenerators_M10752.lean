module
public import P.PolynomialFactorizationOfPrimeRing_M29338

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

private theorem frobenius_derivation_on_generators {p : ℕ} [Fact p.Prime] {B R σ : Type} [CommRing B]
    [CommRing R] [CharP R p] [Fintype σ] [DecidableEq σ] (h_loc_18529 : scaled_derivation_expansion) {f : σ → B} {W : B}
    (F : ScaledCoordinateDerivations ℤ f W) (π : B →+* R) {δ : B → R} (hδ : FrobeniusDerivation p π 1 δ) (hW : IsUnit (π W))
    (t : σ → R) : ∃ δ' : B → R, FrobeniusDerivation p π 1 δ' ∧ ∀ i, δ' (f i) = t i := by
  obtain ⟨hb, shear_error_le_max, hbf, hpf, -⟩ := h_loc_18529 p B R σ f W F π δ hδ
  have hu := hW.pow p
  refine ⟨fun b => ↑hu.unit⁻¹ * (F.scaled_derivation_value_1 p π δ b + ∑ i, t i * F.scaled_derivation_value p π i b), ?_,
    fun j => ?_⟩
  · convert (hb.add (FrobeniusDerivation.pol_100 Finset.univ t (fun _ => 0) _ fun i _ => shear_error_le_max i)).expansion_const_mul
      (↑hu.unit⁻¹ : R) using 1
    rw [Finset.sum_eq_zero fun i _ => mul_zero (t i), add_zero, hu.val_inv_mul]
  · simp only [hbf, hpf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_add]
    rw [mul_left_comm, hu.val_inv_mul, mul_one]

theorem polynomial_generation_criterion : graded_polynomial_condition_4 := by
  intro h_loc_18529 hFE hE hCF p _ k _ _ _ 𝒮 R _ _ _ M P l f Q κ hP hW hQ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.approximate_translations_of_small_range.injective p
  obtain ⟨δ₀, h_arg_4253, ϖ, hδ₀, hϖ, hPl⟩ := hP
  rw [hPl l f]
  refine hCF k R 𝒮.Coord _ _ fun t => ?_
  obtain ⟨δ, hδ, h_loc_11906⟩ := frobenius_derivation_on_generators h_loc_18529 (M.univariate_coordinate_grading f) M.approximate_translations_of_small_range.base hδ₀
    (by rwa [M.base_eq_coord_red]) fun i => algebraMap k R (t i)
  obtain ⟨h_loc_19683, h_irred⟩ := hFE p _ _ _ _ _ _ _ _ M.approximate_translations_of_small_range 1 δ hδ
  have exi_115 := hE p 𝒮.dim 𝒮.order 𝒮.trace_congruence_successor_bound 𝒮.rank _ _ _ _ _ _ _ _ _ _ _ _ M.approximate_translations_of_small_range M.approximate_translations_of_small_range
    (.exists_root_reflection_matrix _) M.binary_polynomial_map_1 M.binary_polynomial_map_1 1 1 _ _ (M.univariate_coordinate_grading f) δ₀ (h_arg_4253 f) (ϖ f) δ h_loc_19683 l.1 l.2
    M.one_condition_of_char_two ⟨fun _ => (one_smul _ _).symm, fun _ _ => by
      rw [ApproximateRootTranslations.RootTranslationMorphism_1.push_eq_self, one_mul]; rfl⟩ hδ₀
    (hϖ f) (by rwa [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, RingHom.id_comp]) h_irred.exists_root_reflection_matrix
  have hq := hQ δ h_loc_19683 hδ h_irred
  simp only [h_loc_11906] at hq exi_115
  simp only [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, one_pow, one_mul, Matrix.det_one, RingHom.id_apply,
    M.base_eq_coord_red] at exi_115
  rw [hq, eval_mul, eval_C, mul_assoc, ← exi_115]
  rfl

end w_arith.AbelianHeights_1.valuation_level_condition
