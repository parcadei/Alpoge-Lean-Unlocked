import P.FiniteRelationWitnesses_M99403
import P.ExistsIntermediateFieldWithIndepGenera_M95000
import P.ExistsQuarticDuplicationMatrix_M01800

set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module

namespace SmoothHypersurfaces_1.EffectiveForm_1

namespace LocalHeight_1
open PolynomialGrowth

theorem exists_exponential_counting_parameters {X a h u ρ e M : ℝ} {d s : ℕ} (x : 2 ≤ X) (l : d ≤ s) (h0 : 0 ≤ h) (a0 : 0 ≤ a) (u0 : 0 ≤ u) (family_projection_1 : 0 ≤ ρ) (e0 : 0 ≤ e) (M0 : 0 ≤ M) (ha : a ≤ X) (hh : h ≤ X)
    (hu : u ≤ X) (hρ : ρ ≤ X) (he : e ≤ X) (hM : M ≤ X) : a * h * ((1 : ℕ) + u * ρ ^ 4 * h * (e * h) * M * (a * h ^ 2)) ^ d ≤ X ^ (2 + 13 * s) := by
  have x1 : 1 ≤ X := one_le_two.trans x
  have x0 : 0 ≤ X := zero_le_one.trans x1
  have p : u * ρ ^ 4 * h * (e * h) * M * (a * h ^ 2) ≤ X * X ^ 4 * X * (X * X) * X * (X * X ^ 2) := by gcongr
  have q : (1 : ℕ) + u * ρ ^ 4 * h * (e * h) * M * (a * h ^ 2) ≤ X ^ 13 := by
    have := mul_le_mul_of_nonneg_right x (pow_nonneg x0 12)
    rw [Nat.cast_one]
    linarith [one_le_pow₀ (n := 12) x1, show X * X ^ 4 * X * (X * X) * X * (X * X ^ 2) = X ^ 12 by ring, show X * X ^ 12 = X ^ 13 by ring]
  rw [pow_add, pow_mul, sq X]
  exact mul_le_mul (mul_le_mul ha hh h0 x0) ((pow_le_pow_left₀ (by positivity) q d).trans (pow_le_pow_right₀ (one_le_pow₀ x1) l)) (by positivity) (by positivity)

theorem exists_quartic_duplication_matrix (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) (rel_index_eq_map_mul_ker : polynomial_size_local_condition) (sh : polynomial_size_dedekind_prime_condition) (integral_field_realization_norm_of_coords : homogeneous_polynomial_valuation_tests) {n d c₃ : ℕ} (hd : 3 ≤ d)
    (h3 : ∀ (F : GeneratedDegreeBound n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
      (∀ g : GL (Fin n) ℂ, 3 ≤ d → degree_height_condition d H F → degree_height_condition d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c₃ * H ^ 2) ∧
        ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) → ∀ α, ‖(subst g F).coeff α‖ ≤ c₃ * H * B ^ d)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {c₄ : ℝ} (c0 : 0 ≤ c₄)
    (h4 : ∀ (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
      (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧ ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
      (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
        ∃ γ : GL (Fin n) K, ∀ i j, arithmetic_point_condition (c₄ * b * N * |(discr K : ℝ)| * B) (((g⁻¹).val * γ.val.map (algebraMap K L)) i j))
    (N D : ℕ) (H : ℝ) (F : MvPolynomial (Fin n) K) (h : GL (Fin n) L) (hN : 0 < N) (hD : 0 < D) (h_loc_20087 : (D : ℝ) ≤ H) (hF : F.IsHomogeneous d) (hG : ThetaValueCompatibility N F)
    (hT : SublatticeShiftAndTailConditions d D H (subst h.val (map (algebraMap K L) F))) : ∃ g : GL (Fin n) K, ∀ α,
      arithmetic_point_condition (c₃ * H * ((1 : ℕ) + c₄ * H * (d * H) * ((N : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ 2)) ^ d) ((subst g.val F).coeff α) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hH : (1 : ℝ) ≤ H := hD1.trans h_loc_20087
  have hF' : (map (algebraMap K L) F).IsHomogeneous d := hF.map _
  have hF0 : (subst h.val (map (algebraMap K L) F)).IsHomogeneous d := (exists_subst_hom_preserving_constant n L _).2.2.1 _ _ hF'
  obtain ⟨γ, hγ⟩ := h4 h D (N * (d * D)) (c₃ * H ^ 2) hD (by positivity) (by
    intro σ i j
    let f : L →+* L := (σ : L →+* L)
    have hf : Function.Surjective f := σ.surjective
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin n) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have map_partial_sum : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : subst u.val (subst h.val (map (algebraMap K L) F)) = map f (subst h.val (map (algebraMap K L) F)) := by
      rw [map_partial_sum, subst_inv_mul exists_subst_hom_preserving_constant, ((exists_subst_hom_preserving_constant n L _).2.2.2.2.2.1 L f).1, e0]
    have hT' := maps_to_bounded_absolute_sum f hf _ hT
    rw [← e1] at hT'
    constructor
    · refine (is_integral_adjoin_iff_monic_eval_eq_zero rel_index_eq_map_mul_ker _).1 fun O => ?_
      exact ((integral_field_realization_norm_of_coords n d L O _ hF0).2.2 u D hd (natCast_mem O D)
        (fun α => ⟨(is_integral_adjoin_iff_monic_eval_eq_zero rel_index_eq_map_mul_ker _).2 (hT.1 α) O, (is_integral_adjoin_iff_monic_eval_eq_zero rel_index_eq_map_mul_ker _).2 (hT'.1 α) O⟩) (hT.2.1 O) (hT'.2.1 O) i j).1
    · intro ι
      have h5 := hT'.2.2 ι
      rw [((exists_subst_hom_preserving_constant n L _).2.2.2.2.2.1 ℂ ι).1] at h5
      exact (h3 _ H (hF0.map ι) hH).1 (Matrix.GeneralLinearGroup.map ι u) hd (hT.2.2 ι) h5 i j) (by
    intro O hO i j
    push_cast at hO
    obtain ⟨hN1, ha⟩ := valuation_factors_eq_one O _ _ (natCast_mem O N) (mul_mem (natCast_mem O d) (natCast_mem O D)) hO
    have hg : iterated_derivative_bound O (map (algebraMap K L) F) :=
      dehomogenization_over_field_extensions exists_subst_hom_preserving_constant O _ F (hG _ (valuation_comap_eq_one O _ _ (by rw [map_natCast]; exact hN1)))
    have l1 := (integral_field_realization_norm_of_coords n d L O _ hF').2.1 _ _ (natCast_mem O D) ((integral_field_realization_norm_of_coords n d L O _ hF').1 hg)
    have exists_square_decomposition_of_quartic := (integral_field_realization_norm_of_coords n d L O _ hF0).2.1 _ _ (natCast_mem O d) (hT.2.1 O)
    rw [mul_comm] at exists_square_decomposition_of_quartic
    have abv_100 := (integral_field_realization_norm_of_coords n d L O _ hF').2.2 h _ hd (mul_mem (natCast_mem O d) (natCast_mem O D))
      (fun α => ⟨coeff_mem_of_derivative_bound O _ hg α, (is_integral_adjoin_iff_monic_eval_eq_zero rel_index_eq_map_mul_ker _).2 (hT.1 α) O⟩) l1 exists_square_decomposition_of_quartic i j
    exact ⟨valuation_extension_of_discriminant_dvd O _ _ ha abv_100.1, valuation_extension_of_discriminant_dvd O _ _ ha abv_100.2⟩)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((exists_subst_hom_preserving_constant n K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← subst_inv_mul exists_subst_hom_preserving_constant h]
  constructor
  · exact (exists_subst_hom_preserving_constant n L _).2.2.2.2.2.2.2.2.1 (integralClosure ℤ L).toSubring _ hT.1 (fun i j => (hγ i j).1) α
  · intro ι
    rw [← coeff_map, ((exists_subst_hom_preserving_constant n L _).2.2.2.2.2.1 ℂ ι).1]
    have h_ne_zero_173 : (0 : ℝ) ≤ H := by linarith
    refine (h3 _ H (hF0.map ι) hH).2 _ _ (hT.2.2 ι).1 ?_ (fun i j => ?_) α
    · rw [Nat.cast_one]
      exact le_add_of_nonneg_right (by positivity)
    · refine ((hγ i j).2 ι).trans ?_
      have h7 : (D : ℝ) * D ≤ H * H := mul_le_mul h_loc_20087 h_loc_20087 (by positivity) h_ne_zero_173
      have h_loc_9582 := mul_le_mul_of_nonneg_left h7
        (show (0 : ℝ) ≤ c₄ * d * ((N : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ 2) by positivity)
      push_cast
      linarith

end LocalHeight_1

open PolynomialGrowth in
theorem discriminant_bound_of_matrix_bound : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → ray_independence_condition → homogeneous_polynomial_valuation_tests → place_sum_condition → galois_matrix_descent_entry_bounds → ideal_arithmetic_condition → uniform_parameter_condition := by
  intro arithmetic_analytic_parametrization_base_change block_diagonal_adjoint exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker sh ⟨c₂, k₂, h2⟩ integral_field_realization_norm_of_coords ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₀, k₀, h0⟩
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((arithmetic_analytic_parametrization_base_change f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((arithmetic_analytic_parametrization_base_change f g).2 a b).2.1
  refine ⟨fun σ => (c₂ σ + 3) * (c₀ σ + 1) + (c₃ σ + (c₄ σ + σ)) + (2 + 13 * σ), A (A (P (A k₂ (.const 3)) (A k₀ (.const 1))) (A k₃ (A k₄ .id)))
    (A (.const 2) (P (.const 13) .id)), fun σ n hn d hσ hd K _ _ N F hN hF hG => ?_⟩
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 σ n hn d hσ hd K N F hN hF hG
  obtain ⟨L', _, _, _, h_loc_22745, hL'⟩ := PolynomialValuation.exists_intermediate_field_with_indep_generators _ L le_rfl
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hM : (1 : ℝ) ≤ (N : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have hH := hM.trans (block_diagonal_adjoint (c₀ σ) 0 _ 0 0 _ 0 r1 hM).1
  have hFs : IsSmoothForm_1 F := by
    obtain ⟨F₀, e, hs⟩ := hG ⊤ ((valuation_eq_one_iff_not_lt _ _).2 ⟨Nat.cast_ne_zero.2 hN.ne', ValuationSubring.mem_top _,
      ValuationSubring.mem_top _⟩)
    rw [← e]
    exact ((exists_subst_hom_preserving_constant n _ F₀).2.2.2.2.2.1 K _).2.2.2.2 hs
  have hF' : (map (algebraMap K L') F).IsHomogeneous d := hF.map _
  let g' : GL (Fin n) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : subst g'.val (map (algebraMap K L') F) = map (algebraMap L L') (subst g.val (map (algebraMap K L) F)) := by
    rw [((exists_subst_hom_preserving_constant n L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨b, D, hb, hD, h_loc_20087, hT⟩ := h2 σ n hn d hσ (by omega) L (subst g.val (map (algebraMap K L) F)) _ hH
    ((exists_subst_hom_preserving_constant n L _).2.2.1 _ _ (hF.map _)) ((exists_subst_hom_preserving_constant n L _).2.2.2.2.1 g (((exists_subst_hom_preserving_constant n K F).2.2.2.2.2.1 L _).2.2.2.2 hFs)) hS
  replace hT := hT L'
  have hb' : (b : L') ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  let h : GL (Fin n) L' := ⟨(b : L') • g'.val, (b : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [map_mul, map_C, map_pow, map_natCast, ← e1, ← (exists_subst_hom_preserving_constant n L' _).2.2.2.1 _ _ _ hF'] at hT
  have u0 := zero_le_one.trans (block_diagonal_adjoint (c₄ σ) 0 _ 0 0 1 0 r1 le_rfl).1
  obtain ⟨γ, hγ⟩ := LocalHeight_1.exists_quartic_duplication_matrix exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker sh integral_field_realization_norm_of_coords hd (h3 σ n hn d hσ) (mul_nonneg u0 (by positivity)) (h4 σ n hn K L') N D _ F h hN hD h_loc_20087 hF hG hT
  refine ⟨γ, fun α => ⟨(hγ α).1, fun ι => ((hγ α).2 ι).trans (le_trans ?_ (block_diagonal_adjoint _ 0 _ 0 _ _ 0 r1 hM).2.2.2.2.1)⟩⟩
  obtain ⟨evr_100, blm_100⟩ := (block_diagonal_adjoint (c₂ σ) (c₀ σ) _ _ _ _ 0 r1 hM).2.2.2.2.2.2.1 hL
  have local_congruence_of_intertwining := fun {c : ℕ} (l : c ≤ (c₂ σ + 3) * (c₀ σ + 1) + (c₃ σ + (c₄ σ + σ))) {x : ℝ} (a : 1 ≤ x) (b : x ≤ N * |(discr K : ℝ)|) =>
    (block_diagonal_adjoint c _ _ _ 0 x _ r1 a).2.2.1 l le_rfl b
  have mul_le_small_rpow := fun {c : ℕ} (l : c ≤ (c₂ σ + 3) * (c₀ σ + 1) + (c₃ σ + (c₄ σ + σ))) => (block_diagonal_adjoint 0 0 _ 0 c _ 0 r1 hM).2.1.trans (local_congruence_of_intertwining l hM le_rfl)
  have e : (c₂ σ + 3) * (c₀ σ + 1) = c₂ σ * (c₀ σ + 1) + 3 * (c₀ σ + 1) := add_mul _ _ _
  exact LocalHeight_1.exists_exponential_counting_parameters (Nat.cast_ofNat.symm.trans_le (mul_le_small_rpow (c := 2) (by omega))) hσ ((Nat.cast_nonneg D).trans h_loc_20087) (Nat.cast_nonneg _) u0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (zero_le_one.trans hM) (mul_le_small_rpow (by omega)) (evr_100.trans (local_congruence_of_intertwining (by omega) hM le_rfl)) (local_congruence_of_intertwining (by omega) le_rfl hM) ((Nat.cast_le.2 hL').trans (blm_100.trans (local_congruence_of_intertwining (by omega) hM le_rfl)))
    (mul_le_small_rpow (by omega)) (block_diagonal_adjoint _ 0 _ 0 0 _ 0 r1 hM).1

end SmoothHypersurfaces_1.EffectiveForm_1
