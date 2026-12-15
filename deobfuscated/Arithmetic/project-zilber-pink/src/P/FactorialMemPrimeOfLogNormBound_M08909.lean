import P.PairingConditionOfAbsDetLe_M27066

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.IntegralLinearAlgebra
open finite_scale_index finite_scale_index.L Matrix Finset PolynomialMethods.AckermannBounds_1
open finite_scale_index.Top.U hiding WeightedIrreducibilityBounds
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation)
variable {F G : Sc} {R n m k : ℕ}
theorem exists_common_denominator (x : complex_coordinate_condition n ℚ) : ∃ (d : ℚ) (z : complex_coordinate_condition n ℤ), d ≠ 0 ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z = d • x := by
  obtain ⟨⟨d, p⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z e using h
  exact ⟨d, z, Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero p), funext fun i => (e i).trans (zsmul_eq_mul _ _)⟩
theorem local_parameter (φ : Matrix (Fin n) (Fin m) ℤ) (z : complex_coordinate_condition m ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (φ *ᵥ z) = φ.map (Int.cast : ℤ → ℚ) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec φ z i
theorem ad_int_cast_real (L : IntegralLieBracket n) (x : complex_coordinate_condition n ℤ) : ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) = (ad L ℤ x).map (Int.cast : ℤ → ℚ) :=
  Matrix.ext fun _ _ => by
    simp only [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem inj {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {φ : Matrix (Fin n) (Fin m) S} (h : φ.rank = m) :
    LinearMap.ker φ.mulVecLin = ⊥ := by
  have := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← rank, h, Module.finrank_fin_fun] at this
  exact Submodule.finrank_eq_zero.1 (by omega)
theorem uniform_points_of_dehomogenization_2 {φ : Matrix (Fin n) (Fin m) ℚ} (h : LinearMap.ker φ.mulVecLin = ⊥) : ∃ ψ : Matrix (Fin m) (Fin n) ℚ, ψ * φ = 1 :=
  (φ.mulVecLin.exists_leftInverse_of_injective h).elim fun ψ e => ⟨LinearMap.toMatrix' ψ, ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e _⟩
theorem factorial_mem_prime_of_log_norm_bound {φ : Matrix (Fin n) (Fin m) ℚ} {χ : Matrix (Fin n) (Fin k) ℚ} {ψ : Matrix (Fin m) (Fin n) ℚ} (e : ψ * φ = 1)
    (h : ∀ i, ∃ y, φ *ᵥ y = χ *ᵥ Pi.single i 1) :
    φ * (ψ * χ) = χ := ext_of_mulVec_single fun i => (h i).elim fun y q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← q, mulVec_mulVec y, e, one_mulVec]
theorem valuation_matrix_product_bound_1 (l : intermediate_field_elimination_condition_1 F) (h : domain_vector_condition F G) (is_semisimple_ad_of_commuting : rel_101 F) : integral_polynomial_condition_21 G := by
  intro D H R φ y s h_loc_12043 lie_hom_of_commutator exists_injective_matrix_extension auxiliary_polynomial_substitution_1 e
  have g := h.1
  have b := s.1
  obtain ⟨m, χ, h_arg_9692, h_arg_8449, hχ⟩ := ((is_semisimple_ad_of_commuting D R _ ⊥ s).2.2.2 exists_injective_matrix_extension).2.2.2.2.2
  obtain ⟨ψ, a⟩ := uniform_points_of_dehomogenization_2 (inj h_loc_12043)
  obtain ⟨ω, a'⟩ : ∃ ω : Matrix (Fin m) (Fin D.n) ℚ, ω * χ.map (Int.cast : ℤ → ℚ) = 1 := uniform_points_of_dehomogenization_2 (LinearMap.ker_eq_bot'.2 fun x q => by
    obtain ⟨d, z, d0, p⟩ := exists_common_denominator x
    obtain rfl := LinearMap.ker_eq_bot'.1 (inj h_arg_9692) z (funext fun i => Int.cast_eq_zero.1 (congrFun
      ((local_parameter χ z).trans (show _ = (0 : complex_coordinate_condition _ ℚ) by rw [p, mulVec_smul]; exact smul_eq_zero_of_right d q)) i))
    exact (smul_eq_zero_iff_right d0).1 (p.symm.trans (funext fun _ => Int.cast_zero)))
  have c1 : ∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1 : complex_coordinate_condition m ℤ) = Pi.single i 1 := fun i => funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]
  have f1 : φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = χ.map (Int.cast : ℤ → ℚ) := factorial_mem_prime_of_log_norm_bound a fun i => by rw [← c1, ← local_parameter]; exact (hχ _).2 ⟨_, rfl⟩
  have f2 : χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = φ := factorial_mem_prime_of_log_norm_bound a' fun i => by
    obtain ⟨d, z, d0, p⟩ := exists_common_denominator (φ *ᵥ Pi.single i 1)
    obtain ⟨w, rfl⟩ := (hχ z).1 ⟨d • Pi.single i 1, (mulVec_smul _ _ _).trans p.symm⟩
    exact ⟨d⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w, by rw [mulVec_smul, ← local_parameter, p, inv_smul_smul₀ d0]⟩
  have a1 : ψ * χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = 1 := by rw [Matrix.mul_assoc, f2, a]
  have a2 : ω * φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = 1 := by rw [Matrix.mul_assoc, f1, a']
  generalize ψ * χ.map (Int.cast : ℤ → ℚ) = β at f1 a1 a2
  have w : ∀ i, φ *ᵥ β *ᵥ Pi.single i 1 = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (χ *ᵥ Pi.single i 1) := fun i => by rw [mulVec_mulVec, f1, local_parameter, c1]
  have adjoint_conjugate_bracket_coordinates : ∀ i k j, ∃ z : ℤ, (z : ℚ) = ((ω * φ) *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i k j => by
    have q : φ *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1 = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (ad D.L ℤ (χ *ᵥ Pi.single i 1) *ᵥ χ *ᵥ Pi.single j 1) := by
      rw [rectangular_matrix_condition.exists_integral_commutator_expansion lie_hom_of_commutator, w, w, local_parameter (ad _ _ _), ad_int_cast_real]
    obtain ⟨z, u⟩ := (hχ _).1 ⟨_, q⟩
    exact ⟨z k, by rw [← mulVec_mulVec, q, u, local_parameter, mulVec_mulVec, a', one_mulVec]; rfl⟩
  obtain ⟨L, p, ist_101, ite_101, frame_residual, -, -⟩ := homogeneous_relations_change_basis H a1 a2 adjoint_conjugate_bracket_coordinates
  have mem_theta_addition_law_iff : m ≤ R := (exi_111 a').2.trans s.2.1
  have lq : rectangular_matrix_condition L D.L (φ * β) := rectangular_matrix_condition.mul (L' := H.L) ist_101.2.2.1 lie_hom_of_commutator
  have lc : rectangular_matrix_condition L D.L (minpoly_eq_of_monic_irreducible ℂ (φ * β)) := lq.derivation_valuation_bound_mono ℂ
  have sc : WeightedIrreducibilityBounds (F R) (minpoly_eq_of_monic_irreducible ℂ (φ * β)) := by rw [f1]; exact (h_arg_8449.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ)
  have nR : Fintype.card (Fin D.n) ≤ F^[2] R := eval_two_relation_of_algebraic_coefficients (s.2.1.trans (up g R 0 2))
  have u : ∀ w w', valuation_tuple_equivalent (F R) w' → minpoly_eq_of_monic_irreducible ℂ (φ * β) * ad L ℂ w = ad D.L ℂ w' * minpoly_eq_of_monic_irreducible ℂ (φ * β) → WeightedIrreducibilityBounds (F^[4] R) (ad L ℂ w) := fun w w' o q i j =>
    paired_splitting_comparison (F := F) l (contains_special_linear_iterate g b 3) (mem_theta_addition_law_iff.trans (up g R 0 3)) (x := (ad L ℂ w · j)) (Function.LeftInverse.injective (g := (minpoly_eq_of_monic_irreducible ℂ ω).mulVec) fun z => by
      rw [mulVec_mulVec, ← map_rational_matrix_mul_1, f1, a', matrix_invariant_one, one_mulVec]) (sc.mono (up g R 1 3)) (fun t => (congrArg (is_dependent_over_set _) (congrFun (congrFun q t) j)).mpr
        (weighted_bounds_mul (F := F) g (contains_special_linear_iterate g b 2) nR (weighted_irreducibility_of_even_height (F := F) g (s.mono (diagonal_exponent_le_add_one g R)) o) (sc.mono (up g R 1 2)) t j)) i
  have sl : EvenHeightInequalities (F^[4] R) L := ⟨contains_special_linear_iterate g b _, mem_theta_addition_law_iff.trans (up g R 0 4), fun i k j => abs_le_of_dependence (dependent_of_injective_map (Int.castRingHom ℂ) Int.cast_injective (by
    simpa [ad, Pi.single_apply] using u (Pi.single i 1) _ (by rw [mulVec_single_one]; exact fun t => sc t i) (lc _) k j))⟩
  have r : minpoly_eq_of_monic_irreducible ℝ (φ * β) * ad L ℝ (exists_positive_trace_ratio (ω * φ) *ᵥ H.y₀) = ad D.L ℝ y * minpoly_eq_of_monic_irreducible ℝ (φ * β) := by
    rw [ad_sub_1, Matrix.sub_mul, sub_eq_zero] at e
    rw [lq.derivation_valuation_bound_mono ℝ, map_rational_matrix_mul_1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * minpoly_eq_of_monic_irreducible ℝ β) ((congrArg (fun v => ad D.L ℝ (minpoly_eq_of_monic_irreducible ℝ φ *ᵥ v) * minpoly_eq_of_monic_irreducible ℝ φ) frame_residual).trans e.symm)
  have r' : minpoly_eq_of_monic_irreducible ℂ (φ * β) * ad L ℂ (block_mem_lie_algebra_iff (exists_positive_trace_ratio (ω * φ) *ᵥ H.y₀)) = ad D.L ℂ (block_mem_lie_algebra_iff y) * minpoly_eq_of_monic_irreducible ℂ (φ * β) := by
    rw [ad_complexification, ad_complexification, show minpoly_eq_of_monic_irreducible ℂ (φ * β) = (minpoly_eq_of_monic_irreducible ℝ (φ * β)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [minpoly_eq_of_monic_irreducible]]
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map Complex.ofRealHom) r).trans Matrix.map_mul)
  have h_loc_2054 : valuation_tuple_equivalent (G R) (block_mem_lie_algebra_iff (exists_positive_trace_ratio (ω * φ) *ᵥ H.y₀)) := (valuation_equivalent_of_ad_irreducible l sl p (u _ _ (valuation_tuple_equivalent.mono (diagonal_exponent_le_add_one g R) fun t => dependent_map Complex.ofRealHom (auxiliary_polynomial_substitution_1 t)) r')).mono
    (h.valuation_le_aeval_pow R 5)
  have sd : HeightGrowthBounds ⟨m, L, _, p⟩ (G R) := height_growth_bounds_iff.2 ⟨sl.mono (h.valuation_le_aeval_pow R 4), fun i => dependent_of_injective_map Complex.ofRealHom Complex.ofReal_injective (h_loc_2054 i)⟩
  exact ⟨⟨m, L, _, p⟩, β, ω * φ, χ, ist_101, ite_101, a1, a2, frame_residual, sd, h_arg_8449.mono (h.valuation_le_aeval_pow R 1), f1.symm, hχ⟩
theorem finite_condition_of_domain_vector (h : domain_vector_condition F G) : bounded_lie_direct_sum_decomposition G := by
  intro R m H b hm s
  have g := h.1
  obtain ⟨D, ι, π, d⟩ := exists_lie_direct_sum_decomposition H
  let e := (finSigmaFinEquiv (n := fun j => (H j).n)).symm
  obtain ⟨β, β', e1, e2⟩ : ∃ (β : Matrix _ _ ℚ) (β' : Matrix _ _ ℚ), (∀ x a, β x a = ι (e a).1 x (e a).2) ∧ ∀ a x, β' a x = π (e a).1 (e a).2 x :=
    ⟨of _, of _, fun _ _ => rfl, fun _ _ => rfl⟩
  have o : ∀ i j k l, (π i * ι j) k l = if (⟨i, k⟩ : Σ j, Fin (H j).n) = ⟨j, l⟩ then 1 else 0 := fun i j k l => by
    obtain rfl | q := eq_or_ne j i
    · simp [(d.cont_diff_at_smul_fderiv_apply j).one, one_apply]
    · rw [d.mul_vec_eq_zero_iff_of_intertwining i j q, if_neg fun u => q (congrArg Sigma.fst u).symm]; rfl
  have a : β * β' = 1 := d.sum ▸ Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, Matrix.sum_apply]
    exact (e.sum_comp fun p => ι p.1 x p.2 * π p.1 p.2 y).trans (Fintype.sum_sigma _)
  have a' : β' * β = 1 := Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, one_apply, ← e.injective.eq_iff]; exact o _ _ _ _
  have z : ∀ P : ℚ → Prop, P 0 → P 1 → ∀ j x k, P ((β' * ι j) x k) ∧ P ((π j * β) k x) := fun P p q j x k => by
    simp only [mul_apply, e1, e2]
    constructor <;> rw [← mul_apply, o] <;> split_ifs <;> assumption
  have c : ∀ i k j, (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k =
      (β' * ι (e i).1 * ((H (e i).1).L.c (e i).2).map (Int.cast : ℤ → ℚ) * (π (e i).1 * β) : Matrix _ _ ℚ) k j := fun i k j => by
    rw [show β *ᵥ Pi.single i 1 = ι (e i).1 *ᵥ Pi.single (e i).2 1 from funext fun x => by simp [e1], (d.cont_diff_at_smul_fderiv_apply _).inc,
      show ad (H (e i).1).L ℚ (Pi.single (e i).2 1) = ((H (e i).1).L.c (e i).2).map Int.cast by simp [ad, Pi.single_apply],
      mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [Matrix.mul_assoc]; rfl
  have sum_imaginary_smul_eq := z (· ∈ (Int.castRingHom ℚ).range) (zero_mem _) (one_mem _)
  have bounded_complexity_polynomial_locus := z (is_dependent_over_set R) (zero_is_dependent (blm_100 b)) (eq_one_iff_eventually_eq_one b)
  obtain ⟨L, p, -, -, y, t, hc⟩ := homogeneous_relations_change_basis D a a' fun i k j => by
    rw [c, mul_apply]
    refine (Int.castRingHom ℚ).mem_range.1 (sum_mem fun u _ => mul_mem ?_ (sum_imaginary_smul_eq _ _ _).2)
    rw [mul_apply]
    exact sum_mem fun v _ => mul_mem (sum_imaginary_smul_eq _ _ _).1 ((Int.castRingHom ℚ).mem_range_self _)
  refine ⟨⟨_, L, _, p⟩, fun j => β' * ι j, fun j => π j * β, ⟨fun j => ⟨?_, fun x => ?_, t.proj_comp_smul_add.mul (d.cont_diff_at_smul_fderiv_apply j).proj_comp_smul_add⟩, ?_, fun i j q => ?_,
    fun j => ?_⟩, height_growth_bounds_mono_2 (h.valuation_le_aeval_pow R 2) (height_growth_bounds_iff.2 ⟨⟨contains_special_linear_iterate g b _, ?_, fun i k j => pairing_condition_of_abs_det_le ((hc i k j).trans (c i k j)) ?_⟩, fun i => ?_⟩),
    fun j => ⟨fun x k => is_dependent_over_set_mono_1 (bounded_complexity_polynomial_locus j x k).1 (h.valuation_le_aeval_pow R 0), fun k x => is_dependent_over_set_mono_1 (bounded_complexity_polynomial_locus j x k).2 (h.valuation_le_aeval_pow R 0)⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, (d.cont_diff_at_smul_fderiv_apply j).one]
  · simp only [← mulVec_mulVec, t.inc, (d.cont_diff_at_smul_fderiv_apply j).inc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, d.sum, Matrix.one_mul, Matrix.mul_one, a']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, d.mul_vec_eq_zero_iff_of_intertwining i j q]
  · exact (congrArg (· *ᵥ _) (map_rational_matrix_mul_1 (R := ℝ) _ _)).trans ((mulVec_mulVec _ _ _).symm.trans ((congrArg _ y).trans (d.frame_residual j)))
  · exact (Finset.sum_le_card_nsmul _ _ R fun j _ => (s j).2.1.1).trans ((mat_101 (eval_two_relation_of_algebraic_coefficients hm) le_rfl).trans ((graded_fraction_bound_2 g b (k := 1)).trans (up g R 1 2)))
  · exact weighted_bounds_mul (F := F) g (definable_vector_combination g b) (eval_two_relation_of_algebraic_coefficients ((s _).2.1.1.trans (diagonal_exponent_le_add_one g R))) (weighted_bounds_mul g b (eval_two_relation_of_algebraic_coefficients (s _).2.1.1) (fun x k => (bounded_complexity_polynomial_locus _ x k).1)
      fun u v => exists_int_eq_coordinate ((s _).2.1.2 _ u v) (blm_100 b)) (fun k x => is_dependent_over_set_mono_1 (bounded_complexity_polynomial_locus _ x k).2 (diagonal_exponent_le_add_one g R)) k j
  · have : (exists_positive_trace_ratio β' *ᵥ D.y₀) i = (H (e i).1).y₀ (e i).2 := by
      rw [← d.frame_residual (e i).1]; simp only [mulVec, dotProduct, exists_positive_trace_ratio, map_apply, e2]
    exact (congrArg (is_dependent_over_set _) this).mpr (is_dependent_over_set_mono_1 ((height_growth_bounds_iff.1 (s _)).2 _) (up g R 0 2))
end PolynomialMethods.prime_finset_condition_6.IntegralLinearAlgebra
