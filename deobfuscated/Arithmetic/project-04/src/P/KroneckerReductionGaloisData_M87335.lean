module
public import P.TorsionEmbeddingProperty_M76378
public import P.MulVecNeZeroOfLeftInverse_M02163
public import P.ExistsLocalFactorMatrixOfDet_M08320
public import P.ExistsSmulOfSpecialValue_M45301
public import P.FourierExpansionOne_M88575
public import P.ExistsVectorMovedUpToSign_M29285
public import P.PrimeReductionComparison_M07173
public import P.ModularDiscriminantEqJInv_M29589
public import P.KroneckerLocalFactorEstimate_M76744
public import P.HasSumBivariateProduct_M46442

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

open Classical in
theorem kronecker_reduction_galois_data (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, is_period_pair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_loc_24636 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = prime_complex_parameter p)
    (commute_adjoin_of_commute_pow : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → PrescribedLocalFactors A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_discriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : jInv_1 (W s) = 0 ∨ jInv_1 (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (h_mem_2368 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (h_loc_8945 : PrescribedLocalFactors A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (degree_budget : ιM j₀ = modular_discriminant (τ₀ g))
    (h_loc_4019 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (weierstrass_point_coordinate k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_le_5730 : PrescribedLocalFactors X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_mem_1582 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → is_matrix_lift ψ ((k : ℤ) • X₀))
    (h_loc_6581 : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1) :
    ∃ (Q : Polynomial (Polynomial M)) (eval_annihilator_eq_zero_iff : M), Q.Monic ∧
      (∀ i k, w'.valuation M ((Q.coeff i).coeff k) ≤ 1) ∧ w'.valuation M eval_annihilator_eq_zero_iff = 1 ∧
      (Q.map (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv_1 (W g)))))).eval
        (algebraMap L M ρ * eval_annihilator_eq_zero_iff) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (ε : ℝ), ε < δ → dist z (τ₀ g) ≤ ε →
        ‖((Q.coeff i).map ιM).eval (modular_discriminant z)‖ ≤ C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  have h_le_1056 : 7 ≤ p := by omega
  have h_loc_6545 := prime_reduction_comparison (Fact.out : p.Prime) hl h_mem_945 mul_map_div_of_fixed q hq w hw w' hw'
  obtain ⟨⟨h_mem_2060, hprim⟩, A, h_mem_1368, h_mem_1379, h_mem_2342⟩ := exists_primitive_root_and_subring ιM w' p hζ
  obtain ⟨H, h_arg_8947, hH⟩ := exists_finset_of_matrix_lifts ψ h_le_5730 K₀ h_mem_1582
  set μ₀ := N * K₀ with hμ₀
  set red : SL(2, ℤ) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) with h_arg_5031
  have h_loc_10644 : ∀ γ : SL(2, ℤ),
      ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have h_cont_63 : ∀ (h : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → h.1.mulVec v ≠ 0 := by
    intro h v wed_100 e
    apply wed_100
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel h,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  have hgs : ∀ i : Fin 2, i ≠ s → i = g := by
    intro i hi
    have h1 : i.val ≠ s.val := fun e => hi (Fin.ext e)
    have h2 : s.val ≠ g.val := fun e => hsg (Fin.ext e)
    have := i.isLt
    have := s.isLt
    have := g.isLt
    exact Fin.ext (by omega)
  have h_loc_17870 : ∀ i, modular_discriminant (τ i) = ιM (algebraMap L M (algebraMap K L (jInv_1 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, h_arg_6782, -⟩ := hτ i
    rw [modular_discriminant_eq_j_inv hT.modular_value_1 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) h_arg_6782,
      ← RingHom.comp_apply ιM, h_loc_24636, jInv_1, jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  obtain ⟨c, hc, hjc⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ jInv_1 (W s) = c := by
    rcases hjs with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1728, Or.inr rfl, by rw [h]; norm_num⟩
  have hlo_147 : modular_discriminant (τ s) = c := by rw [h_loc_17870, hjc, map_natCast, map_natCast, map_natCast]
  obtain ⟨g₀, hg₀⟩ := exists_smul_of_special_value hT.fiber_card_prod_le_card_fin hc hlo_147
  set k' := ternary_index c with hk'
  set InvariantLieSubalgebra : Finset SL(2, ZMod p) :=
    Finset.univ.filter fun h => ∀ U : SL(2, ℤ), U • τ s = τ s → red U ≠ h with h_mem_2445
  have h_loc_15525 : ∀ h ∈ InvariantLieSubalgebra, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • τ s = τ s →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro h hh
    rw [h_mem_2445, Finset.mem_filter] at hh
    rw [hg₀]
    exact exists_separating_vector h_le_1056 c g₀ h fun U hU e =>
      hh.2 U (by rw [hg₀]; exact hU) (Subtype.ext e)
  set Adj_101 : Finset SL(2, ZMod p) := Finset.univ.filter fun h => h ≠ 1 ∧ h ≠ -1 with h_mem_2392
  have h_exists_137 : ∀ h ∈ Adj_101, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (h⁻¹).1.mulVec a ≠ a ∧
      (h⁻¹).1.mulVec a ≠ -a := by
    intro h hh
    rw [h_mem_2392, Finset.mem_filter] at hh
    refine exists_vector_moved_up_to_sign h⁻¹ (inv_ne_one.2 hh.2.1) fun e => hh.2.2 ?_
    rw [← inv_inv h, e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! as is_unit_of_invertible_change using h_loc_15525
  choose! integral_projection_criterion h_le_4758 using h_exists_137
  obtain ⟨h_arg_9205, h_arg_12671⟩ : ∃ h_arg_3910 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (h_arg_3910 v) = valuation_exponent_1 0 p * modular_torsion_coordinate 0 p v (τ₀ g) := by
    choose! f hf using (commute_adjoin_of_commute_pow (τ₀ g) A₀ hA₀ h_loc_8945).2 0
    exact ⟨f, hf⟩
  set h_loc_14119 : (Fin 2 → ZMod p) → M := fun v => algebraMap L M (weierstrass_point_coordinate k' p (W s) (e s v)) with h_arg_13050
  have h_ne_zero_360 : ∀ v, v ≠ 0 → ιM (h_loc_14119 v) = valuation_exponent_1 k' p * modular_torsion_coordinate k' p v (τ s) := by
    intro v wed_100
    change (ιM.comp (algebraMap L M)) _ = _
    rw [h_loc_24636]
    exact torsion_embedding_property ι p (W s) (e s) (he s) (τ s) (hτ s) (hΔ s) k' v wed_100
  set transfer_of_algebraic_independent_images : Fin 2 → Fin 3 := fun i => if i = s then k' else 0 with h_le_515
  set rel_101 : Fin 2 → Finset SL(2, ZMod p) := fun i => if i = s then InvariantLieSubalgebra else Adj_101 with analytic_condition_12
  set directional_valuation_bounds : Fin 2 → SL(2, ZMod p) → Fin 2 → ZMod p := fun i => if i = s then as else integral_projection_criterion with idempotent_1
  set scaled_observable_family : Fin 2 → SL(2, ZMod p) → M := fun i h =>
    if i = s then h_loc_14119 ((h⁻¹).1.mulVec (as h)) else h_arg_9205 ((h⁻¹).1.mulVec (integral_projection_criterion h)) with hcM
  have h_mem_328 : ∀ i, ∀ h ∈ rel_101 i, directional_valuation_bounds i h ≠ 0 ∧ (h⁻¹).1.mulVec (directional_valuation_bounds i h) ≠ 0 ∧
      ιM (scaled_observable_family i h) = valuation_exponent_1 (transfer_of_algebraic_independent_images i) p * modular_torsion_coordinate (transfer_of_algebraic_independent_images i) p ((h⁻¹).1.mulVec (directional_valuation_bounds i h)) (τ₀ i) ∧
      w'.valuation M (scaled_observable_family i h) ≤ 1 := by
    intro i h hh
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [analytic_condition_12, idempotent_1, hcM, h_le_515, ite_true] at hh ⊢
      have ha0 := (is_unit_of_invertible_change h hh).1
      have analytic_polynomial_condition_of_special_linear := h_cont_63 h⁻¹ _ ha0
      have hC : IsIntegral ℤ (ιM.toIntAlgHom (h_loc_14119 ((h⁻¹).1.mulVec (as h)))) := by
        rw [RingHom.toIntAlgHom_apply, h_ne_zero_360 _ analytic_polynomial_condition_of_special_linear]
        refine scaled_torsion_coordinate_integral hT k' p ?_ analytic_polynomial_condition_of_special_linear
        rw [hlo_147]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (c : ℤ))
      refine ⟨ha0, analytic_polynomial_condition_of_special_linear, by rw [h_ne_zero_360 _ analytic_polynomial_condition_of_special_linear, h_mem_2368], ?_⟩
      exact w'.valuation_le_one (K := M) (⟨_, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
    · rw [hgs i hi] at hh ⊢
      simp only [analytic_condition_12, idempotent_1, hcM, h_le_515, hsg.symm, ite_false] at hh ⊢
      have ha0 := (h_le_4758 h hh).1
      have analytic_polynomial_condition_of_special_linear := h_cont_63 h⁻¹ _ ha0
      exact ⟨ha0, analytic_polynomial_condition_of_special_linear, h_arg_12671 _ analytic_polynomial_condition_of_special_linear, kronecker_local_factor_estimate hT ιM p w' hl (τ₀ g) A₀ hA₀ h_loc_8945 0
        _ analytic_polynomial_condition_of_special_linear _ (h_arg_12671 _ analytic_polynomial_condition_of_special_linear)⟩
  have submodule_norm_bounds : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → red γ ∈ rel_101 i := by
    intro i γ hγ
    by_cases hi : i = s
    · rw [hi, h_mem_2368] at hγ
      rw [hi]
      simp only [analytic_condition_12, ite_true]
      rw [h_mem_2445, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun U hU h_loc_9624 => hγ (γ * U⁻¹) ?_ ?_⟩
      · rw [← h_loc_10644, map_mul, map_inv, h_loc_9624, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      · rw [mul_smul, inv_smul_eq_iff.2 hU.symm]
    · rw [hgs i hi] at hγ ⊢
      simp only [analytic_condition_12, hsg.symm, ite_false]
      rw [h_mem_2392, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => hγ γ ?_ rfl, fun e => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← h_loc_10644, e]
        rfl
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ (fun a => Int.cast_neg a), ← h_loc_10644,
          e, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_neg]
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ h ∈ rel_101 i,
    ((valuation_exponent_1 (transfer_of_algebraic_independent_images i) p : ℂ) * modular_torsion_coordinate (transfer_of_algebraic_independent_images i) p (directional_valuation_bounds i h) z - ιM (scaled_observable_family i h)) ^ μ₀ with hT'
  have h_loc_9611 : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [← h_loc_10644, map_inv, show red γ = 1 from Subtype.ext hγ, inv_one,
        Matrix.SpecialLinearGroup.coe_one]
    have e := torsion_coordinate_product_smul hT.prime_residue_condition_116 (transfer_of_algebraic_independent_images i) p (rel_101 i) (directional_valuation_bounds i) (fun h => ιM (scaled_observable_family i h)) μ₀ γ z
    simp only [h1, Matrix.one_mulVec] at e
    exact e
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ ιM.fieldRange, field_range_valuation ιM w' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := torsion_sum_integrality hT.prime_residue_condition_75 (transfer_of_algebraic_independent_images i) A h_mem_1368
      (rel_101 i) (fun h => (red γ⁻¹).1.mulVec (directional_valuation_bounds i h)) (fun h hh => h_cont_63 _ _ (h_mem_328 i h hh).1)
      (fun h => ιM (scaled_observable_family i h)) (fun h hh => h_mem_1379 _ (h_mem_328 i h hh).2.2.2) μ₀
    refine ⟨B, φ, ?_, fun k => h_mem_2342 _ (hφ k)⟩
    convert hE using 2 with z
    exact torsion_coordinate_product_smul hT.prime_residue_condition_116 (transfer_of_algebraic_independent_images i) p (rel_101 i) (directional_valuation_bounds i) (fun h => ιM (scaled_observable_family i h)) μ₀ γ z
  have h_loc_18716 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (γ • τ₀ i) ≤ ε → ‖T i z‖ ≤ C * ε ^ (N * H.card) := by
    intro i γ hγ
    have hh := submodule_norm_bounds i γ hγ
    obtain ⟨-, -, h_le_1258, -⟩ := h_mem_328 i _ hh
    have h_loc_11455 := hT.prime_residue_condition_116 (transfer_of_algebraic_independent_images i) p γ (((red γ)⁻¹).1.mulVec (directional_valuation_bounds i (red γ))) (τ₀ i)
    rw [← h_loc_10644, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h_loc_11455
    rw [h_arg_8947]
    exact torsion_sum_specialization hT.prime_residue_condition_75 (transfer_of_algebraic_independent_images i) (rel_101 i) (directional_valuation_bounds i)
      (fun h hh' => (h_mem_328 i h hh').1) (fun h => ιM (scaled_observable_family i h)) μ₀ hh (γ • τ₀ i) (by rw [h_le_1258, h_loc_11455])
  obtain ⟨Q₂, h_monic_31, h_le_1333, h_arg_13535, h_loc_13065⟩ := integral_fourier_basis_matrix_estimate hT.multivariate_condition hprim hR ψ hψ
    ιM.fieldRange ιM.mem_fieldRange_self (field_range_valuation ιM w') (restricted_place_compatibility ιM w') H hH
    (h_loc_9611 0) (h_loc_9611 1) (parabolic_lie_automorphism_exp_of_nilpotent_ad 0) (parabolic_lie_automorphism_exp_of_nilpotent_ad 1) (h_loc_18716 0) (h_loc_18716 1)
  set tt : Fin 2 → M := fun i => ∏ h ∈ rel_101 i,
    (algebraMap L M (weierstrass_point_coordinate (transfer_of_algebraic_independent_images i) p (W i) (e i (directional_valuation_bounds i h))) - scaled_observable_family i h) ^ μ₀ with h_loc_16547
  have h_loc_1576 : ∀ i, ιM (tt i) = T i (τ i) := by
    intro i
    simp only [h_loc_16547, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [← RingHom.comp_apply ιM, h_loc_24636,
      torsion_embedding_property ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) (transfer_of_algebraic_independent_images i) (directional_valuation_bounds i h) (h_mem_328 i h hh).1]
  have htu : ∀ i, w'.valuation M (tt i) = 1 := by
    intro i
    simp only [h_loc_16547, map_prod, map_pow]
    refine Finset.prod_eq_one fun h hh => ?_
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [analytic_condition_12, idempotent_1, hcM, h_le_515, ite_true] at hh ⊢
      obtain ⟨ha0, hab⟩ := is_unit_of_invertible_change h hh
      rw [kronecker_reduction_at_good_prime hT ιM p h_le_1056 w' h_loc_6545 c g₀ h_loc_14119
        (fun v wed_100 => by rw [h_ne_zero_360 v wed_100, hg₀]) (as h) _ ha0 (h_cont_63 h⁻¹ _ ha0)
        (fun U hU e => hab U (by rw [hg₀]; exact hU) e), one_pow]
    · rw [hgs i hi] at hh ⊢
      simp only [analytic_condition_12, idempotent_1, hcM, h_le_515, hsg.symm, ite_false] at hh ⊢
      obtain ⟨ha0, eva_108, hne'⟩ := h_le_4758 h hh
      obtain ⟨x, hx, hxv⟩ := h_loc_4019 0 (integral_projection_criterion h) ha0
      have hxe : x = h_arg_9205 (integral_projection_criterion h) := ιM.injective (by rw [hx, h_arg_12671 _ ha0])
      have hsep := kronecker_discriminant_reduction hT ιM p h_le_1056 w' h_loc_6545 (τ₀ g) j₀ degree_budget h_loc_6581.1 h_loc_6581.2 h_arg_9205 h_arg_12671
        (integral_projection_criterion h) _ ha0 (h_cont_63 h⁻¹ _ ha0) (Ne.symm eva_108) (fun e => hne' (neg_eq_iff_eq_neg.2 e).symm)
      rw [hxe] at hxv
      have hd : algebraMap L M (weierstrass_point_coordinate 0 p (W g) (e g (integral_projection_criterion h))) - h_arg_9205 ((h⁻¹).1.mulVec (integral_projection_criterion h)) =
          (h_arg_9205 (integral_projection_criterion h) - h_arg_9205 ((h⁻¹).1.mulVec (integral_projection_criterion h))) -
            (h_arg_9205 (integral_projection_criterion h) - algebraMap L M (weierstrass_point_coordinate 0 p (W g) (e g (integral_projection_criterion h)))) := by
        ring
      rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv),
        hsep, one_pow]
  set projection_relations_vanish := ιM.rangeRestrictFieldEquiv with heR
  have h_loc_23025 : ∀ k : ιM.fieldRange, ιM (projection_relations_vanish.symm k) = k := fun k =>
    congrArg Subtype.val (projection_relations_vanish.apply_symm_apply k)
  set valuation_threshold_1 : M := algebraMap L M (algebraMap K L (jInv_1 (W s))) with h_arg_8945
  have h_le_5940 : w'.valuation M valuation_threshold_1 ≤ 1 := by
    have h := w'.valuation_le_one (K := M) (c : 𝓞 M)
    rw [h_arg_8945, hjc, map_natCast, map_natCast]
    simpa using h
  set X' : Fin 2 → Polynomial M := fun i => if i = s then Polynomial.C valuation_threshold_1 else Polynomial.X with hX'
  set σ' : MvPolynomial (Fin 2) ιM.fieldRange →+* Polynomial M :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (projection_relations_vanish.symm : ιM.fieldRange →+* M)) X' with hσ'
  have exists_weighted_homogeneous_monic_relation : (Q₂.map σ').natDegree = Q₂.natDegree := h_monic_31.natDegree_map σ'
  refine ⟨Q₂.map σ', tt 0 * tt 1, h_monic_31.map σ', fun i k => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  ·
    set O := (w'.valuation M).integer
    have h_mem_2253 : ∀ j, X' j ∈ Polynomial.lifts O.subtype := by
      intro j
      by_cases hj : j = s
      · simp only [hX', hj, ite_true]
        exact Polynomial.C_mem_lifts O.subtype ⟨valuation_threshold_1, h_le_5940⟩
      · simp only [hX', hj, ite_false]
        exact Polynomial.X_mem_lifts O.subtype
    have hmem : σ' (Q₂.coeff i) ∈ Polynomial.lifts O.subtype := by
      rw [(Q₂.coeff i).as_sum, map_sum]
      refine Subsemiring.sum_mem _ fun e _ => ?_
      rw [hσ', MvPolynomial.eval₂Hom_monomial]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.prod_mem _ fun j _ => Subsemiring.pow_mem _ (h_mem_2253 j) _)
      have wed_100 : w'.valuation M (projection_relations_vanish.symm ((Q₂.coeff i).coeff e)) ≤ 1 :=
        (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (h_le_1333 i e)
      exact Polynomial.C_mem_lifts O.subtype ⟨_, wed_100⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem k
    rw [Polynomial.coeff_map, ← hy]
    exact y.2
  ·
    have h₁ : ∀ i, modular_discriminant (τ i) ∈ ιM.fieldRange := fun i => by
      rw [h_loc_17870 i]
      exact ιM.mem_fieldRange_self _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ ιM.fieldRange := by
      rw [← h_loc_1576 0, ← h_loc_1576 1, ← hρ, ← h_loc_24636, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact ιM.mem_fieldRange_self _
    have hyv : algebraMap L M ρ * (tt 0 * tt 1) = (projection_relations_vanish.symm : ιM.fieldRange →+* M) ⟨_, hy⟩ := by
      apply ιM.injective
      rw [RingEquiv.coe_toRingHom, h_loc_23025]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, h_loc_1576 0, h_loc_1576 1, ← RingHom.comp_apply ιM, h_loc_24636, hρ, mul_assoc]
    set Φ : MvPolynomial (Fin 2) ιM.fieldRange →+* M := MvPolynomial.eval₂Hom
      (projection_relations_vanish.symm : ιM.fieldRange →+* M) fun i => algebraMap L M (algebraMap K L (jInv_1 (W i))) with hΦ
    have h_le_1160 : (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv_1 (W g))))).comp σ' = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hΦ]) fun j => ?_
      by_cases hj : j = s
      · rw [hj]
        simp [hσ', hΦ, hX', h_arg_8945]
      · rw [hgs j hj]
        simp [hσ', hΦ, hX', hsg.symm]
    have h_loc_13548 : (projection_relations_vanish.symm : ιM.fieldRange →+* M).comp (MvPolynomial.eval ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩]) = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hΦ]) fun j => ?_
      apply ιM.injective
      fin_cases j <;> simp [hΦ, h_loc_23025, h_loc_17870]
    rw [Polynomial.map_map, h_le_1160, ← h_loc_13548, ← Polynomial.map_map, Polynomial.eval_map, hyv,
      Polynomial.eval₂_at_apply, h_loc_13065 (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  ·
    obtain ⟨C, r₀, hr₀, noe_100⟩ := h_arg_13535 i
    refine ⟨C, r₀, hr₀, fun z ε hε hz => ?_⟩
    have hε0 : 0 ≤ ε := dist_nonneg.trans hz
    set adjoint_conjugate_bracket_coordinates : Fin 2 → ℍ := fun j => if j = s then τ₀ s else z with h_loc_20426
    have hd : ∀ j, dist (adjoint_conjugate_bracket_coordinates j) (τ₀ j) ≤ ε := by
      intro j
      by_cases hj : j = s
      · simp only [h_loc_20426, hj, ite_true, dist_self]
        exact hε0
      · simp only [h_loc_20426, hj, ite_false]
        rw [hgs j hj]
        exact hz
    have weierstrass_root_parameters : ∀ j, (![modular_discriminant (adjoint_conjugate_bracket_coordinates 0), modular_discriminant (adjoint_conjugate_bracket_coordinates 1)] : Fin 2 → ℂ) j = modular_discriminant (adjoint_conjugate_bracket_coordinates j) := by
      intro j
      fin_cases j <;> rfl
    have hhom : (Polynomial.evalRingHom (modular_discriminant z)).comp ((Polynomial.mapRingHom ιM).comp σ') =
        (MvPolynomial.eval ![modular_discriminant (adjoint_conjugate_bracket_coordinates 0), modular_discriminant (adjoint_conjugate_bracket_coordinates 1)]).comp (MvPolynomial.map ιM.fieldRange.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', h_loc_23025]) fun j => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, weierstrass_root_parameters]
      by_cases hj : j = s
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_true, h_loc_20426, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, h_arg_8945, ← h_loc_17870, h_mem_2368]
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_false, h_loc_20426, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have com_102 : (((Q₂.map σ').coeff i).map ιM).eval (modular_discriminant z) =
        MvPolynomial.eval ![modular_discriminant (adjoint_conjugate_bracket_coordinates 0), modular_discriminant (adjoint_conjugate_bracket_coordinates 1)] (MvPolynomial.map ιM.fieldRange.subtype (Q₂.coeff i)) := by
      rw [Polynomial.coeff_map]
      exact congrArg (fun φ => φ (Q₂.coeff i)) hhom
    rw [com_102, exists_weighted_homogeneous_monic_relation]
    have h := noe_100 (adjoint_conjugate_bracket_coordinates 0) (adjoint_conjugate_bracket_coordinates 1) ε hε (hd 0) (hd 1)
    rwa [h_arg_8947] at h

end Corollaries_1
