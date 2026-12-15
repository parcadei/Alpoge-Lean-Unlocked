import P.ArithmeticSchemeConditionHolds_M46280
import P.SeparatingFormFamily_M56965

namespace NumberFieldEmbeddings_1

open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K PlaneCurveParametrizationData PlaneCurveParametrizationData.J PlaneCurveParametrizationData.J.Dua_101 finite_place_sum finite_place_sum.ControlledFiberMap
open GeometricMatrix (polynomial_sum_range_bound series_eval_pair_mem exists_subst_hom_preserving_constant)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : Equ_100} {e : Alg_100 →+* ℂ}

open CategoryTheory in
theorem exists_equivariant_period_action [NumberField K] {A : Abe_100 K} {j : V (Fin g) →+ BoundedCoefficientFamily A e} (t : PeriodUniformization A Ω j) :
    ∃ φ : int_106.bou_100 (e '' K) →* Module.End ℤ (BoundedCoefficientFamily A e), J.EquivariantPeriodMap Ω j φ ∧
      (∀ σ P, (φ σ P).derivation_compatibility_of_realizations = PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations) ∧ ∀ (σ : RingAut ℂ) (γ : compatible_group_actions K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → IntegralFieldRealization j φ B σ → period_galois_compatibility j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := PairedCoreHypotheses.WittCoordinateLift.map A (i := algebraMap K Alg_100) e rfl
  have inj : Function.Injective io := PairedCoreHypotheses.point_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : BoundedCoefficientFamily A e} (q : n • y = 0) : ∃ P, io P = y :=
    PairedCoreHypotheses.exists_lift_of_torsion (PairedCoreHypotheses.field_condition_of_nat_condition encard_ge_of_short_vector) rfl z q
  have fx (σ : int_106.bou_100 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : int_106.bou_100 (e '' K) →* Module.End ℤ (BoundedCoefficientFamily A e) :=
    { toFun σ := (exists_alg_equiv_of_fixed_values A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 (RingHom.id ℂ) ≫ P.derivation_compatibility_of_realizations = _
        simp [PairedCoreHypotheses.specMap_1])
      map_mul' σ τ := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.derivation_compatibility_of_realizations =
          PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 (τ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations
        simp [PairedCoreHypotheses.specMap_1]) }
  have admissible_polynomial_family_estimate (σ : int_106.bou_100 (e '' K)) (ν : compatible_group_actions K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := PairedCoreHypotheses.WittCoordinateLift.ext (by
    change PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 e ≫ _ =
      PairedCoreHypotheses.specMap_1 e ≫ PairedCoreHypotheses.specMap_1 (ν.1 : Alg_100 →+* Alg_100) ≫ _
    rw [← Category.assoc, ← Category.assoc, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2]
    congr 2
    exact RingHom.ext q)
  have ga : J.EquivariantPeriodMap Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.exists_theta_mem_mul_with_smul_identity _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := PairedCoreHypotheses.exists_nonzero_generic_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_compatible_action_of_fixes e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.height_bound_of_local_estimates (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have exists_valuation_comparison_family : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨Dua_101.projection_sum_smul_eq_self exists_valuation_comparison_family, by rw [← ha, ← ha']; exact admissible_polynomial_family_estimate _ γ hσ P⟩ ⟨Dua_101.projection_sum_smul_eq_self exists_valuation_comparison_family, by rw [← hb, ← hb']; exact admissible_polynomial_family_estimate _ γ hσ Q⟩

theorem integral_matrix_lift_criterion {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ arithmetic_scheme_data} {c : arithmetic_scheme_data} {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : integral_matrix_pair_condition r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ, R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine arithmetic_scheme_data.map_injective_1 (((isUnit_transpose _).2 hr).mul_left_cancel (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → arithmetic_scheme_data) = 16 • E.map (↑) from map_nsmul (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem equivariant_period_map_descent {A : Eff_100.Abe_100 K} {F : Com_100 A e g} {χ E} (hχ : equivariant_character_condition χ)
    (inv : ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) {j : V (Fin g) →+ BoundedCoefficientFamily (commuting_span_involution_bound A) e} {φ} (ga : J.EquivariantPeriodMap Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : compatible_group_actions K) B, (∀ z, σ (e z) = e (γ.1 z)) → IntegralFieldRealization j φ B σ →
      period_galois_compatibility j γ σ fun a b => B a b) {T : (polynomial_map_family_condition g → ℝ) →ₗ[ℝ] V (Fin g)} (exists_theta_mem_mul_with_smul_identity : Function.Surjective T)
    (h_loc_10535 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : polynomial_map_family_condition g → ℤ, j (T fun i => m i) = 0)
    (hsym : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : int_106.bou_100 (e '' K)) :
    ∃ G, DifferentiablePointGerm Ω 1 G ∧ (∀ l, j l = 0 → trdeg_of_independent_coordinate_polynomials 1 (16 • l) G = G) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 → φ σ (j a) = j (U a) ∧
        σ.1 (EvenAutomorphicFunctionConditions Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have exists_valuation_comparison_family : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := exists_compatible_action_of_fixes e exists_valuation_comparison_family
  obtain ⟨B, G, int, integral_of_derivation_valuation_bounds, law⟩ := Dua_101.conj ga exists_valuation_comparison_family
  have pair := key σ.1 s B hσ (Dua_101.integral_realization_of_pairing exists_valuation_comparison_family int fun n n0 => (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : polynomial_map_family_condition g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have sta_101 : of D = 16 • E := integral_matrix_lift_criterion ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (period_pairing_compatibility (s := ⟨s.1, s.2⟩) hχ hσ h_loc_10535 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * sym a b := by
    obtain ⟨x, rfl⟩ := exists_theta_mem_mul_with_smul_identity a
    obtain ⟨y, rfl⟩ := exists_theta_mem_mul_with_smul_identity b
    rw [hD, hsym, sta_101, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (integral_of_derivation_valuation_bounds eq).1, (integral_of_derivation_valuation_bounds eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem Com_100.uniform_bound_on_compact_flats [NumberField K] {A : Eff_100.Abe_100 K} (F : Com_100 A e g) {χ E k}
    (hχ : equivariant_character_condition χ) (hE : IsPolarizationOfExponent F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) : ∃ X : SeparatingFormFamily g k _ _, F.Isc_100 X := by
  obtain ⟨Ω, N, C, h_mem_2487, hN, hP, hC⟩ := exists_nonsingular_period_approximation F.flat_graded_frame hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_loc_21107 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  let T : (polynomial_map_family_condition g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ eve_101 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, eve_101]
    congr 3 <;> exact funext fun i => by simp [T, complex_of_rooted_direction_system, mulVec, dotProduct]
  have h_loc_3002 (m : polynomial_map_family_condition g → ℤ) : T (fun i => m i) = exists_kernel_vector_or_bounded_multiplier ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, exists_kernel_vector_or_bounded_multiplier, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ BoundedCoefficientFamily (commuting_span_involution_bound A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ eve_101 Ω a) := by rw [← hper]; rfl
  have h_loc_10535 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : polynomial_map_family_condition g → ℤ) : j (T fun i => m i) = 0 := (h_loc_10535 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : PeriodUniformization (commuting_span_involution_bound A) Ω j := ⟨F.dim_eq, h_mem_2487, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_lattice_iff_exists_embedding.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_loc_3002 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_loc_21107, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_embedding.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_loc_3002, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show exists_kernel_vector_or_bounded_multiplier _ = C.det • exists_kernel_vector_or_bounded_multiplier l by
        ext <;> simp [exists_kernel_vector_or_bounded_multiplier], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_loc_21107)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := exists_equivariant_period_action t
  have exp (l) : j (k • exists_kernel_vector_or_bounded_multiplier l) = 0 := by
    obtain ⟨E', hle_121⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero h_loc_21107).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, hle_121, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_loc_3002, mulVec_mulVec, q, smul_mulVec, one_mulVec, show exists_kernel_vector_or_bounded_multiplier _ = k • exists_kernel_vector_or_bounded_multiplier l by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]] at this
  have specializes_to_endomorphism_polynomial := equivariant_period_map_descent hχ inv ga key exists_theta_mem_mul_with_smul_identity h_loc_10535 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, h_mem_2487, k₀, t.exists_theta_mem_mul_with_smul_identity, fun a z => mem_lattice_iff_exists_embedding.1 (t.ker.1 z), exp, specializes_to_endomorphism_polynomial⟩, ⟨N, hN, hj⟩, mor⟩

end NumberFieldEmbeddings_1
