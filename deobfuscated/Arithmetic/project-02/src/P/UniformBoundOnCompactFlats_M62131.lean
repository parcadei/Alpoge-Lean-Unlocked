import P.ComputableTowerConstant_M25363
import P.ExistsBoundAfterMatrixMap_M97574
import P.ResidueMatrixBound_M91796
import P.ApproximateTranslationWeightBound_M74813

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : padic_galois_group} {e : rational_alg_closure →+* ℂ}

open CategoryTheory in
theorem exists_equivariant_period_action [NumberField K] {A : ProperIntegralVariety K}
    {j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 A e} (t : dedekind_domain_field_condition_2.VarietyPeriodMap A Ω j) :
    ∃ φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ (dedekind_domain_field_condition_2.complex_realization_1 A e),
      TorsionPhasePermutation.PeriodActionCompatibility Ω j φ ∧
      (∀ σ P, (φ σ P).point_morphism = spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ P.point_morphism) ∧
        ∀ (σ : RingAut ℂ) (γ : number_field_extension_data_1 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → TorsionPhasePermutation.period_form_galois_condition j φ B σ →
          period_galois_compatibility j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := variety_base_change.map_abelian_variety_points A (i := algebraMap K rational_alg_closure) e rfl
  have inj : Function.Injective io := map_abelian_variety_points_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : dedekind_domain_field_condition_2.complex_realization_1 A e} (q : n • y = 0) : ∃ P, io P = y :=
    exists_point_base_change_preimage
      (field_property_of_nsmul_surjective arithmetic_geometry_principle_1) rfl z q
  have fx (σ : fixing_subgroup_1 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : fixing_subgroup_1 (e '' K) →* Module.End ℤ (dedekind_domain_field_condition_2.complex_realization_1 A e) :=
    { toFun σ := (dedekind_domain_field_condition_2.complex_realization_endomorphism A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 (RingHom.id ℂ) ≫ P.point_morphism = _
        simp [spec_map_2])
      map_mul' σ τ := LinearMap.ext fun P => variety_base_change.ext (by
        change spec_map_2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.point_morphism =
          spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 (τ.1 : ℂ →+* ℂ) ≫ P.point_morphism
        simp [spec_map_2]) }
  have admissible_polynomial_family_estimate (σ : fixing_subgroup_1 (e '' K)) (ν : number_field_extension_data_1 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := variety_base_change.ext (by
    change spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 e ≫ _ =
      spec_map_2 e ≫ spec_map_2 (ν.1 : rational_alg_closure →+* rational_alg_closure) ≫ _
    rw [← Category.assoc, ← Category.assoc, spec_map_comp_1, spec_map_comp_1]
    congr 2
    exact RingHom.ext q)
  have ga : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := exists_finite_point_stabilizer_support P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_induced_field_map e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.torsion_phase_of_fixed_embedding (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have exists_valuation_comparison_family : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨TorsionPhasePermutation.mem_fixer_image_of_forall exists_valuation_comparison_family, by
        rw [← ha, ← ha']; exact admissible_polynomial_family_estimate _ γ hσ P⟩ ⟨TorsionPhasePermutation.mem_fixer_image_of_forall exists_valuation_comparison_family, by
          rw [← hb, ← hb']; exact admissible_polynomial_family_estimate _ γ hσ Q⟩

theorem integral_matrix_lift_criterion {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ arithmetic_scheme_data} {c : arithmetic_scheme_data}
    {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : integral_matrix_pair_condition r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ,
      R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine arithmetic_scheme_data.map_injective_1 (((isUnit_transpose _).2 hr).mul_left_cancel
    (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → arithmetic_scheme_data) = 16 • E.map (↑) from map_nsmul
    (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem equivariant_period_map_descent {A : AbelianVariety_2 K} {F : Com_100 A e g} {χ E}
    (hχ : equivariant_character_condition χ)
    (inv : ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) {j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1
      (dedekind_domain_field_condition_2.proper_model A) e} {φ} (ga : TorsionPhasePermutation.PeriodActionCompatibility Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : number_field_extension_data_1 K) B, (∀ z, σ (e z) = e (γ.1 z)) →
      TorsionPhasePermutation.period_form_galois_condition j φ B σ →
      period_galois_compatibility j γ σ fun a b => B a b) {T : (polynomial_map_family_condition g → ℝ) →ₗ[ℝ] period_coordinate_space (Fin g)}
        (exists_theta_mem_mul_with_smul_identity : Function.Surjective T)
    (h_loc_10535 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : polynomial_map_family_condition g → ℤ,
      j (T fun i => m i) = 0)
    (hsym : ∀ x y, real_pairing (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : fixing_subgroup_1 (e '' K)) :
    ∃ G, period_transformation_law Ω 1 G ∧ (∀ l, j l = 0 → stable_of_integral_pairing 1 (16 • l) G = G) ∧ ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        φ σ (j a) = j (U a) ∧
        σ.1 (theta_value_1 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (complex_phase (16 * real_pairing a b)) = complex_phase (16 * real_pairing
            (U a) (U b)) := by
  have exists_valuation_comparison_family : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := exists_induced_field_map e exists_valuation_comparison_family
  obtain ⟨B, G, int, integral_of_derivation_valuation_bounds, law⟩ := TorsionPhasePermutation.exists_integral_period_pairing ga exists_valuation_comparison_family
  have pair := key σ.1 s B hσ (TorsionPhasePermutation.torsion_phase_compatibility exists_valuation_comparison_family int fun n n0 =>
    (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
      toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : polynomial_map_family_condition g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have sta_101 : of D = 16 • E := integral_matrix_lift_criterion ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (period_pairing_compatibility (s := ⟨s.1, s.2⟩) hχ hσ h_loc_10535 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * real_pairing a b := by
    obtain ⟨x, rfl⟩ := exists_theta_mem_mul_with_smul_identity a
    obtain ⟨y, rfl⟩ := exists_theta_mem_mul_with_smul_identity b
    rw [hD, hsym, sta_101, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (integral_of_derivation_valuation_bounds eq).1, (integral_of_derivation_valuation_bounds eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem Com_100.uniform_bound_on_compact_flats [NumberField K] {A : AbelianVariety_2 K} (F : Com_100 A e g)
    {χ E k}
    (hχ : equivariant_character_condition χ) (hE : IsPolarizationOfExponent F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) : ∃ X : SeparatingFormFamily g k _ _, F.Isc_100 X := by
  obtain ⟨Ω, N, C, h_mem_2487, hN, hP, hC⟩ := exists_nonsingular_period_approximation F.flat_graded_frame hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_loc_21107 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_mem_2487.exists_period_linear_equiv
  let T : (polynomial_map_family_condition g → ℝ) →ₗ[ℝ] period_coordinate_space (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ period_vector Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, period_vector]
    congr 3 <;> exact funext fun i => by simp [T, complexify_vector_1, mulVec, dotProduct]
  have h_loc_3002 (m : polynomial_map_family_condition g → ℤ) :
    T (fun i => m i) = period_lattice_vector ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, period_lattice_vector, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : period_coordinate_space (Fin g) →+ dedekind_domain_field_condition_2.complex_realization_1 (dedekind_domain_field_condition_2.proper_model A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ period_vector Ω a) := by rw [← hper]; rfl
  have h_loc_10535 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : polynomial_map_family_condition g → ℤ) : j (T fun i => m i) = 0 := (h_loc_10535 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : dedekind_domain_field_condition_2.VarietyPeriodMap (dedekind_domain_field_condition_2.proper_model A) Ω j := ⟨F.dim_eq, h_mem_2487, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_period_lattice_iff_exists_vector.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_loc_3002 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_loc_21107, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_period_lattice_iff_exists_vector.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_loc_3002, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show period_lattice_vector _ = C.det • period_lattice_vector l by
        ext <;> simp [period_lattice_vector], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩, hN, hj⟩
  have hsym (x y) : real_pairing (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, real_pairing, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective T :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_loc_21107)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := exists_equivariant_period_action t
  have exp (l) : j (k • period_lattice_vector l) = 0 := by
    obtain ⟨E', hle_121⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero h_loc_21107).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, hle_121, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_loc_3002, mulVec_mulVec, q, smul_mulVec, one_mulVec,
      show period_lattice_vector _ = k • period_lattice_vector l by ext <;> simp [period_lattice_vector]] at this
  have specializes_to_endomorphism_polynomial := equivariant_period_map_descent hχ inv ga key exists_theta_mem_mul_with_smul_identity h_loc_10535 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, h_mem_2487, k₀, t.surjective, fun a z => mem_period_lattice_iff_exists_vector.1 (t.ker.1 z), exp,
    specializes_to_endomorphism_polynomial⟩, ⟨N, hN, hj⟩, mor⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.arithmetic_error_bound
    ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField Height

theorem exists_bounded_orbit_generator {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ}
    (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, ArithmeticComplexityBounds (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x,
        σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := exists_bounded_integral_primitive_element hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl,
    (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((w_arith.GoodReduction_1.height_le_log_of_integral_1 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_,
      fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem exists_lift_complex_automorphism (e : rational_alg_closure →+* ℂ) (σ : RingAut ℂ) :
    ∃ γ : RingAut rational_alg_closure, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ rational_alg_closure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ rational_alg_closure := IsAlgClosure.normal ℚ rational_alg_closure
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal rational_alg_closure).toRingEquiv, τ.restrictNormal_commutes rational_alg_closure⟩

variable {K : padic_galois_group} {A : AbelianVariety_2 K} {e : rational_alg_closure →+* ℂ} {g k N M : ℕ}

theorem Com_100.product_geodesic_apply (F : Com_100 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : faltings_model_data A, N • P = 0 ∧ integral_realization_type.map_abelian_variety_points A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.exp_parameter_spec.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_,
    (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.exponent_comparison 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : polynomial_map_family_condition g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem Com_100.uniformization_chart_degree_bound [NumberField K] (F : Com_100 A e g) {X : SeparatingFormFamily g k _ _}
    (c : F.Isc_100 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w), n < E.p → padic_embedding_condition A w) :
    ∃ (L : padic_galois_group) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (IdealMatrices.towerConst_1 D * (n * n.factorial + n + 1)) ∧
        ∀ σ : fixing_subgroup (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := finite_nsmul_kernel arithmetic_geometry_principle_1
    (dedekind_domain_field_condition_2.proper_model A) N₀
  obtain ⟨L, _, -, deg, fix⟩ :=
    IdealMatrices.torsion_action_of_finite_stabilizer (DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K)
    (weierstrass_representation_space (dedekind_domain_field_condition_2.proper_model A))) fin
    ((arithmetic_geometry_principle_1 _ (dedekind_domain_field_condition_2.proper_model A) _ N₀).2.le.trans
      (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (exists_finite_fixing_set fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  refine ⟨L, ‹_›, deg, nat_abs_le_pow_of_log_bound hK size (log_discriminant_tower_bound deg S fun w hw hf γ i =>
    (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.product_geodesic_apply N₀ hy
  obtain ⟨γ, hγ⟩ := exists_lift_complex_automorphism e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : faltings_field_data K) • P =
    P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine integral_realization_type.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (spec_map e) P.point_morphism) =
    CategoryTheory.CategoryStruct.comp (spec_map e)
      (CategoryTheory.CategoryStruct.comp (spec_map (γ : rational_alg_closure →+* rational_alg_closure))
        P.point_morphism)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : rational_alg_closure →+* rational_alg_closure) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem SeparatingFormFamily.exists_theta_coefficient_phase {C : Type} [AddCommGroup C] {Γ} (X : SeparatingFormFamily g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.base_estimate_of_norm_transform b x = 0 ∨ ∃ (n : ℤ) (r : paired_residue_indices (Fin g) M),
      X.base_estimate_of_norm_transform b x = complex_phase (1 / M ^ 2) ^ n * theta_coefficient M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = torsion_card_le_degree_pow M l := by
    rw [torsion_card_le_degree_pow, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold SeparatingFormFamily.base_estimate_of_norm_transform
  split_ifs
  · exact .inr (period_coordinate_eval_eq X.exi_130 _ b ▸ normalized_generic_point_eq_exp X.exi_130 M₀ d l b)
  · exact .inl rfl

theorem SeparatingFormFamily.exists_theta_preimage_of_torsion {C : Type} [AddCommGroup C] {Γ} (X : SeparatingFormFamily g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (theta_coefficient M X.Ω b₀)⁻¹ * X.base_estimate_of_norm_transform a x = z.i y ∧
      logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := z.torsion_subgroup_reduction
  rw [eq] at hκ
  rcases X.exists_theta_coefficient_phase M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← phase_int_mul,
      complex_phase_eq_of_even_shift_1 (t := 0) 1 (by push_cast; field_simp; ring), complex_phase_zero])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ infinite_place_bounds_1, mul_left_comm,
      inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (mul_height_div_le _ _ _)

theorem SeparatingFormFamily.is_algebraic_of_torsion {C : Type} [AddCommGroup C] {Γ} (X : SeparatingFormFamily g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {c ε θ} (dyadic_quadratic_valuation_bound : ComplexThetaRealization e X.Ω c ε θ) {b₀} (n₀ : theta_coefficient M X.Ω b₀ ≠ 0) (a) {m : ℕ}
      (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((theta_coefficient M X.Ω b₀)⁻¹ • X.base_estimate_of_norm_transform a) x) := by
  have alg (y : rational_alg_closure) : IsAlgebraic ℚ (e y) :=
    ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have exists_rational_intertwiner_of_weight_vanishing (j : ℕ) (r : paired_residue_indices (Fin g) j) : theta_coefficient j X.Ω r = c * e (θ (matrix_parameter_of_residues r)) :=
    .trans (congrArg (theta_value_1 X.Ω) (by
      ext <;> simp [residue_period_coordinates, geometric_differential,
        matrix_parameter_of_residues])) (dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing (matrix_parameter_of_residues r))
  have root (j : ℕ) : complex_phase (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) :=
    ((dyadic_quadratic_valuation_bound.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.exists_theta_coefficient_phase (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [exists_rational_intertwiner_of_weight_vanishing] at n₀
  rw [v, exists_rational_intertwiner_of_weight_vanishing M, exists_rational_intertwiner_of_weight_vanishing (M * m), root, mul_left_comm, inv_mul_eq_div,
    mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

end NumberFieldEmbeddings_1

end
