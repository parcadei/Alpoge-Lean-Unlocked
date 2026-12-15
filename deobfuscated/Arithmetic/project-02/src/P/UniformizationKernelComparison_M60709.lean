import P.ThetaValueCompatibility_M70888
import P.EncardBoundedPolynomialPairsLe_M06581
import P.ExistsCommonNumberField_M20217
import P.ScaledAdjointEmbedding_M09875

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {K : faltings_data} [NumberField K] {A B : AbelianVariety_2 K} {e : base_field →+* ℂ}
    {g q k m m' : ℕ} {F : Com_100 A e g}
  {F' : Com_100 B e g} {Y : EquivariantAnalyticCover g q m (integral_realization_type A (e.comp (algebraMap K base_field)))
    (fixing_subgroup (e '' K))}
  {Y' : EquivariantAnalyticCover g q m' (integral_realization_type B (e.comp (algebraMap K base_field))) (fixing_subgroup (e '' K))}

omit [NumberField K] in
private theorem Com_100.TranslationInvariantForms.wit_101 (h : F.TranslationInvariantForms Y) {σ : fixing_subgroup (e '' K)}
    {s : faltings_field_data K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : faltings_model_data A) :
      Y.action σ (integral_realization_type.map_abelian_variety_points A e rfl P) = integral_realization_type.map_abelian_variety_points A e rfl (s • P) := by
  refine integral_realization_type.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (spec_map e) P.point_morphism) =
    CategoryTheory.CategoryStruct.comp (spec_map e) (CategoryTheory.CategoryStruct.comp
      (spec_map (s.1 : base_field →+* base_field)) P.point_morphism)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : base_field →+* base_field) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z =>
    (hs z).symm]

private theorem inverse_matrix_action {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem Com_100.TranslationInvariantForms.uniformization_kernel_comparison (h : F.TranslationInvariantForms Y) (h' : F'.TranslationInvariantForms Y')
    {U : period_coordinate_space (Fin g) ≃ₗ[ℝ] period_coordinate_space (Fin g)}
    (u : Y.ComplexPeriodMap Y' U) (u' : Y'.ComplexPeriodMap Y U.symm) : Isomorphic_1 A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.exi_130.exists_period_linear_equiv
  obtain ⟨P', hP'⟩ := Y'.cover.exi_130.exists_period_linear_equiv
  obtain ⟨T, hT⟩ := u.linear
  have exists_theta_mem_mul_with_smul_identity (z) : ∃ a, N *ᵥ period_vector Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) :
    toLin' (N' * T * N⁻¹) (N *ᵥ period_vector Y.cover.Ω a) = N' *ᵥ period_vector Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, inverse_matrix_action hN, ← mulVec_mulVec, ← hT,
      LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z
    obtain ⟨b, rfl⟩ := exists_theta_mem_mul_with_smul_identity w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, inverse_matrix_action hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine number_field_matrix_spec.uniformization_kernel_comparison F F' (.ofInjectiveEndo _ inj) (fun z =>
    ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z
    obtain ⟨b, rfl⟩ := exists_theta_mem_mul_with_smul_identity w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_2 e s.1
    let τ : fixing_subgroup (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.wit_101 (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.wit_101 (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (polynomial_map_family_condition g → ℝ) ≃ₗ[ℝ] period_coordinate_space (Fin g)}
    {E E' a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ}
  {U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)}

omit [NumberField K] in
private theorem Com_100.IsForm_1.exists_bounded_integer_relation_2 (form : F.IsForm_1 Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ period_vector Y.cover.Ω x)) {x : polynomial_map_family_condition g →
      ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : polynomial_map_family_condition g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.flat_graded_frame.2.1 (by simpa using hc)⟩

theorem Com_100.TranslationInvariantForms.form_compatibility_of_cover (h : F.TranslationInvariantForms Y) (h' : F'.TranslationInvariantForms Y') (h_loc_21871 : N.det ≠ 0)
    (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ period_vector Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ period_vector Y'.cover.Ω x))
      (form : F.IsForm_1 Y.cover.Ω N T E)
    (weight_pairing_identity : F'.IsForm_1 Y'.cover.Ω N' T' E') (linear : matrix_correspondence F.complex F'.complex a)
    (conjugate : ∀ s, mat_104 (F.law s) (F'.law s) a a) (hU : ∀ x,
      U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.ComplexPeriodMap Y' U := by
  have kernel (v) (wed_100 : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.exists_bounded_integer_relation_2 map wed_100
    rw [hU, map', weight_pairing_identity.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ wed_100 hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM,
      ← inverse_matrix_action hN' (period_vector _ _), hU,
      weight_pairing_identity.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.exists_map_of_matrix_correspondence F' linear
  have point (c : polynomial_map_family_condition g → ℚ) :
    Y.cover.map (T fun i => c i) = integral_realization_type.map_abelian_variety_points A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : polynomial_map_family_condition g → ℚ) :
    Y'.cover.map (U (T fun i => c i)) = integral_realization_type.map_abelian_variety_points B e rfl (φ (F.torsion c)) := by
    rw [hU, map', weight_pairing_identity.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := exists_lift_complex_automorphism e σ.1
  let s : faltings_field_data K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at wed_100
  obtain ⟨c, hc⟩ := form.exists_bounded_integer_relation_2 map wed_100
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i =>
    (c i : ZMod n)) i)
  have law := (F.exponent_comparison s n c c').2 (funext hc').symm
  rw [point, h.wit_101 hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.wit_101 hs, (Com_100.smul_torsion_equivariance hφ hφ s).1 (conjugate s) n c, law,
    ← point', this]

omit [NumberField K] in
theorem EquivariantAnalyticCover.ComplexPeriodMap.polarization_of_alternating_form (u : Y.ComplexPeriodMap Y' U) (h_loc_21871 : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ period_vector Y.cover.Ω x))
      (form : F.IsForm_1 Y.cover.Ω N T E)
    (weight_pairing_identity : F'.IsForm_1 Y'.cover.Ω N' T' E') (hE : IsPolarizationOfExponent F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.paired_label_condition Y' (4 ^ H) (Y.lattice_product_comparison Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, h_mem_2487, hM, second⟩ := F.exists_positive_form_presentation (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt,
        transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by
        norm_num))))).add_posSemidef small)
  refine u.cover_integrality_bound (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) h_mem_2487 (fun v =>
    ?_) (fun v wed_100 => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, inverse_matrix_action hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.exists_bounded_integer_relation_2 map wed_100
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, weight_pairing_identity.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec,
      dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose,
        smul_eq_mul]
    ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open Matrix

theorem The_100.Isw_100.uniformization_kernel_comparison {K : faltings_data} {g k m : ℕ} {c : The_100 g k m}
    {A B : AbelianVariety_2 K}
    (h : c.Isw_100 A) (h' : c.Isw_100 B) : Isomorphic_1 A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  affine_cover_comparison a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem number_field_theta_table_hypothesis_holds : isomorphic_of_invariant_pair_approximation := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' exists_integral_tuple_of_valuation_bound h_arg_11133 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := exists_integral_tuple_of_valuation_bound.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_larger_reduced_system exists_integral_tuple_of_valuation_bound he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_larger_reduced_system h_arg_11133 he
  obtain ⟨U, u, u'⟩ := (link.cover_map_prod v exists_integral_tuple_of_valuation_bound.dvd t t').exists_continuous_linear_equiv_uniformization (by
    convert link.symm.cover_map_prod v' exists_integral_tuple_of_valuation_bound.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ =>
      ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.the_101 (s.uniformization_kernel_comparison s' u u')).the_101 (a.uniformization_kernel_comparison a₀)).uniformization_kernel_comparison b

theorem number_field_degree_bound_condition_1.number_field_bound_of_matrix_bound {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : number_field_degree_bound_condition_1 β H) :
    theta_pair_valuation_extension_bound β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg scaled_ball_mean_le_integral hg good v v' exists_integral_tuple_of_valuation_bound h_arg_11133 a b iso
  obtain ⟨e, -, -, he, -⟩ := exists_integral_tuple_of_valuation_bound.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_larger_reduced_system exists_integral_tuple_of_valuation_bound he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_larger_reduced_system h_arg_11133 he
  obtain ⟨χ, hχ⟩ := exists_equivariant_character K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.exists_polarization_form Y.cover hN map
  obtain ⟨T', E', weight_pairing_identity, hle_121⟩ := F'.exists_polarization_form Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, homogeneous_system_change_of_basis⟩ :=
    h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), scaled_ball_mean_le_integral⟩ (fun w D lt =>
      (a₀.uniformization_kernel_comparison a).iterated_derivative_bound_of_iso (good.2 w D lt)) B₀ F' χ E E' hχ hE hle_121
    (s.integral_matrix_pair_of_group_action map form hχ) (s'.integral_matrix_pair_of_group_action map' weight_pairing_identity hχ)
    (((b.the_101 iso).the_101 (a₀.uniformization_kernel_comparison a)).uniformization_kernel_comparison b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) S}
    (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p,
      ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.form_compatibility_of_cover s' hN hN' map map' form weight_pairing_identity linear conjugate hU
  have u' := s'.form_compatibility_of_cover s hN' hN map' map weight_pairing_identity form (swap linear) (fun γ =>
    (swap (conjugate γ).symm).symm) hU'
  refine The_100.exists_paired_label_family v v' (((dvd_mul_right q q).mul_right _).trans exists_integral_tuple_of_valuation_bound.dvd) t t' u
    u'
    (u.polarization_of_alternating_form hN map form weight_pairing_identity hE hle_121.alternating hU small)
    (u'.polarization_of_alternating_form hN' map' weight_pairing_identity form hle_121 hE.alternating hU' ?_)
  convert homogeneous_system_change_of_basis.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear,
    transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul,
      Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end NumberFieldEmbeddings_1

end
