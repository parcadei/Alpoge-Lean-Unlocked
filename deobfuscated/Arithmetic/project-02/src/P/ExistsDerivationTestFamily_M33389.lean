import P.DiscreteOfIntegerCoordinates_M94749
import P.SubmoduleGroupProperty_M64476
import P.InvariantPairApproximation_M50620

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : EquivariantAnalyticCover g q m C Γ} {Y' : EquivariantAnalyticCover g q m' C' Γ}

noncomputable def SeparatingFormFamily.trivial_invariant_family {Ω : Matrix (Fin g) (Fin g) ℂ} (h : is_period_matrix Ω) (q₀ : q ≠ 0)
    (j : period_coordinate_space (Fin g) →+ C)
    (exists_theta_mem_mul_with_smul_identity : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l,
      a = period_lattice_vector l) (exponent : ∀ l, j (q • period_lattice_vector l) = 0) :
    SeparatingFormFamily g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  exi_130 := h
  ne_zero := q₀
  surjective := exists_theta_mem_mul_with_smul_identity
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨theta_value_1 Ω, h.period_matrix_level_one, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • period_lattice_vector l = period_lattice_vector (16 • l) from (map_nsmul (period_lattice_hom g) 16 l).symm]
      refine (h.theta_parity_transformation _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem proportional_iff_cross_mul {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem eval_binary_form_smul {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ)
    (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem exists_homogeneous_polynomial_sum (w : (Fin d → Fin m) → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ =>
    IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _,
      fun x => by simp⟩

theorem closed_coefficients_in_tower {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) :
    ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := plane_point_data.exists_fourier_family _ Q h
  exact ⟨w, fun x => by simp⟩

theorem extension_degree_bound_ne_zero (k₀ : k ≠ 0) : extension_degree_bound g k ≠ 0 := by
  unfold extension_degree_bound polynomial_level_bound
  positivity

namespace EquivariantAnalyticCover

theorem derivation_test_ne_zero (a : period_coordinate_space (Fin g)) : Y.exists_derivation_test_family a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.invariant_spanning_family_criterion.exists_integral_projective_family
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem cover_eq_iff_proportional {a b : period_coordinate_space (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.exists_derivation_test_family a i = c * Y.exists_derivation_test_family b i := by
  obtain ⟨f, Λ, h⟩ := Y.invariant_spanning_family_criterion.exists_integral_projective_family
  obtain ⟨P, hP⟩ := Y.cover.exi_130.exists_period_linear_equiv
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i =>
    ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem exists_scalar_galois_coordinates {σ : Γ} {a b : period_coordinate_space (Fin g)} :
    Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.exists_derivation_test_family a i) = c * Y.exists_derivation_test_family b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => derivation_test_ne_zero a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (cover_eq_iff_proportional.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def period_coordinate_vector_1 (l : coordinate_index_type_1 g k) : period_coordinate_space (Fin g) :=
  (16 : ℝ)⁻¹ • torsion_card_le_degree_pow (extension_degree_bound g k) (integer_series_to_laurent l)

theorem theta_table_compatible.exists_derivation_test_family {e : base_field →+* ℂ} {c : The_100 g k m} (h : Y.theta_table_compatible e c) (l i) :
    Y.exists_derivation_test_family (period_coordinate_vector_1 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (nsmul_inv_cast_smul (n := 16) (by decide) _)).trans (h i l)

theorem scaled_lattice_embedding_bound (k₀ : k ≠ 0) (hq : q ∣ k) {l : coordinate_index_type_1 g k} {x t}
    (h : integer_series_to_laurent l = x + (16 * k * extension_degree_bound g k) • t) :
    Y.cover.map (period_coordinate_vector_1 l) = Y.cover.map (((16 * extension_degree_bound g k : ℕ) : ℝ)⁻¹ • period_lattice_vector
      x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (extension_degree_bound g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (extension_degree_bound_ne_zero k₀)
  have e : period_coordinate_vector_1 l = ((16 * extension_degree_bound g (q * r) : ℕ) : ℝ)⁻¹ • period_lattice_vector x +
    r • q • period_lattice_vector t := by
    rw [period_coordinate_vector_1, torsion_card_le_degree_pow, h, period_lattice_vector_add,
      show period_lattice_vector (_ • t) = _ • period_lattice_vector t from map_nsmul (period_lattice_hom g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem exists_period_coordinate_lift (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * extension_degree_bound g k) • P = 0) :
    ∃ l : coordinate_index_type_1 g k, Y.cover.map (period_coordinate_vector_1 l) = P := by
  have M₀ := extension_degree_bound_ne_zero (g := g) k₀
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := exists_laurent_congruence (m := 16 * k * extension_degree_bound g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show integer_series_to_laurent (0 : coordinate_index_type_1 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (scaled_lattice_embedding_bound k₀ hq (x := x) (t := -t) (by
    rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end EquivariantAnalyticCover

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

open CategoryTheory in
private theorem realization_map_equivariant {K : faltings_data} (A : AbelianVariety_2 K) (e : base_field →+* ℂ) :
    ∃ φ : fixing_subgroup (e '' K) →* Module.End ℤ (integral_realization_type A (e.comp (algebraMap K base_field))),
      ∀ σ P, (φ σ P).point_morphism = spec_map (σ.1 : ℂ →+* ℂ) ≫ P.point_morphism :=
  ⟨{ toFun σ :=
    (integral_realization_type.map_abelian_variety_points A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z =>
    σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => variety_base_change.ext (A := dedekind_domain_field_condition_2.proper_model A) (by
       change spec_map_2 (RingHom.id ℂ) ≫ P.point_morphism = _
       simp [spec_map_2]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => variety_base_change.ext (A := dedekind_domain_field_condition_2.proper_model A) (by
       change spec_map_2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.point_morphism =
         spec_map_2 (σ.1 : ℂ →+* ℂ) ≫ spec_map_2 (τ.1 : ℂ →+* ℂ) ≫ P.point_morphism
       simp [spec_map_2]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem bounded_parameters_preserve_projective_orbit (K : faltings_data) [NumberField K] {e : base_field →+* ℂ}
    {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : NonvanishingHolomorphicLift e Λ f) (der_100 : ∀ σ : fixing_subgroup
      (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AbelianVariety_2 K) (F : Com_100 A e g) (c : AffineRatioCover A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, is_etale_polynomial_presentation e y (f z) → ∃ P,
        integral_realization_type.map_abelian_variety_points A e rfl P = F.exp (T z)) ∧
        (∀ (P : faltings_model_data A) y z, integral_realization_type.map_abelian_variety_points A e rfl P = F.exp (T z) →
          (c.represents_in_ratio_cover P.point_morphism y ↔ is_etale_polynomial_presentation e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z',
          (F.exp (T z')).point_morphism = spec_map σ ≫ (F.exp (T z)).point_morphism →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.exists_surjective_chart_isomorphism K fun σ hσ => by
    let τ : fixing_subgroup (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_quotient_hom_of_conjugate tor (der_100 τ).2 (fun w => ?_) (der_100 τ).1
    obtain ⟨z, a, q⟩ := (der_100 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (projective_scalar_ne_zero_2 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : faltings_bound ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.variety_complexity_eq_finrank tor).trans (by simp)
  obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_of_abelian_exp tor (w := F.exp) ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.projective_point_algebraic_iff z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).represents_iff_exists_unit_smul.1 (AffineCoordinateCover.has_point_coordinates.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      AffineCoordinateCover.has_point_coordinates.ten_variable_degree_induction c (algebraMap K base_field) e (P := (u z).point_morphism_1)
      ((hu.co z).represents_iff_exists_unit_smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      base_change_points_apply B e ((variety_base_change.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := AffineCoordinateCover.has_point_coordinates.map c σ (hu.co z)
    obtain ⟨a, ha⟩ :=
      (hu.co z').represents_iff_exists_unit_smul.1 (show c.has_point_coordinates (u z').point_morphism _ from (congrArg
      (c.has_point_coordinates · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem The_100.theta_value_entry_nonvanishing.exists_larger_reduced_system {K : faltings_data} [NumberField K] {g k m n q R : ℕ}
    {c : The_100 g k m} {ζ : base_field}
    (v : c.theta_value_entry_nonvanishing K n) (exists_integral_tuple_of_valuation_bound : c.InvariantPairApproximation ζ q R) {e : base_field →+* ℂ}
      (he : e ζ = complex_phase (1 / (extension_degree_bound g k : ℂ) ^ 2)) :
    ∃ (A : AbelianVariety_2 K) (F : Com_100 A e g) (Y : EquivariantAnalyticCover g q m _ _),
      c.Isw_100 A ∧ F.TranslationInvariantForms Y ∧ Y.theta_table_compatible e c := by
  have k₀ := v.ne_zero
  have M₀ : extension_degree_bound g k ≠ 0 := by
    unfold extension_degree_bound polynomial_level_bound
    positivity
  obtain ⟨Ω, κ, h_mem_2487, infinite_place_bounds_1, table⟩ :=
    exists_integral_tuple_of_valuation_bound.table.exists_lattice_matrix_basis M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * extension_degree_bound g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : torsion_card_le_degree_pow (extension_degree_bound g k)
    (integer_series_to_laurent (0 : paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k))) = 0 :=
    (congrArg _ period_lattice_vector_zero).trans (smul_zero _)
  have hy (b) : NumberFieldEmbeddings_1.theta_coefficient 8 Ω b = κ * e (c.theta_coefficient b) := by
    obtain ⟨b', q⟩ := exists_residue_smul (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, period_coordinate_eval_eq h_mem_2487, stable_of_integral_pairing, real_pairing_zero_right,
      zero_add, residue_vector_eq_inv_smul_period b', q,
      show period_lattice_vector ((2 * k) • integer_series_to_laurent b) = (2 * k) • period_lattice_vector
        (integer_series_to_laurent b) from map_nsmul (period_lattice_hom g) _ _, NumberFieldEmbeddings_1.theta_coefficient,
        residue_vector_eq_inv_smul_period]
    simp only [Complex.ofReal_zero, mul_zero, complex_phase_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_invariant_family h_mem_2487 k₀ (L := c.dis_101) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_generic_torsion_point infinite_place_bounds_1 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show NumberFieldEmbeddings_1.theta_coefficient 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_bounds_1]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.integral_solution_of_inverse_matrices.trans (by
      simp only [c.period_lattice_scaled_coordinates k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_integral_projective_family
  have cone := @h.torsion_relation_evaluation _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_mem_2487.exists_period_linear_equiv
  have vanishing_of_opposite_linear_forms : is_etale_polynomial_presentation e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : fixing_subgroup (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, exists_iterate_stable_prime_subset, coord, conj⟩ := bounded_parameters_preserve_projective_orbit K tor
    fun σ => ⟨vanishing_of_opposite_linear_forms.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.exists_bounded_rational_representation.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.exists_bounded_rational_representation.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective j := F.exp_parameter_spec.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans exists_integral_tuple_of_valuation_bound.dvd
  have exponent (l) : j (q • period_lattice_vector l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := exists_laurent_congruence (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show integer_series_to_laurent (0 : paired_residue_indices (Fin g) k) = 0 from rfl, zero_add, zero_add,
      natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, exists_integral_tuple_of_valuation_bound.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (period_lattice_hom g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := SeparatingFormFamily.trivial_invariant_family h_mem_2487 (left_ne_zero_of_mul (hr ▸ k₀)) j exists_theta_mem_mul_with_smul_identity (fun a ha =>
    X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.LatticeThetaFunction G ↔ X.LatticeThetaFunction G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := realization_map_equivariant A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i =>
    (theta.2 (s.isTheta i)).form_transform_self σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.integral_solution_of_inverse_matrices)
      (submodule_group_property _ _ _ _ X _ (theta.1 (SeparatingFormFamily.base_estimate_is_theta_function b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 vanishing_of_opposite_linear_forms, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ :=
      conj σ.1 (P a) (P a') ((congrArg integral_realization_type.point_morphism q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (period_vector Ω a) = _ from hb, show f (period_vector Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have filtered_piece_le_homogeneous_image (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := exists_theta_mem_mul_with_smul_identity (integral_realization_type.map_abelian_variety_points A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (filtered_piece_le_homogeneous_image y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (filtered_piece_le_homogeneous_image y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : is_etale_polynomial_presentation e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (exists_iterate_stable_prime_subset _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end NumberFieldEmbeddings_1

end
