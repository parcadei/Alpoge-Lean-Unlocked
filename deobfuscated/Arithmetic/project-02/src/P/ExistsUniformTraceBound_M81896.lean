import P.ExistsBoundedLocalIdealExpansion_M95793

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Polynomial IntermediateField witt_homogeneous_certificate KaehlerDifferential
namespace EquivariantVectorCovectorFamily

theorem local_ratio_and_ne_zero (r : polynomial_level_space) (Φ : SchemeFamilyOverRationals) (E : Type) [Field E] [CharZero E] (φ : Φ.DifferentialMatrixModel E) :
    adjoin E {z | ∃ f, has_rational_function_value φ.q f z} = ⊤ := by
  obtain ⟨χ, hχ⟩ := Φ.exists_siegel_combination_matrix (combine_projector_height_bounds φ.q)
  obtain ⟨t, ρ, h⟩ := (r Φ E φ χ.toFinitePadicDifferentialData).1 hχ
  rw [eq_top_iff, ← ((r Φ E φ χ.toFinitePadicDifferentialData).2 t ρ h).1.2]
  exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)

variable {F K : Type} [Field F] [Field K] {C : SmoothCurve_1 F} {C' : SmoothCurve_1 K}
  {W : C.X → ValuationSubring C.field} {W' : C'.X → ValuationSubring C'.field} (w : ValuationRingParametrization W) {u : C.field}
include w

theorem ValuationRingParametrization.bounded_frame_of_valuation_eq {c : C.X → C.field} {η : C.field} (h0 : η ≠ 0)
    (hc : ∀ z, (W z).valuation (c z) = (W z).valuation η * max 1 ((W z).valuation u)) :
    BoundedIntegralFrame c ![η * u, η] ![1] 1 := fun y => by
  have n : (W y).valuation η ≠ 0 := by simpa using h0
  have pos : 0 < max 1 ((W y).valuation u) := lt_max_of_lt_left one_pos
  have c0 : c y ≠ 0 := fun h => mul_ne_zero n pos.ne' (by rw [← hc, h, map_zero])
  have e : ∀ g, (W y).valuation ((c y)⁻¹ * (η * g)) = (W y).valuation g / max 1 ((W y).valuation u) := fun g => by
    rw [inv_mul_eq_div, map_div₀, map_mul, hc, mul_div_mul_left _ _ n]
  have e1 := e 1
  rw [mul_one, map_one] at e1
  have one : is_unit_at y ((c y)⁻¹ * c y ^ 1 * 1) := by rw [w.exists_adjoin_coeffs_of_valuation_cover]; simp [c0]
  refine ⟨(c y)⁻¹, ⟨fun i => ?_, ?_⟩, fun i => by fin_cases i; exact one.2.1, 0, one⟩
  · rw [w.mem, ← ValuationSubring.valuation_le_one_iff]
    fin_cases i
    exacts [(e u).trans_le (div_le_one_of_le₀ (le_max_right _ _) zero_le),
      e1.trans_le (div_le_one_of_le₀ (le_max_left _ _) zero_le)]
  · rcases le_total ((W y).valuation u) 1 with h | h
    · exact ⟨1, (w.exists_adjoin_coeffs_of_valuation_cover _ _).2 (e1.trans (by rw [max_eq_left h, div_one]))⟩
    · exact ⟨0, (w.exists_adjoin_coeffs_of_valuation_cover _ _).2 ((e u).trans (by rw [div_eq_one_iff_eq pos.ne', max_eq_right h]))⟩

open Classical in
theorem ValuationRingParametrization.equations (l : number_field_valuation_condition_4) (s : affine_chart_data) (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0) (h1 : u - 1 ≠ 0) {Z : Scheme.{0}}
    [IsReduced Z] (z : Z ⟶ C.X) [IsClosedImmersion z]
    (hz : ∀ x, x ∈ Set.range z ↔ ∃ k, (W x).valuation (prime_power_modulus_comparison u k) < 1) (y) :
    ∃ (U : C.X.affineOpens) (h : genericPoint C.X ∈ U.1) (a : Γ(C.X, U.1)), y ∈ U.1 ∧
      z.ker.ideal U = Ideal.span {a} ∧ ∀ x ∈ U.1, is_unit_at x ((C.X.presheaf.germ U.1 _ h a : C.X.functionField) /
        if u ∈ W x then u * (u - 1) else u⁻¹) := by
  have k : ∀ f x, analytic_sequence_condition u f (W x) → f ∈ localRing_1 x ∧ (x ∈ Set.range z → ¬ is_unit_at x f) ∧
      ∀ b ∈ localRing_1 x, (x ∈ Set.range z → ¬ is_unit_at x b) → b / f ∈ localRing_1 x := fun f x h =>
    ⟨(w.mem _ _).2 h.1, fun m => (w.weight_lt_of_boundary_bound ((w.mem _ _).2 h.1)).1 (h.2.1 ((hz x).1 m)), fun b hb H =>
      (w.mem _ _).2 (h.2.2 b ((w.mem _ _).1 hb) fun m => (w.weight_lt_of_boundary_bound hb).2 (H ((hz x).2 m)))⟩
  by_cases h : u ∈ W y
  · obtain ⟨U, g, a, m, le, e, ha⟩ := exists_local_hypersurface_presentation l s z _ (mul_ne_zero h0 h1) ⟨_, ((l C.X).1 u).1⟩ y ((w.mem _ _).2 h)
      fun x hx => k _ x (regular_chart_of_integral_parameter hu (w.base x) h0 ((w.mem _ _).1 hx))
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, ite_eq_left ((w.mem _ _).1 (le hx)), w.exists_adjoin_coeffs_of_valuation_cover, div_self (mul_ne_zero h0 h1), map_one]
  · obtain ⟨U, g, a, m, le, e, ha⟩ := exists_local_hypersurface_presentation l s z _ (inv_ne_zero h0)
      ⟨_, ((l C.X).1 u⁻¹).1.inter ((l C.X).1 (1 - u⁻¹)).2.1⟩ y
      ⟨(w.mem _ _).2 (mem_of_sub_scalar_valuation_lt_one (valuation_inv_lt_inv_iff h)), (w.exists_adjoin_coeffs_of_valuation_cover _ _).2 ((W y).valuation.map_one_sub_of_lt (valuation_inv_lt_inv_iff h))⟩
      fun x hx => k _ x (inverse_valuation_condition hu (w.base x) h0 ((w.mem _ _).1 hx.1) ((w.exists_adjoin_coeffs_of_valuation_cover _ _).1 hx.2)).1
    refine ⟨U, g, a, m, e, fun x hx => ?_⟩
    rw [ha, w.exists_adjoin_coeffs_of_valuation_cover]
    split_ifs with m'
    · exact (inverse_valuation_condition hu (w.base x) h0 ((w.mem _ _).1 (le hx).1) ((w.exists_adjoin_coeffs_of_valuation_cover _ _).1 (le hx).2)).2 m'
    · rw [div_self (inv_ne_zero h0), map_one]

theorem ValuationRingParametrization.jacobian_power_relation_specialization (hu : F⟮u⟯ = ⊤) (n : ¬ ∃ c, algebraMap F _ c = u⁻¹) :
    ∃ x : C.FieldValuedPoint, (W x.exists_balanced_affine_rescaling).valuation u < 1 := by
  have := mt (w.const _).1 n
  push Not at this
  obtain ⟨V, v, hV⟩ := this
  have e := valuation_inv_lt_inv_iff hV
  rw [inv_inv] at e
  obtain ⟨x, rfl⟩ := w.point V (exists_alg_closed_valuation_extension hu v e)
  exact ⟨x, e⟩

variable (w' : ValuationRingParametrization W') (hF : ∀ (L : Type) [Field L], Subsingleton (F →+* L)) (v : ded_100) (r : absolute_value_valuation_compatibility)
  (hu : F⟮u⟯ = ⊤) (h0 : u ≠ 0)
include w' hF v r hu h0

theorem ValuationRingParametrization.exists_torsion_scalar_translate (σ : F →+* K) (i : C'.X ⟶ C.X)
    (g : adjoin K {z | ∃ f, has_rational_function_value (L := C'.field) (generic_point_morphism C'.X ≫ i) f z} = ⊤)
    (y : Fin 3 → C'.X) (hy : ∀ k, (W (i (y k))).valuation (prime_power_modulus_comparison u k) < 1) :
    ∃ a, has_rational_function_value (L := C'.field) (generic_point_morphism C'.X ≫ i) u a ∧ K⟮a⟯ = ⊤ ∧ a ≠ 0 ∧
      ∀ k, (W' (y k)).valuation (prime_power_modulus_comparison a k) < 1 := by
  have H : ∀ k, ∃ a, has_rational_function_value (L := C'.field) (generic_point_morphism C'.X ≫ i) (prime_power_modulus_comparison u k) a ∧ (W' (y k)).valuation a < 1 := fun k => by
    have m := (w.mem _ _).2 (mem_of_sub_scalar_valuation_lt_one (hy k))
    obtain ⟨a, h1, h2, h3, -⟩ := (r _ _ i).2 (y k) _ m
    exact ⟨a, h1, (w'.weight_lt_of_boundary_bound h2).2 (mt h3.1 ((w.weight_lt_of_boundary_bound m).1 (hy k)))⟩
  obtain ⟨a, ha, ha'⟩ := H 0
  obtain ⟨b, hb, hb'⟩ := H 1
  obtain ⟨c, hc, hc'⟩ := H 2
  have e1 : a = b + 1 := value_unique ha (by simpa [prime_power_modulus_comparison] using value_derivation_add hb value_one_1)
  have e2 : a * c = 1 := value_unique (by simpa [prime_power_modulus_comparison, h0] using theta_eq_base_mul_eval ha hc) value_one_1
  refine ⟨a, ha, ?_, left_ne_zero_of_mul_eq_one e2, fun k => ?_⟩
  · rw [eq_top_iff, ← g, adjoin_le_iff]
    rintro z ⟨f, hf⟩
    obtain ⟨p, q, n, -, e⟩ := w.exists_factor_cyclic_quotient hF v hu ha ((algebraMap K _).comp σ) hf
    exact (mem_adjoin_simple_iff K z).2 ⟨p.map σ, q.map σ, by
      rw [aeval_def, aeval_def, eval₂_map, eval₂_map, eq_div_iff n, e]⟩
  · fin_cases k
    exacts [ha', by simpa [prime_power_modulus_comparison, e1] using hb', by simpa [prime_power_modulus_comparison, eq_inv_of_mul_eq_one_right e2] using hc']

theorem ValuationRingParametrization.eq_of_coefficient_map_eq (s : ultrascale_valuation_condition) {t t' : Spec (.of K) ⟶ Spec (.of F)} {i i' : C'.X ⟶ C.X}
    (p : IsPullback i C'.hom C.hom t) (p' : IsPullback i' C'.hom C.hom t')
    (g : adjoin K {z | ∃ f, has_rational_function_value (L := C'.field) (generic_point_morphism C'.X ≫ i) f z} = ⊤)
    (g' : adjoin K {z | ∃ f, has_rational_function_value (L := C'.field) (generic_point_morphism C'.X ≫ i') f z} = ⊤)
    (y : Fin 3 → C'.FieldValuedPoint) (hy : Function.Injective y)
    (σ : Fin 3 → Fin 3) (h : ∀ j, (W (i (y j).exists_balanced_affine_rescaling)).valuation (prime_power_modulus_comparison u (σ j)) < 1)
    (h' : ∀ j, (W (i' (y j).exists_balanced_affine_rescaling)).valuation (prime_power_modulus_comparison u (σ j)) < 1) : i = i' := by
  have inj : Function.Injective σ := fun j k e => hy (Subtype.ext (p.hom_ext
    (w.ext hF v s (adjoin_transformed_generator_eq_top hu (σ j)) (w.exists_bounded_local_ideal_expansion v (p := (y j).1 ≫ i) (h j)) (w.exists_bounded_local_ideal_expansion v (p := (y k).1 ≫ i) (e ▸ h k)))
    (by rw [(y j).2, (y k).2])))
  obtain ⟨τ, hτ⟩ := (Finite.injective_iff_surjective.1 inj).hasRightInverse
  obtain ⟨a, h1, h2, -, h4⟩ := w.exists_torsion_scalar_translate w' hF v r hu h0 (Spec.preimage t).hom i g (fun k => (y (τ k)).exists_balanced_affine_rescaling)
    fun k => by simpa only [hτ k] using h (τ k)
  obtain ⟨b, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := w.exists_torsion_scalar_translate w' hF v r hu h0 (Spec.preimage t).hom i' g' (fun k => (y (τ k)).exists_balanced_affine_rescaling)
    fun k => by simpa only [hτ k] using h' (τ k)
  obtain ⟨c, hc⟩ := (w'.const _).1 (tangent_minor_cross_identity h2 mul_106 (w'.base _) (w'.base _) (h4 0) (scaled_product_le_scaled_sq 0) (h4 2) (scaled_product_le_scaled_sq 2))
  rw [eq_div_iff ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at hc
  have c1 : c = 1 := exists_uniform_weight_relation (u := a) (w'.base (y (τ 1)).exists_balanced_affine_rescaling) (by
    rw [← hc, ← mul_sub_one, map_mul]
    exact (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 (w'.base _ c))).trans_lt (scaled_product_le_scaled_sq 1))
      (by simpa [prime_power_modulus_comparison] using h4 1)
  obtain rfl : b = a := by simpa [c1] using hc
  have : IsDominant (generic_point_morphism C'.X) := by
    refine ⟨Dense.mono ?_ (dense_iff_closure_eq.mpr (isGenericPoint_def.1 (genericPoint_spec C'.X)))⟩
    rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  have e : t = t' := by
    rw [← Spec.map_preimage t, ← Spec.map_preimage t', CommRingCat.hom_ext ((hF K).elim (Spec.preimage t).hom _)]
  exact ext_of_isDominant_of_isSeparated C.hom (by rw [p.w, p'.w, e]) _ (w.ext hF v s hu h1 shifted_commutator_sandwich_eq_zero)

omit w' in
theorem ValuationRingParametrization.derivation_vanishes_on_generated_field [CharZero F] (b : ValuationChainHypotheses) (s : ultrascale_valuation_condition) (g : ∀ [CharZero K] t (i : C'.X ⟶ C.X),
    IsPullback i C'.hom C.hom t → adjoin K {z | ∃ f, has_rational_function_value (L := C'.field) (generic_point_morphism C'.X ≫ i) f z} = ⊤)
    (x : C'.FieldValuedPoint) (y : Fin 3 → C'.FieldValuedPoint) (hy : Function.Injective y) (T : Set C.X)
    (hT : ∀ x, x ∈ T ↔ ∃ k, (W x).valuation (prime_power_modulus_comparison u k) < 1) : {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
      IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, i (y j).exists_balanced_affine_rescaling ∈ T}.Finite := by
  refine (Set.finite_iUnion (f := fun σ : Fin 3 → Fin 3 => {q : Spec (.of K) ⟶ C.X | ∃ i : C'.X ⟶ C.X,
    IsPullback i C'.hom C.hom (q ≫ C.hom) ∧ x.1 ≫ i = q ∧ ∀ j, (W (i (y j).exists_balanced_affine_rescaling)).valuation (prime_power_modulus_comparison u (σ j)) < 1})
    fun σ => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨i, p, rfl, h⟩ _ ⟨i', p', rfl, h'⟩
    let τ : F →+* K := (Spec.preimage ((x.1 ≫ i) ≫ C.hom)).hom
    have : CharZero K := charZero_of_injective_ringHom τ.injective
    obtain ⟨W', w'⟩ := valuations_centered_on b C'
    rw [w.eq_of_coefficient_map_eq w' hF v r hu h0 s p p' (g _ i p) (g _ i' p') y hy σ h h']
  · rintro q ⟨i, p, e, h⟩
    choose σ hσ using fun j => (hT _).1 (h j)
    exact Set.mem_iUnion.2 ⟨σ, i, p, e, hσ⟩

omit w' v r hF h0 in
theorem ValuationRingParametrization.poi_100 {x₀ : C.FieldValuedPoint} (pole : u ∉ W x₀.exists_balanced_affine_rescaling) : u ≠ 0 ∧ u - 1 ≠ 0 ∧
    (∀ a, ∃ x : C.FieldValuedPoint, (W x.exists_balanced_affine_rescaling).valuation (u - algebraMap F C.field a) < 1) ∧ ∃ y : Fin 3 → C.FieldValuedPoint,
      Function.Injective y ∧ ∀ x, x ∈ Set.range (fun j => (y j).exists_balanced_affine_rescaling) ↔ ∃ k, (W x).valuation (prime_power_modulus_comparison u k) < 1 := by
  have h0 : u ≠ 0 := fun h => pole (by rw [h]; exact zero_mem _)
  have pt : ∀ a, ∃ x : C.FieldValuedPoint, (W x.exists_balanced_affine_rescaling).valuation (u - algebraMap F C.field a) < 1 := fun a =>
    w.jacobian_power_relation_specialization (polynomial_coefficient_sub hu a) fun ⟨c, e⟩ => pole (by
      rw [← sub_add_cancel u (algebraMap F C.field a), ← inv_inv (u - _), ← e, ← map_inv₀, ← map_add]
      exact w.base _ _)
  have : ∀ k, ∃ x : C.FieldValuedPoint, (W x.exists_balanced_affine_rescaling).valuation (prime_power_modulus_comparison u k) < 1 := fun k => by
    fin_cases k
    exacts [by simpa [prime_power_modulus_comparison] using pt 0, by simpa [prime_power_modulus_comparison] using pt 1, ⟨x₀, valuation_inv_lt_inv_iff pole⟩]
  choose y hy using this
  exact ⟨h0, fun h => pole (by rw [sub_eq_zero.1 h]; exact one_mem _), pt, y,
    fun j k e => unique_index_of_valuation_lt_one (w.base _) h0 (hy j) (by rw [e]; exact hy k), fun x => exists_congr fun k =>
      ⟨by rintro rfl; exact hy k, fun e => w.inj (plane_interpolation_bound (adjoin_transformed_generator_eq_top hu k) (w.base _) (w.base _) (hy k) e)⟩⟩

omit w' v r hF in
open Classical in
theorem ValuationRingParametrization.log_abs_eq_neg_weight_mul_ord {x₀ : C.X} (pole : u ∉ W x₀) (h1 : u - 1 ≠ 0) {t c} (hc : ExponentialIntegrabilityBounds C t c) : ∃ η ≠ 0, ∀ x,
    (W x).valuation (c x / if u ∈ W x then u * (u - 1) else u⁻¹) = (W x).valuation η * max 1 ((W x).valuation u) := by
  have ht : D F C.field t ≠ 0 := fun h => pole ((w.mem _ _).1 (by
    have := ((hc.2 x₀).2 (u * c x₀)).1 (by rw [h, smul_zero]; exact zero_mem _)
    rwa [mul_div_cancel_right₀ _ (hc.2 _).1] at this))
  obtain ⟨τ, -, hτ⟩ := EquivariantVectorCovectorFamily.derivation_complexity_bound (W := ⊤) hu (fun _ => trivial) trivial (f := t) trivial
  exact ⟨_, inv_ne_zero (mul_ne_zero (fun h => ht (by rw [hτ, h, zero_smul])) (mul_ne_zero h0 h1)),
    fun x => differential_generator_valuation hu (w.base x) h0 h1 ht hτ (hc.2 x).1 fun s => by
      rw [← w.mem, ← (hc.2 x).2, show (W x : Set C.field) = localRing_1 x from Set.ext fun f => (w.mem x f).symm]⟩

omit w' v r hu in
theorem ValuationRingParametrization.exi_114 (l : number_field_valuation_condition_4) (complex_coordinate_components : ultrascale_arithmetic_valuation_condition) (A : Algebra F F) (y : Fin 3 → C.FieldValuedPoint) (inj : Function.Injective y)
    (hy : ∀ x, x ∈ Set.range (fun j => (y j).exists_balanced_affine_rescaling) ↔ ∃ k, (W x).valuation (prime_power_modulus_comparison u k) < 1) {η : C.field} (n : η ≠ 0)
    {a : F} (a0 : a ≠ 0) (a1 : a ≠ 1) (x : C.FieldValuedPoint) (hx : (W x.exists_balanced_affine_rescaling).valuation (u - algebraMap F C.field a) < 1) :
    ∃ (P : Pair F) (σ : P.MatrixSplittingConditions F 3) (t : _) (i : σ.C.X ⟶ C.X), P.C.prime_matrix_condition_of_siegel_geometry = C.prime_matrix_condition_of_siegel_geometry ∧ IsPullback i σ.C.hom C.hom t ∧
      i ⁻¹' Set.range (fun j => (y j).exists_balanced_affine_rescaling) = σ.p ⁻¹' P.Δ ∧ rational_functions_take_values (σ.x.1 ≫ i) ![η * u, η] ![a, 1] := by
  classical
  have D : ((Finset.univ.image fun j => (y j).exists_balanced_affine_rescaling : Finset C.X) : Set C.X) = Set.range fun j => (y j).exists_balanced_affine_rescaling := by
    simp
  have e : Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ := by
    rw [(hF F).elim (algebraMap F F) (RingHom.id F), CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨⟨C, x, Finset.univ.image fun j => (y j).exists_balanced_affine_rescaling, fun p hp => ?_, fun hp => ?_⟩,
    ⟨C, 𝟙 _, x, y, e.symm.subst (motive := IsPullback (𝟙 _) C.hom C.hom) (IsPullback.id_horiz _), rfl, inj, D⟩,
      𝟙 _, 𝟙 _, rfl, IsPullback.id_horiz _, D.symm, by simp, η⁻¹, fun i => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact (exists_alg_closed_hom_killing_prime (y j)).2
  · exact ((hy _).1 (D.le hp)).elim (transformed_valuation_not_lt_one (w.base _) h0 a0 a1 hx)
  · have m := (w.mem _ _).2 (mem_of_sub_scalar_valuation_lt_one hx)
    have e : has_rational_function_value x.1 u a := ((complex_coordinate_components F C).2.2 x u a).2 (not_not.1 (mt (((l C.X).1 _).2.2 _ m).2 ((w.weight_lt_of_boundary_bound m).1 hx)))
    fin_cases i
    · change has_rational_function_value (x.1 ≫ 𝟙 _) (η⁻¹ * (η * u)) a
      rwa [Category.comp_id, inv_mul_cancel_left₀ n]
    · change has_rational_function_value (x.1 ≫ 𝟙 _) (η⁻¹ * η) 1
      rw [inv_mul_cancel₀ n]
      exact value_one_1

omit w w' v r hu h0 in
theorem exists_marked_curve_family [NumberField F] (b : ValuationChainHypotheses) (S : witt_homogeneous_certificate.ModelLiftingPrinciples) (A : Algebra F F) (β : Spec (.of F) ⟶ Spec (.of ℚ))
    [IsProper β] : ∃ (Φ : EtaleMarkedSchemeFamily) (s : Fin 2 → Φ.X.functionField), relative_function_field_condition Φ.π Φ.log_abs_eq_neg_weight_mul_ord ∧ Φ.relative_scheme_condition_1 3 ∧
      BoundedIntegralFrame Φ.log_abs_eq_neg_weight_mul_ord s ![1] 1 ∧ ∀ a : F, a ≠ 0 → a ≠ 1 → ∃ (P : Pair F) (σ : P.MatrixSplittingConditions F 3) (t : _)
        (i : σ.C.X ⟶ Φ.X), P.C.prime_matrix_condition_of_siegel_geometry = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
          rational_functions_take_values (σ.x.1 ≫ i) s ![a, 1] := by
  have l := S.compatibility_condition_1 b
  have s := S.analytic_differential_data_4 b
  have v := S.auxiliary_bound_2 b l
  have r := S.place_bound_5 b l v
  have complex_coordinate_components := S.initial_condition_4 b l v
  obtain ⟨P, u, hP⟩ := (b.field_compatibility F).2 1 monic_one (Polynomial.separable_one (R := F))
  have symmetric_shear_conjugation := ((b.field_compatibility F).1 P).1.2 ⟨u, _, hP⟩
  obtain ⟨W, w⟩ := valuations_centered_on b P.C
  have pole := mt (w.mem _ _).2 hP.2.1
  obtain ⟨h0, h1, pt, y, inj, hy⟩ := w.poi_100 hP.1 pole
  obtain ⟨Z, z, _, _, _, hz⟩ := w.exists_etale_principal_quotient y inj
  obtain ⟨t, c, hc, ne, ch⟩ := S.initial_condition_10 b (S.comparison_condition_4 b (S.structural_condition_5 b)) l F P.C
  obtain ⟨η, n, eta_100⟩ := w.log_abs_eq_neg_weight_mul_ord hP.1 h0 pole h1 hc
  have : GeometricallyConnected P.C.hom := ⟨fun _ _ _ _ _ _ h =>
    have := GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ h
    inferInstance⟩
  have hz' := hy
  rw [← hz] at hz'
  let Ψ : SchemeFamilyOverRationals := ⟨P.C.X, _, P.C.hom, β, _, ne, c, ch⟩
  let Φ : EtaleMarkedSchemeFamily := ⟨Ψ, Z, z, _, w.equations l b.sections' hP.1 h0 h1 z hz'⟩
  refine ⟨Φ, ![η * u, η], ?_, fun K _ C' x y' hy' _ => ?_, ?_, fun a a0 a1 => ?_⟩
  · exact w.relative_function_field_iff_valuation_patch_cover hP.1 n eta_100
  · exact w.derivation_vanishes_on_generated_field hF v r hP.1 h0 b s (fun t i p => local_ratio_and_ne_zero (S.closure_condition_1 b l v s r complex_coordinate_components) Ψ K ⟨C', t, i, p⟩) x y' hy' _
      hz'
  · exact w.bounded_frame_of_valuation_eq n eta_100
  · obtain ⟨x, hx⟩ := pt a
    have := w.exi_114 hF h0 l complex_coordinate_components A y inj hy n a0 a1 x hx
    rw [symmetric_shear_conjugation, ← hz] at this
    exact this

end EquivariantVectorCovectorFamily

theorem field_tests_of_model_lifting (b : ValuationChainHypotheses) (S : witt_homogeneous_certificate.ModelLiftingPrinciples) : marked_curve_family_with_prescribed_values :=
  EquivariantVectorCovectorFamily.exists_marked_curve_family (fun _ _ => inferInstance) b S _ (𝟙 _)

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
