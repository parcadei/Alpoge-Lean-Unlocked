import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1


namespace polynomial_congruence_of_evaluation
open PolynomialLinearAlgebra_1.Field Polynomial IntermediateField Module
open scoped LaurentSeries

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem order_algebra_map_eq_zero (j : K →ₐ[F] F⸨X⸩) (c : F) : (j (algebraMap F K c)).order = 0 := by
  rw [AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

theorem bivariate_degree_unique {g₁ g₂ : ℕ} (h₁ : rational_bivariate_degree_condition F K g₁) (h₂ : rational_bivariate_degree_condition F K g₂) : g₁ = g₂ := by
  obtain ⟨φ, hφ⟩ := h₁.1
  obtain ⟨m, hm₁, hm₂⟩ := ((h₁.2 φ hφ).2.2.and (h₂.2 φ hφ).2.2).exists
  omega

theorem transcendental_of_order_one_1 {g : ℕ} (hK : rational_bivariate_degree_condition F K g) (j : K →ₐ[F] F⸨X⸩) {u : K}
    (hu : (j u).order < 0) : Transcendental F u := by
  refine (hK.2 u ?_).1
  rintro ⟨c, rfl⟩
  rw [order_algebra_map_eq_zero] at hu
  exact lt_irrefl _ hu

theorem mem_generated_field_of_regular [PerfectField F] (hO : dedekind_global_condition_1) (hS : dedekind_local_condition_1)
    (hK : sharp_mordell_conjecture F K) (j : K →ₐ[F] F⸨X⸩) {u : K} (hut : Transcendental F u)
    (hu : (j u).order < 0) {f : K} (hf : regular_at_laurent_place j f) : f ∈ exists_seq_lift_with_algebraic_extension F u := by
  obtain ⟨hcov, hW, -⟩ := hS F K hK u hut
  refine (hO K (exists_seq_lift_with_algebraic_extension F u).toSubring hcov.1.is_dedekind_domain hcov.1.fraction).1 _ le_rfl f ?_
  intro W hW'
  have over_object : Over F W := fun c => hW' (Subalgebra.algebraMap_mem _ c)
  exact hf W over_object ⟨u, (hW W over_object).1 hW', hu⟩

theorem exists_normal_closure_valuations [PerfectField F] (b : SlopeComparisonHypotheses) (h_loc_10339 : rational_generator_simple_pole) (h_mem_1663 : IsFunctionField_1 F K)
    {g : ℕ} (hg : rational_bivariate_degree_condition F K g) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {u : K}
    (hu : F⟮u⟯ = ⊤) (ho : (j u).order < 0) : rational_bivariate_degree_condition F K 0 ∧
      ∃ e : F[X] ≃ₐ[F] regular_away_from_pole_algebra j, ∀ p, (e p : F⸨X⸩) = j (aeval u p) := by
  have ht := transcendental_of_order_one_1 hg j ho
  obtain ⟨h0, nonvanishing_on_closed_ball_of_frequently⟩ := (h_loc_10339 F K).1 u ht hu
  have hoff : regular_at_laurent_place j u := (((h_loc_10339 F K).2 j h0 hj).2 u hu ho).1
  refine ⟨h0, ?_⟩
  let a : regular_away_from_pole_algebra j := ⟨j u, Algebra.subset_adjoin ⟨u, hoff, rfl⟩⟩
  have com_102 : ∀ p, ((aeval a p : regular_away_from_pole_algebra j) : F⸨X⸩) = j (aeval u p) := fun p => by
    rw [aeval_subalgebra_coe, aeval_algHom_apply]
  have hinj : Function.Injective (aeval a : F[X] →ₐ[F] regular_away_from_pole_algebra j) := by
    intro p q hpq
    have h1 := congrArg Subtype.val hpq
    rw [com_102, com_102] at h1
    exact (transcendental_iff_injective.mp ht) (j.toRingHom.injective h1)
  have hsurj : Function.Surjective (aeval a : F[X] →ₐ[F] regular_away_from_pole_algebra j) := by
    have hle : regular_away_from_pole_algebra j ≤ (aeval (j u)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf' : f ∈ Algebra.adjoin F {u} :=
        nonvanishing_on_closed_ball_of_frequently ▸ mem_generated_field_of_regular b.dedekind_condition_7 b.valuation_submodule_condition_4 h_mem_1663.1 j ht ho hf
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
      obtain ⟨p, rfl⟩ := hf'
      exact ⟨p, aeval_algHom_apply j u p⟩
    intro c
    obtain ⟨p, hp⟩ := hle c.2
    exact ⟨p, Subtype.ext ((com_102 p).trans ((aeval_algHom_apply j u p).symm.trans hp))⟩
  exact ⟨AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun p => com_102 p⟩

end

theorem regular_polynomial_evaluation {F : Type} [Field F] [PerfectField F] (h_loc_19122 : laurent_genus_and_radical_ideal_existence) (P : Pair F)
    (j : P.C.field →ₐ[F] F⸨X⸩) (hj : is_local_expansion P.x j) (u : P.C.field)
    (e : F[X] ≃ₐ[F] regular_away_from_pole_algebra j) (he : ∀ p, (e p : F⸨X⸩) = j (aeval u p)) (f : F[X])
    (hf : ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, regular_at_point y (aeval u p)) :
    f.Separable ∧ f.natDegree = P.residue_degree_eq_finrank_of_surjective := by
  obtain ⟨-, I, hI, hI0, h_loc_1568, exists_weighted_homogeneous_monic_relation⟩ := h_loc_19122 F P j hj
  have hlo_136 : Ideal.span {f} = I.comap e := by
    ext p
    rw [Ideal.mem_span_singleton, hf, Ideal.mem_comap, hI (aeval u p) (e p) (he p).symm]
  have is_unit_of_matrix_base_change : I = (Ideal.span {f}).map e := by
    rw [hlo_136, Ideal.map_comap_of_surjective _ e.surjective]
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    apply hI0
    rw [is_unit_of_matrix_base_change, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
  have blo_104 : (Ideal.span {f}).IsRadical := hlo_136 ▸ h_loc_1568.comap e
  have h_loc_23338 : IsRadical f := fun n y hy => Ideal.mem_span_singleton.mp
    (blo_104 (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr hy⟩))
  refine ⟨PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero eq_zero_of_rat_mul_integral).mp h_loc_23338), ?_⟩
  rw [← finrank_quotient_span_eq_natDegree, ← exists_weighted_homogeneous_monic_relation]
  exact (Ideal.quotientEquivAlg _ I e is_unit_of_matrix_base_change).toLinearEquiv.finrank_eq

section
open scoped RatFunc

def valuation_power_series_to_laurent (F : Type) [Field F] : RatFunc F →ₐ[F] F⸨X⸩ where
  toRingHom := algebraMap (RatFunc F) F⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc F) F⸨X⸩ (algebraMap F (RatFunc F) c) = algebraMap F F⸨X⸩ c
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    simp

theorem valuation_power_series_to_laurent_var (F : Type) [Field F] : valuation_power_series_to_laurent F RatFunc.X = HahnSeries.single 1 1 := by
  change algebraMap (RatFunc F) F⸨X⸩ RatFunc.X = _
  exact RatFunc.coe_X

end

theorem adjoin_inv_rat_func_variable_eq_top (F : Type) [Field F] : F⟮(RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F (RatFunc.X : RatFunc F)⁻¹)

theorem adjoin_inv_variable_preimage_eq_top {F L : Type} [Field F] [Field L] [Algebra F L] (e : L ≃ₐ[F] RatFunc F) :
    F⟮e.symm (RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : e z ∈ F⟮(RatFunc.X : RatFunc F)⁻¹⟯ := (adjoin_inv_rat_func_variable_eq_top F) ▸ trivial
  have hm := (IntermediateField.mem_map (f := (e.symm : RatFunc F →ₐ[F] L)) _).mpr
    ⟨e z, hz, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  simpa using hm

end polynomial_congruence_of_evaluation

theorem polynomial_congruence_of_evaluation : field_extension_condition_37 := by
  intro b h_loc_10339 _ h_loc_19122 h_loc_24806 F _ _
  refine ⟨fun P => ?_, fun f hfm pairing_sub_left => ?_⟩
  · obtain ⟨h_mem_1663, -, hgen, -⟩ := b.words' F P.C
    obtain ⟨j, hj⟩ := (b.valuation_field_data F P.C).1 P.x
    have key : ∀ u f, P.monic_regularity_divisor_and_generator u f →
        rational_bivariate_degree_condition F P.C.field 0 ∧ f.Separable ∧ f.natDegree = P.residue_degree_eq_finrank_of_surjective := by
      rintro u f ⟨hu, h_loc_24253, -, hf⟩
      have ho : (j u).order < 0 := lt_of_not_ge fun h => h_loc_24253 ((hj.2 u).1 h)
      obtain ⟨h0, e, he⟩ := polynomial_congruence_of_evaluation.exists_normal_closure_valuations b h_loc_10339 h_mem_1663 hgen j hj.1 hu ho
      exact ⟨h0, polynomial_congruence_of_evaluation.regular_polynomial_evaluation h_loc_19122 P j hj u e he f hf⟩
    refine ⟨⟨fun hg => ?_, fun ⟨u, f, h⟩ => polynomial_congruence_of_evaluation.bivariate_degree_unique hgen (key u f h).1⟩,
      fun u f h => (key u f h).2⟩
    rw [hg] at hgen
    obtain ⟨⟨u, hu, ho⟩, -⟩ := (h_loc_10339 F P.C.field).2 j hgen hj.1
    obtain ⟨-, e, he⟩ := polynomial_congruence_of_evaluation.exists_normal_closure_valuations b h_loc_10339 h_mem_1663 hgen j hj.1 hu ho
    obtain ⟨-, I, hI, hI0, -, -⟩ := h_loc_19122 F P j hj
    let J : Ideal (Polynomial F) := I.comap e
    have h_loc_16021 : J ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      intro h
      have hm : e.symm a ∈ J := by simpa [J, Ideal.mem_comap] using haI
      rw [h, Ideal.mem_bot] at hm
      exact ha0 (by simpa using congrArg e hm)
    classical
    let g := Submodule.IsPrincipal.generator J
    have h_loc_14347 : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg0 : g ≠ 0 := fun h => h_loc_16021 (by rw [← h_loc_14347, h, Ideal.span_singleton_eq_bot.mpr rfl])
    refine ⟨u, normalize g, hu, fun h => not_le.mpr ho ((hj.2 u).2 h),
      Polynomial.monic_normalize hg0, fun p => ?_⟩
    rw [normalize_dvd_iff, ← Ideal.mem_span_singleton, h_loc_14347, Ideal.mem_comap]
    exact hI (Polynomial.aeval u p) (e p) (he p).symm
  · have h_loc_4551 : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
    obtain ⟨h0K, -⟩ := (h_loc_10339 F (RatFunc F)).1 RatFunc.X h_loc_4551 RatFunc.adjoin_X
    have h_loc_14614 : IsFunctionField_1 F (RatFunc F) := (((b.algebra_extension_condition F (RatFunc F)).1 0).mp h0K).1
    obtain ⟨C, ⟨e⟩⟩ := b.number_field_matrix F (RatFunc F) h_loc_14614
    obtain ⟨h_mem_1663, -, hgen, -⟩ := b.words' F C
    let j : C.field →ₐ[F] LaurentSeries F := (polynomial_congruence_of_evaluation.valuation_power_series_to_laurent F).comp e.toAlgHom
    have h_loc_15354 : j (e.symm RatFunc.X) = HahnSeries.single 1 1 := by
      simp [j, polynomial_congruence_of_evaluation.valuation_power_series_to_laurent_var]
    have hj1 : ∃ t, (j t).order = 1 :=
      ⟨e.symm RatFunc.X, by rw [h_loc_15354]; exact HahnSeries.order_single one_ne_zero⟩
    obtain ⟨x, hx⟩ := (b.valuation_field_data F C).2.1 j hj1
    set u : C.field := e.symm (RatFunc.X⁻¹) with h_arg_6372
    have hmul : j u * j (e.symm RatFunc.X) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one, map_one]
    have h_ne_zero_1127 : j u ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    have ho : (j u).order < 0 := by
      have h1 := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul h_ne_zero_1127 (by rw [h_loc_15354]; exact HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_one, h_loc_15354, HahnSeries.order_single one_ne_zero] at h1
      omega
    have hu : IntermediateField.adjoin F {u} = ⊤ := polynomial_congruence_of_evaluation.adjoin_inv_variable_preimage_eq_top e
    obtain ⟨-, ψ, hψ⟩ := polynomial_congruence_of_evaluation.exists_normal_closure_valuations b h_loc_10339 h_mem_1663 hgen j hj1 hu ho
    let I : Ideal (regular_away_from_pole_algebra j) := (Ideal.span {f}).comap ψ.symm
    have hrf : (Ideal.span {f}).IsRadical := fun y hy => by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
      exact Ideal.mem_span_singleton.mpr
        (pairing_sub_left.squarefree.isRadical n y (Ideal.mem_span_singleton.mp hn))
    have hI0 : I ≠ ⊥ := by
      intro h
      have hm : ψ f ∈ I := by simp [I]
      rw [h, Ideal.mem_bot, map_eq_zero_iff _ ψ.injective] at hm
      exact hfm.ne_zero hm
    obtain ⟨Δ, h, h', hΔ⟩ := h_loc_24806 F C x j I hx hI0 (hrf.comap ψ.symm)
    refine ⟨⟨C, x, Δ, h, h'⟩, u, hu, fun hx' => not_le.mpr ho ((hx.2 u).2 hx'), hfm, fun p => ?_⟩
    rw [← Ideal.mem_span_singleton, ← hΔ (Polynomial.aeval u p) (ψ p) (hψ p).symm]
    simp [I]

end w_arith.SmoothCurve_1
