import P.ExistsCommonHomogeneousDenominator_M02339
import P.IdealBoundOfProjectiveGenerators_M03505
import P.ExceptionalPlaceBound_M18744
import P.AdjoinGeneratorComparison_M86175
import P.UniformMordellBound_M06154
import P.SlopeComparisonHypotheses_M58392

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.Field PolynomialLinearAlgebra_1.is_local_equation_pair Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F] (T : GeometricAuxiliaryHypotheses) (U : WeightedLevelHypotheses) {g n r : ℕ} {ε a b B : ℝ}

abbrev finite_place_sum_bound (S : Finset (FinitePlace F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.map FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem exceptional_prime_height_bounds (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ S', finite_place_sum_bound S' = S :=
  FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S

theorem dist_term_neg_sq (S : Finset (FinitePlace F)) : bound (finite_place_sum_bound S) (1 + ε) (1 + ε) B =
    (1 + ε) * (finite_place_set_weight (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B := by
  rw [bound, ← sum_log_norm_maximal_ideals, mul_add (1 + ε)]

include T

theorem forall_places_iff_forall_abs {p : ValuationSubring F → Prop} {q : FinitePlace F → Prop} (S : Finset (FinitePlace F))
    (h : ∀ (w : FinitePlace F) O, (∀ c, c ∈ O ↔ w c ≤ 1) → (p O ↔ q w)) :
    (∀ l ∉ finite_place_sum_bound S, p (l.valuation F).valuationSubring) ↔ ∀ w ∉ S, q w := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (h w _ fun c => by simpa using T.valuation_subring_of_subalgebra F w.maximalIdeal c).symm

include U

theorem exists_good_reduction_off_finset {C : SmoothCurve_1 F} {x : C.FieldValuedPoint} {j : C.field →ₐ[F] F⸨X⸩} (hx : is_local_expansion x j) (pos : 0 < C.prime_matrix_condition_of_siegel_geometry)
    {S : Finset (FinitePlace F)} (good : C.uniform_mordell_bound_1 (finite_place_sum_bound S)) :
    laurent_genus_condition C.prime_matrix_condition_of_siegel_geometry (regular_away_from_pole_algebra j) ∧ ∀ w ∉ S, GoodReduction_1 C.prime_matrix_condition_of_siegel_geometry (regular_away_from_pole_algebra j) w.1 :=
  ⟨(U.field_property F ⟨C, x, ∅, by simp, by simp⟩ j hx).1,
    (forall_places_iff_forall_abs T S fun w O hO => (U.residue_field_specialization F C x w O hO).2 j pos hx).1 good⟩

theorem field_bound_of_finset_bound (pos : 0 < g) (h : sharp_mordell_bound_3 g r ε B) : mordell_bound g r ε B := by
  rintro F _ _ C x j S hr rfl hx good
  obtain ⟨S, rfl⟩ := exceptional_prime_height_bounds S
  exact dist_term_neg_sq S ▸ h F hr _ S (exists_good_reduction_off_finset T U hx pos good).1 (exists_good_reduction_off_finset T U hx pos good).2

theorem height_one_bound_of_finset_bound (pos : 0 < g) (h : genus_rank_bound g r a b B) : uniform_bound_with_two_nat_three_real_params g r a b B := by
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm
  obtain ⟨S, rfl⟩ := exceptional_prime_height_bounds S
  exact sum_log_norm_maximal_ideals S ▸ h F E hr _ S (exists_good_reduction_off_finset T U hx pos good).1 (exists_good_reduction_off_finset T U hx pos good).2 m hm

omit U in
theorem exists_coordinate_representative {C : SmoothCurve_1 F} {x : C.FieldValuedPoint} {j : C.field →ₐ[F] F⸨X⸩} (hx : is_local_expansion x j) (c : regular_away_from_pole_algebra j) :
    ∃ f, j f = c.1 := by
  obtain ⟨V, -, hV⟩ := (T.punctured_curve_sections_hold F C).2.2 x
  obtain ⟨f, -, hf⟩ := (hV j hx).le c.2
  exact ⟨f, hf⟩

theorem valuation_approximation_of_dedekind {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} (hx : is_local_expansion P.x j) {I : Ideal (regular_away_from_pole_algebra j)}
    (hI : P.regular_ideal_condition j I) : I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regular_away_from_pole_algebra j ⧸ I) = P.residue_degree_eq_finrank_of_surjective := by
  obtain ⟨-, I', hI', h⟩ := U.field_property F P j hx
  obtain rfl : I = I' := Ideal.ext fun c => (exists_coordinate_representative T hx c).elim fun f hf => (hI f c hf).trans (hI' f c hf).symm
  exact h

theorem field_bound_of_ideal_bound_1 (pos : 0 < g) (h : uniform_approximation_bound_1 g n r ε B) : uniform_height_estimate g n r ε B := by
  rintro F _ _ P j I S hr rfl rfl hx hI good
  obtain ⟨S, rfl⟩ := exceptional_prime_height_bounds S
  obtain ⟨ne, inv_product_pos_and_le_inv_mul_pow, deg⟩ := valuation_approximation_of_dedekind T U hx hI
  exact dist_term_neg_sq S ▸ h F hr _ I S (U.field_property F P j hx).1 ne inv_product_pos_and_le_inv_mul_pow deg
    ((forall_places_iff_forall_abs T S fun w O hO => (U.sharp_mordell_hypothesis_holds F P w O hO).1 j I pos hx hI).1 good)

omit T U [NumberField F] in
open CategoryTheory in
theorem valuation_lt_one_iff_mem_maximal_ideal_1 {C : SmoothCurve_1 F} {y : C.X} {f : C.field} {c : F} (h : regular_at_point y (f - algebraMap F _ c)) :
    regular_at_point y f ↔ c = 0 := by
  refine ⟨fun ⟨s, hs, e⟩ => by_contra fun ne => ?_, fun e => by simpa [e] using h⟩
  obtain ⟨t, ht, e'⟩ := h
  let κ : F →+* C.X.presheaf.stalk y :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom
  have key : algebraMap _ C.field (κ c) = algebraMap F _ c := C.X.presheaf.germ_stalkSpecializes_apply _ _ _
  have : κ c = s - t := IsFractionRing.injective _ C.field (by rw [key, map_sub, e, e', sub_sub_cancel])
  exact sub_mem hs ht (this ▸ (Ne.isUnit ne).map κ)

theorem field_family_bound_of_finset_bound (pos : 0 < g) (h : pointed_mordell_bound g n r ε B) : uniform_error_estimate g n r ε B := by
  rintro F E _ _ _ _ _ P j y χ S hr rfl hx inj hΔ val good
  obtain ⟨S, rfl⟩ := exceptional_prime_height_bounds S
  obtain ⟨has_100, I, hI, -⟩ := U.field_property F P j hx
  obtain ⟨e, he⟩ := U.values F P.C P.x j hx
  have ne (i) : y i ≠ P.x := fun e => P.off (e ▸ hΔ.ge ⟨i, rfl⟩)
  have inj' : Function.Injective χ := fun i i' hi => inj (congrArg Subtype.val
    (e.injective (((he ⟨_, ne i⟩ _).1 (val i)).symm.trans (hi.trans ((he ⟨_, ne i'⟩ _).1 (val i'))))))
  have mem (c) : c ∈ I ↔ ∀ i, χ i c = 0 := by
    obtain ⟨f, hf⟩ := exists_coordinate_representative T hx c
    simp only [hI f c hf, ← Finset.mem_coe, hΔ, Set.forall_mem_range, valuation_lt_one_iff_mem_maximal_ideal_1 (val _ f c hf)]
  exact dist_term_neg_sq S ▸ h F E hr _ χ S has_100 inj' ((forall_places_iff_forall_abs T S fun w O hO =>
    ((U.sharp_mordell_hypothesis_holds F P w O hO).1 j I pos hx hI).trans (U.curve_chart_of_generic_point F _ n _ χ I w inj' mem)).1 good)

theorem polynomial_bound_of_log_bound (exists_bihomogeneous_coordinates : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (h0 : 0 ≤ ε) (h : root_vector_height_bound n r ε B) :
    sharp_mordell_rank_bound n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P u f α S hr hu hf good
  obtain ⟨S, rfl⟩ := exceptional_prime_height_bounds S
  have sep := (((U.field_compatibility F).1 P).2 u f hu).1.map (f := algebraMap F E)
  have sub := (forall_places_iff_forall_abs T S fun w O hO => (U.sharp_mordell_hypothesis_holds F P w O hO).2 u f hu).1 good
  have le := (exists_bihomogeneous_coordinates.1 F {w | ¬ iterated_derivative_bound f w} S).2 S.finite_toSet fun w hw => by_contra fun hS => hw (sub w hS)
  refine (h F E hr f α (separable_prod_X_sub_C_iff.1 (hf ▸ sep)) hf).trans (dist_term_neg_sq S ▸ ?_)
  gcongr

theorem split_polynomial_root_estimate (h : sharp_mordell_rank_bound n r a b B) {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hr : finrank ℚ F ≤ r) {f : F[X]} {α : Fin n → E} (inj : Function.Injective α)
    (hf : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (fin : {w | ¬ iterated_derivative_bound f w}.Finite) :
    vector_height α / finrank F E ≤ a * finite_place_set_weight {w | ¬ iterated_derivative_bound f w} + b * Real.log |(NumberField.discr F : ℝ)| + B := by
  obtain ⟨P, u, hu⟩ := (U.field_compatibility F).2 f
    (monic_of_injective (algebraMap F E).injective (hf ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _))
    ((separable_map (algebraMap F E)).1 (hf ▸ separable_prod_X_sub_C_iff.2 inj))
  have := h F E P u f α _ hr hu hf
    ((forall_places_iff_forall_abs T fin.toFinset fun w O hO => (U.sharp_mordell_hypothesis_holds F P w O hO).2 u f hu).2 fun w hw => by simpa using hw)
  rwa [bound, ← sum_log_norm_maximal_ideals, Set.Finite.coe_toFinset] at this

omit T U in
theorem exists_uniform_eval_bound {c h s B₀ B₁ : ℝ} (hc : c < 1) (s0 : 0 ≤ s) (hs : s ≤ h + B₀) (le : h ≤ c * s + B₁) :
    h < (|B₀| + |B₁|) / (1 - max c 0) + 1 := by
  have p : 0 < 1 - max c 0 := sub_pos.2 (max_lt hc one_pos)
  refine (le_div_iff₀ p).2 ?_ |>.trans_lt (lt_add_one _)
  nlinarith [le_max_left c 0, le_max_right c 0, le_abs_self B₀, le_abs_self B₁, abs_nonneg B₀,
    mul_le_mul_of_nonneg_right (le_max_left c 0) s0, mul_le_mul_of_nonneg_left hs (le_max_right c 0)]

theorem discriminant_bound_of_bad_places (exists_bihomogeneous_coordinates : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (h₁ : PolynomialLinearAlgebra_1.exceptional_place_bound) (h₂ : bounded_bad_places_discriminant) : differential_exactness_dedekind_prime_condition := by
  refine fun n three c hc c' B => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨B₀, H⟩ := h₁ n three
    obtain ⟨E, _, _, f, α, inj, hf, fin, exi_138, le⟩ := H _
    have := split_polynomial_root_estimate T U h (by simp) inj hf fin
    exact exi_138.not_gt (exists_uniform_eval_bound (B₁ := B) hc (exists_bihomogeneous_coordinates.1 ℚ _ ∅).1 le (by simpa using this))
  · obtain ⟨B₀, H⟩ := h₂ n three
    obtain ⟨F, E, _, _, _, _, _, f, α, hr, inj, hf, fin, exi_138, small, le⟩ := H _
    have := split_polynomial_root_estimate T U h hr inj hf fin
    have one : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    refine exi_138.not_gt (exists_uniform_eval_bound (B₁ := |c'| * B₀ + B) hc (Real.log_nonneg one) le ?_)
    nlinarith [(exists_bihomogeneous_coordinates.1 F {w | ¬ iterated_derivative_bound f w} ∅).1, le_abs_self c', abs_nonneg c']

theorem field_bound_of_branch_indices (back : IntegralFieldExtensions_1.exists_function_field_with_good_reduction_bound) (exists_uniform_weight_relation : finite_bad_character_and_ideal_places) (h : PolynomialLinearAlgebra_1.branch_index_type) : uniform_mordell_bound := by
  refine fun F _ _ => ⟨fun g pos => ?_, fun P pos => ?_⟩
  · obtain ⟨A, -, I, has_100, -, -, ⟨ne, inv_product_pos_and_le_inv_mul_pow, deg⟩, -⟩ := h F g pos
    obtain ⟨C, x, j, rfl, hx, rfl, -⟩ := T.adjoin_generator_comparison back pos has_100
    obtain ⟨Δ, h₁, h₂, hI⟩ := U.ideal_field_property F C x j I hx ne inv_product_pos_and_le_inv_mul_pow
    exact ⟨⟨C, x, Δ, h₁, h₂⟩, rfl, (valuation_approximation_of_dedekind T U (P := ⟨C, x, Δ, h₁, h₂⟩) hx hI).2.2.symm.trans deg⟩
  · obtain ⟨j, hx⟩ := (T.punctured_curve_sections_hold F P.C).1 P.x
    obtain ⟨has_100, I, hI, ne, inv_product_pos_and_le_inv_mul_pow, -⟩ := U.field_property F P j hx
    exact ⟨_, (forall_places_iff_forall_abs T ((exists_uniform_weight_relation F _ _ pos has_100).2 I ne inv_product_pos_and_le_inv_mul_pow).toFinset fun w O hO =>
      (U.sharp_mordell_hypothesis_holds F P w O hO).1 j I pos hx hI).2 fun w hw => by simpa using hw⟩

end w_arith.SmoothCurve_1
