import P.DifferentialMembershipIff_M30732

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal TensorProduct

structure ArithmeticLevelConditions : Prop extends NormalLevelSubgroup where
  base_field_condition_1 : valuation_size_bound
  number_field_valuation_condition_55 : valuation_sum_condition_1
  finite_submodule_condition_10 : number_field_local_criterion_1
  number_field_valuation_bound_35 : finite_place_integrality_condition_1
  lattice : submodule_fg_of_finite_dimensional_containment
  index : sta_100
  wedge : gram_form_cons_vanishing
  gauge : WeightedRingFiltration
  log_matrix_condition : prime_divisor_bound
  points : IntegralPoints_1
  number_field_condition_10 : tensor_differentials_finrank_formula
  normal_level_submodule_property : bogomolov_miyaoka_yau_condition_1

namespace logarithmic_property_of_index
section
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] {C : SmoothCurve_1 E}
  {C' : SmoothCurve_1 L} {p : C'.X ⟶ C.X} {d : Derivation E C.field C.field} {t : C.field}

theorem exists_extrema_of_bounded_zpow (k : NormalLevelSubgroup) (hp : is_curve_cover p) (ht : Transcendental E t) (hd : ∀ u, D E _ u = d u • D E _ t) :
    ∃ (_ : Algebra C.field C'.field) (_ : Algebra E C'.field) (_ : IsScalarTower E C.field C'.field)
      (_ : IsScalarTower E L C'.field) (d' : Derivation L C'.field C'.field),
      IntermediateField.adjoin L (Set.range (algebraMap C.field C'.field)) = ⊤ ∧
      (∀ a, d' (algebraMap C.field C'.field a) = algebraMap C.field C'.field (d a)) ∧
      (∀ u, D L _ u = d' u • D L _ (algebraMap C.field C'.field t)) ∧ d' (algebraMap C.field C'.field t) = 1 ∧
        Transcendental L (algebraMap C.field C'.field t) := by
  obtain ⟨i, hi1, norm_inv_two_mul_i_le_one, -⟩ := k.integral_subfield_condition E L C C' p hp
  let a1 : Algebra C.field C'.field := i.toAlgebra
  let a2 : Algebra E C'.field := ((algebraMap L C'.field).comp (algebraMap E L)).toAlgebra
  have a3 : IsScalarTower E C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have le_one_sub_inv_mul : IsScalarTower E L C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have h := ((k.algebra_condition E C.field L C'.field (k.differential_membership_iff E C).1 inferInstance norm_inv_two_mul_i_le_one).2.2 t ht).1
  obtain ⟨d', h1, h2, -⟩ := Scheme.absolute_value_bound_condition_holds_1 k.toAri_101 L C' _ h
  refine ⟨a1, a2, a3, le_one_sub_inv_mul, d', norm_inv_two_mul_i_le_one, fun a => ?_, h2, h1, h⟩
  let δ : Derivation E C.field C'.field := (d'.restrictScalars E).compAlgebraMap C.field
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  exact key.trans (by rw [show δ t = 1 from h1, Algebra.smul_def, mul_one])

theorem exists_prime_le_of_derivative_det_not_mem (k : ArithmeticLevelConditions) (hp : is_curve_cover p) {m : ℕ} (hm : 0 < m) {h : ℝ} (hV : number_field_height_condition_5 C' m (finrank E L * h)) :
    number_field_height_condition_5 C m h := by
  obtain ⟨t, ht, -⟩ := (k.differential_membership_iff E C).1.1
  obtain ⟨d, d1, d2, -⟩ := Scheme.absolute_value_bound_condition_holds_1 k.toAri_101 E C t ht
  obtain ⟨_, _, _, _, d', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := exists_extrema_of_bounded_zpow k.toNormalLevelSubgroup hp ht d2
  exact (k.base_field_condition_1 E C d t m h ht d1 d2 hm).2 (k.number_field_valuation_condition_55 E _ (k.differential_membership_iff E C).1 d t m ht d1 d2 hm L _ d' e1 e2 spe_100 h
    ((k.base_field_condition_1 L C' d' _ m _ integral_polynomial_hypothesis_of_aux_conditions finite_prime_condition_of_max_valuation_diff spe_100 hm).1 hV))

end

section
variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  {C : SmoothCurve_1 F} {C' : SmoothCurve_1 E} {C'' : SmoothCurve_1 L}

theorem spec_map_comp_assoc : spec (algebraMap E L) ≫ spec (algebraMap F E) = spec (algebraMap F L) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem comp {p : C'.X ⟶ C.X} {q : C''.X ⟶ C'.X} (hp : is_curve_cover p) (hq : is_curve_cover q) : 
    is_curve_cover (q ≫ p) := by
  have h := IsPullback.paste_horiz hq hp
  rwa [spec_map_comp_assoc] at h

theorem exists_s_integer_to_valuation_subring {p : C'.X ⟶ C.X} {r : C''.X ⟶ C.X} (hp : is_curve_cover p) (hr : is_curve_cover r) :
    ∃ q : C''.X ⟶ C'.X, is_curve_cover q :=
  ⟨_, IsPullback.of_right' (h₂₁ := spec (algebraMap E L)) (by rwa [spec_map_comp_assoc]) hp⟩

end

theorem exists_common_field_of_same_relations (F E L : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra F L] : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra E M) (_ : Algebra L M)
      (_ : Algebra F M), IsScalarTower F E M ∧ IsScalarTower F L M := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (E ⊗[F] L)
  let _ := Ideal.Quotient.field I
  let a : Algebra L (E ⊗[F] L ⧸ I) :=
    ((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
  have : Module.Finite E (E ⊗[F] L ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ E I).toLinearMap (Ideal.Quotient.mkₐ_surjective E I)
  exact ⟨E ⊗[F] L ⧸ I, inferInstance, NumberField.of_module_finite E _, inferInstance, a, inferInstance, inferInstance,
    .of_algebraMap_eq fun x => (((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).commutes x).symm⟩

theorem coordinate_derivative_of_simple_root (E : Type) [Field E] [NumberField E] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
    (i : L), i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure E) two_pos
  have : FiniteDimensional E (IntermediateField.adjoin E {i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  exact ⟨IntermediateField.adjoin E {i}, inferInstance, NumberField.of_module_finite E _, inferInstance,
    IntermediateField.AdjoinSimple.gen E i, Subtype.ext hi⟩

theorem curve_cover_derivation_estimate (k : ArithmeticLevelConditions) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {C : SmoothCurve_1 F} {C' : SmoothCurve_1 E} {p : C'.X ⟶ C.X} (hp : is_curve_cover p)
    {d : Derivation E C'.field C'.field} {t : C'.field} {m n : ℕ} {M : Submodule (𝓞 E) C'.field} {s : Fin n → C'.field}
    (ht : Transcendental E t) (d1 : d t = 1) (d2 : ∀ u, D E _ u = d u • D E _ t) (hm : 0 < m) (hA : cone_parameter_condition d)
    (hM : (M : Set C'.field) = dis_101 d m) (hs : Dua_100 d m s) (hs' : ∀ j, s j ∈ M) :
    residue_degree_eq_finrank_of_surjective C m = relative_module_height M m s t / finrank F E := by
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  refine IsLeast.csInf_eq ⟨fun L _ _ _ intermediate_field_matrix_condition_8 local_property_of_uniform_presentations hL => ?_, fun h hh => ?_⟩
  · obtain ⟨N, _, _, _, _, _, _, _⟩ := exists_common_field_of_same_relations F E L
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.sharp_mordell_conjecture_holds_3 E N C'
    obtain ⟨r, hr⟩ := exists_s_integer_to_valuation_subring hL (comp hp hq)
    obtain ⟨_, _, _, _, d', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := exists_extrema_of_bounded_zpow k.toNormalLevelSubgroup hq ht d2
    refine exists_prime_le_of_derivative_det_not_mem k hr hm ((k.base_field_condition_1 N C'' d' _ m _ integral_polynomial_hypothesis_of_aux_conditions finite_prime_condition_of_max_valuation_diff spe_100 hm).2 ?_)
    convert (k.finite_submodule_condition_10 E _ (k.differential_membership_iff E C').1 d t m ht d1 d2 hm N _ d' e1 e2 spe_100 hA M n s hM hs hs').1 using 1
    have h1 : (finrank F L : ℝ) * finrank L N = finrank F E * finrank E N := by
      exact_mod_cast (finrank_mul_finrank F L N).trans (finrank_mul_finrank F E N).symm
    rw [← mul_assoc, mul_comm (finrank L N : ℝ), h1]
    field_simp
  · obtain ⟨N, _, _, _, hi⟩ := coordinate_derivative_of_simple_root E
    let _ : Algebra F N := ((algebraMap E N).comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.sharp_mordell_conjecture_holds_3 E N C'
    obtain ⟨_, _, _, _, d', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := exists_extrema_of_bounded_zpow k.toNormalLevelSubgroup hq ht d2
    have h1 := (k.finite_submodule_condition_10 E _ (k.differential_membership_iff E C').1 d t m ht d1 d2 hm N _ d' e1 e2 spe_100 hA M n s hM hs hs').2 hi _
      ((k.base_field_condition_1 N C'' d' _ m _ integral_polynomial_hypothesis_of_aux_conditions finite_prime_condition_of_max_valuation_diff spe_100 hm).1 (hh N C'' _ (comp hp hq)))
    rw [← finrank_mul_finrank F E N, Nat.cast_mul, mul_comm (finrank F E : ℝ), mul_assoc] at h1
    exact (div_le_iff₀' pos).2 (le_of_mul_le_mul_left h1 (Nat.cast_pos.2 finrank_pos))

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurve_1 E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {m : ℕ}

theorem exists_differential_lattice_equiv (k : ArithmeticLevelConditions) (hf : IntegralProjectiveFamily C f i) (hm : 0 < m) {t : C.field} (ht : Transcendental E t) :
    ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field) (e : M ≃ₗ[𝓞 E] integral_differential_tensor_lattice C f i m), d t = 1 ∧
      (∀ u, D E _ u = d u • D E _ t) ∧ cone_parameter_condition d ∧ (M : Set C.field) = dis_101 d m ∧ M.FG ∧
      (∀ φ, EquivariantDomainMap d m φ ↔ φ ∈ Submodule.span E (M : Set C.field)) ∧ ∀ φ, (e φ).1 = φ.1 • exists_joint_modular_model E m (D E _ t) := by
  obtain ⟨d, d1, d2, -⟩ := Scheme.absolute_value_bound_condition_holds_1 k.toAri_101 E C t ht
  obtain ⟨hA, hH⟩ := k.number_field_valuation_bound_35 E C 𝒳 f i m hf hm d t ht d1 d2
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := k.lattice E _ (k.differential_membership_iff E C).1 d t m ht d1 d2 hm hA
  let g : C.field ≃ₗ[𝓞 E] ⨂[C.field]^m Ω[C.field⁄E] := (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton C.field _ (exists_joint_modular_model E m (D E _ t))) (valuation_of_absolute_value.bijective_smul_differential_pow C k.toNormalLevelSubgroup ht m)).restrictScalars _
  refine ⟨d, M, g.ofSubmodules M _ ?_, d1, d2, hA, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, fun _ => rfl⟩
  ext ω
  obtain ⟨φ, rfl⟩ := g.surjective ω
  rw [Submodule.mem_map_equiv, g.symm_apply_apply, ← SetLike.mem_coe, m1]
  exact (hH φ).symm

theorem index_eq_card_quotient_of_equiv {R V N : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    {M : Submodule R V} (e : M ≃ₗ[R] N) {n : ℕ} (s : Fin n → M) :
    index M (fun j => (s j).1) = Nat.card (N ⧸ Submodule.span R (.range fun j => e (s j))) := by
  have h : (Submodule.span R (.range fun j => (s j).1)).submoduleOf M = Submodule.span R (.range s) := by
    rw [Submodule.submoduleOf, show (fun j => (s j).1) = M.subtype ∘ s from rfl, Set.range_comp, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective M.injective_subtype]
  refine Eq.trans (b := Nat.card (M ⧸ (Submodule.span R (.range fun j => (s j).1)).submoduleOf M)) rfl ?_
  rw [h]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_span, ← Set.range_comp]; rfl)).toEquiv

theorem valuation_comparison_of_linear_forms (k : ArithmeticLevelConditions) (hf : IntegralProjectiveFamily C f i) (hm : 0 < m) {n : ℕ} {ξ : Fin n → integral_differential_tensor_lattice C f i m} {s : Fin n → C.field}
    {t : C.field} (h : IntegralDifferentialBasis C f i m ξ s t) : ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field),
      d t = 1 ∧ (∀ u, D E _ u = d u • D E _ t) ∧ cone_parameter_condition d ∧ (M : Set C.field) = dis_101 d m ∧ Dua_100 d m s ∧
      (∀ j, s j ∈ M) ∧ index M s ≠ 0 ∧ module_tuple_bound (𝓞 E) ξ = index M s ∧
        index M s = Nat.card (integral_differential_tensor_lattice C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) := by
  obtain ⟨d, M, e, d1, d2, hA, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, he⟩ := exists_differential_lattice_equiv k hf hm h.coordinate
  obtain ⟨r, rfl⟩ : ∃ r : Fin n → M, ξ = fun j => e (r j) := ⟨fun j => e.symm (ξ j), by simp⟩
  obtain rfl : s = fun j => (r j).1 := funext fun j =>
    (valuation_of_absolute_value.bijective_smul_differential_pow C k.toNormalLevelSubgroup h.coordinate m).1 ((h.eq j).symm.trans (he _))
  have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 dot_product_singleton_words
  have : Module.Finite (𝓞 E) (integral_differential_tensor_lattice C f i m) := .equiv e
  have : IsTorsionFree (𝓞 E) (integral_differential_tensor_lattice C f i m) := e.symm.injective.moduleIsTorsionFree _ (map_smul e.symm)
  have r1 : LinearIndependent (𝓞 E) r := LinearIndependent.of_comp e.toLinearMap h.independent
  have r2 : LinearIndependent E fun j => (r j).1 :=
    (LinearIndependent.iff_fractionRing (𝓞 E) E).1 (r1.map' M.subtype M.ker_subtype)
  have add_le_mul_add_div : (M : Set C.field) ⊆ Submodule.span E (.range fun j => (r j).1) := fun φ hφ => by_contra fun hn => by
    have h1 := (LinearIndependent.iff_fractionRing (𝓞 E) E).2 (linearIndependent_finCons.2 ⟨r2, hn⟩)
    have h2 : LinearIndependent (𝓞 E) (Fin.cons ⟨φ, hφ⟩ r : Fin (n + 1) → M) :=
      .of_comp M.subtype (by rwa [Fin.comp_cons])
    simpa [e.finrank_eq, h.rank] using h2.fintype_card_le_finrank
  refine ⟨d, M, d1, d2, hA, m1, ⟨r2, fun φ => (ad_cube_apply_eq_ad_apply φ).trans ⟨fun hφ => Submodule.span_le.2 add_le_mul_add_div hφ,
    fun hφ => Submodule.span_mono ?_ hφ⟩⟩, fun j => (r j).2, (k.index E _ M n _ dot_product_singleton_words r2 (fun j => (r j).2) add_le_mul_add_div).1,
    (k.wedge E _ n _ h.rank h.independent).trans (index_eq_card_quotient_of_equiv e r).symm, index_eq_card_quotient_of_equiv e r⟩
  rintro _ ⟨j, rfl⟩
  exact (r j).2

theorem algebraic_root_basis_bound (k : ArithmeticLevelConditions) (hm : 0 < m) {n : ℕ} {s : Fin n → C.field} {t : C.field} (ht : Transcendental E t)
    (σ : E →+* ℂ) (hg : InvariantBoundaryPotential m (embedding_error σ m s t)) {a : ℝ≥0} (ha : 0 < a) :
    archimedean_section_weight C a σ m s t = a ^ (n * m / 2 : ℝ) * norm_bound m (embedding_error σ m s t) := by
  rw [← (k.log_matrix_condition m n _ hm hg).2.2.1 a ha]
  simp only [archimedean_section_weight, norm_bound, k.points E C a σ m n s t _ ht]

end logarithmic_property_of_index
open logarithmic_property_of_index

theorem logarithmic_property_of_index (k : ArithmeticLevelConditions) : number_field_ideal_condition_33 := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf m n ξ s t a hm h ha
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', -, hw, -⟩ := valuation_comparison_of_linear_forms k hf hm h
  have hg := fun σ => (k.gauge E _ (k.differential_membership_iff E C').1 d t m h.coordinate d1 d2 hm σ n s).2.2 hs
  have h1 : ∀ σ, Real.log (archimedean_section_weight C' a σ m s t).toReal =
      n * m / 2 * Real.log a + Real.log (norm_bound m (embedding_error σ m s t)).toReal := fun σ => by
    have h2 := k.log_matrix_condition m n _ hm (hg σ)
    have h3 : (0 : ℝ) < a := ha
    rw [algebraic_root_basis_bound k hm h.coordinate σ (hg σ) ha, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul (Real.rpow_pos_of_pos h3 _).ne' (ENNReal.toReal_pos h2.1.ne' h2.2.1.ne).ne', Real.log_rpow h3]
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  rw [curve_cover_derivation_estimate k hp h.coordinate d1 d2 hm hA hM hs hs', differential_tensor_weight, relative_module_height, hw]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  rw [← finrank_mul_finrank ℚ F E, Nat.cast_mul]
  field_simp
  ring

theorem arithmetic_level_bound (k : ArithmeticLevelConditions) : tripotent_bogomolov_miyaoka_yau_condition := by
  intro E _ _ C 𝒳 f i m hf hm
  refine ⟨fun t ht => ?_, fun n ξ s t a h ha => ?_⟩
  · obtain ⟨d, M, e, -, -, -, -, dot_product_singleton_words, -, he⟩ := exists_differential_lattice_equiv k hf hm ht
    have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 dot_product_singleton_words
    obtain ⟨r, hr⟩ := exists_linearIndependent_of_le_finrank (R := 𝓞 E) (M := M) le_rfl
    exact ⟨_, fun j => e (r j), fun j => r j, e.finrank_eq.symm, hr.map' e.toLinearMap e.ker, ht, fun j => he _⟩
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', h0, hw, hc⟩ := valuation_comparison_of_linear_forms k hf hm h
  have hg := fun σ => k.gauge E _ (k.differential_membership_iff E C).1 d t m h.coordinate d1 d2 hm σ n s
  have a0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  refine ⟨hw ▸ h0, hw.trans hc, fun σ => ?_, fun σ c => ?_, fun coordinate_values s' t' h' => ?_⟩
  · have h1 := (hg σ).2.2 hs
    have h2 := k.log_matrix_condition m n _ hm h1
    rw [algebraic_root_basis_bound k hm h.coordinate σ h1 ha]
    refine ⟨ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 a0) ENNReal.coe_ne_top).ne' h2.1.ne',
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) h2.2.1, fun c hc => ?_⟩
    rw [k.points E C a σ m n s t _ h.coordinate]
    exact ⟨ENNReal.mul_pos a0 (h1.pos c hc).ne', ENNReal.mul_lt_top ENNReal.coe_lt_top (h1.finite c)⟩
  · rw [k.points E C a σ m n s t _ h.coordinate, (hg σ).1, k.number_field_condition_8]
  · have hp : is_curve_cover (𝟙 C.X) := by
      simpa [SmoothCurve_1.is_curve_cover] using IsPullback.id_horiz C.hom
    simpa using (logarithmic_property_of_index k E E C C _ 𝒳 f i hp hf m n coordinate_values s' t' 1 hm h' one_pos).symm.trans
      (logarithmic_property_of_index k E E C C _ 𝒳 f i hp hf m n ξ s t a hm h ha)

theorem dedekind_property_of_level (k : ArithmeticLevelConditions) : chern_number_inequality := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf hg
  rw [← ((k.sharp_mordell_conjecture_holds_3 F E C).2 C' p hp).1] at hg ⊢
  have h : ∀ m, 0 < m → finrank (𝓞 E) (integral_differential_tensor_lattice C' f i m) = finrank E (C'.tensor_differentials ∅ m) := fun m hm => by
    obtain ⟨t, ht, -⟩ := (k.differential_membership_iff E C').1.1
    obtain ⟨n, ξ, s, h⟩ := (arithmetic_level_bound k E C' 𝒳 f i m hf hm).1 t ht
    obtain ⟨d, M, d1, -, -, -, hs, -⟩ := valuation_comparison_of_linear_forms k hf hm h
    rw [h.rank, ← (valuation_of_absolute_value.span_maximal_ideal_iff C' k.toNormalLevelSubgroup ht d1 m s).2 hs.2, finrank_span_eq_card, Fintype.card_fin]
    exact hs.1.map' ((LinearMap.toSpanSingleton C'.field _ (exists_joint_modular_model E m (D E _ t))).restrictScalars E)
      (LinearMap.ker_eq_bot.2 (valuation_of_absolute_value.bijective_smul_differential_pow C' k.toNormalLevelSubgroup ht m).1)
  exact ⟨(h 1 one_pos).trans (k.number_field_condition_10 E C' hg).1, fun m hm => (h m (by omega)).trans ((k.number_field_condition_10 E C' hg).2 m hm)⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
