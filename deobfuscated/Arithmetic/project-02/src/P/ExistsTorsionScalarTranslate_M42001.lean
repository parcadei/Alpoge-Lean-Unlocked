import P.FinitePrefixPermutation_M09193
import P.ExistsUniformTraceBound_M81896
import P.ReductionOfCanonicalHeightHypotheses_M55608

noncomputable section
namespace w_arith.SmoothCurve_1
open CategoryTheory AlgebraicGeometry IntermediateField witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor SmoothCurve_1.CyclicInvariantDivisor.EquivariantVectorCovectorFamily

namespace NumberFieldTower
variable {E : Type} [Field E] [NumberField E]

theorem exists_torsion_scalar_translate (b : WittHomogeneityHypotheses) {C : SmoothCurve_1 E} (g : C.prime_matrix_condition_of_siegel_geometry = 0) {W} (w : ValuationRingParametrization (C := C) W) (y : Fin 3 → C.FieldValuedPoint)
    (hy : Function.Injective y) : ∃ v, Transcendental E v ∧ E⟮v⟯ = ⊤ ∧
      ∀ k, (W (y k).exists_balanced_affine_rescaling).valuation (prime_power_modulus_comparison v k) < 1 := by
  obtain ⟨u, f, hu, pole, -⟩ : ∃ (u : C.field) (f : Polynomial E), E⟮u⟯ = ⊤ ∧ u ∉ localRing_1 (y 2).exists_balanced_affine_rescaling ∧ _ :=
    ((b.field_compatibility E).1 ⟨C, y 2, ∅, by simp, by simp⟩).1.1 g
  replace pole := mt (w.mem _ _).2 pole
  have ne : ∀ j k, W (y j).exists_balanced_affine_rescaling = W (y k).exists_balanced_affine_rescaling → j = k := fun j k e => hy (w.centre _ _ (w.inj e))
  have val : ∀ k ≠ 2, ∃ a, (W (y k).exists_balanced_affine_rescaling).valuation (u - algebraMap E _ a) < 1 := fun k hk => by
    have m : u ∈ W (y k).exists_balanced_affine_rescaling := by_contra fun n =>
      hk (ne _ _ (plane_interpolation_bound (adjoin_inv_eq_top_1 hu) (w.base _) (w.base _) (valuation_inv_lt_inv_iff n) (valuation_inv_lt_inv_iff pole)))
    obtain ⟨a, ha⟩ := exists_value_of_mem_local_ring (p := (y k).1) ((w.mem _ _).2 m)
    have m' := (w.mem _ _).2 (sub_mem m (w.base _ a))
    exact ⟨a, (w.weight_lt_of_boundary_bound m').2 fun h =>
      (((b.witt_integrality C.X).1 _).2.2 _ m').1 h (((b.witt_field_condition E C).2.2 (y k) u a).1 ha)⟩
  obtain ⟨α, hα⟩ := val 0 (by decide)
  obtain ⟨β, hβ⟩ := val 1 (by decide)
  have n : β - α ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    exact absurd (ne _ _ (plane_interpolation_bound (polynomial_coefficient_sub hu β) (w.base _) (w.base _) hα hβ)) (by decide)
  have n' : algebraMap E C.field (β - α) ≠ 0 := (map_ne_zero _).2 n
  obtain ⟨v, wed_100⟩ : ∃ v, v = (u - algebraMap E _ α) / algebraMap E _ (β - α) := ⟨_, rfl⟩
  have e : u = algebraMap E _ (β - α) * v + algebraMap E _ α := by
    rw [wed_100, mul_div_cancel₀ _ n', sub_add_cancel]
  have h_loc_24294 : v ∉ W (y 2).exists_balanced_affine_rescaling := fun h => pole (e ▸ add_mem (mul_mem (w.base _ _) h) (w.base _ _))
  refine ⟨v, fun h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨c, rfl⟩ := b.field_algebra_condition_3 E C v h
    exact h_loc_24294 (w.base _ _)
  · rw [eq_top_iff, ← hu, adjoin_simple_le_iff, e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E v))
      (IntermediateField.algebraMap_mem _ _)
  · fin_cases k
    · change (W (y 0).exists_balanced_affine_rescaling).valuation v < 1
      rwa [wed_100, map_div₀, constant_mem_and_eval (w.base _) n, div_one]
    · change (W (y 1).exists_balanced_affine_rescaling).valuation (v - 1) < 1
      rwa [wed_100, div_sub_one n', map_div₀, constant_mem_and_eval (w.base _) n, div_one, map_sub (algebraMap E _), sub_sub, add_sub_cancel]
    · exact valuation_inv_lt_inv_iff h_loc_24294

theorem option_equiv_marked_label {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {u : K} {v : L}
    (local_condition_of_not_dvd : Transcendental F u) (valuation_bound_weighted_family : Transcendental F v) (hu : F⟮u⟯ = ⊤) (wed_100 : F⟮v⟯ = ⊤) :
    ∃ e : K ≃ₐ[F] L, e u = v := by
  let a := ((RatFunc.algEquivOfTranscendental u local_condition_of_not_dvd).trans (equivOfEq hu)).trans topEquiv
  let c := ((RatFunc.algEquivOfTranscendental v valuation_bound_weighted_family).trans (equivOfEq wed_100)).trans topEquiv
  have ha : a RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u local_condition_of_not_dvd
  have hc : c RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v valuation_bound_weighted_family
  exact ⟨a.symm.trans c, by rw [← hc, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq a).2 ha.symm]⟩

theorem symplectic_similitude_product_transport (b : WittHomogeneityHypotheses) (c : FinitePrefixPermutation) {C C' : SmoothCurve_1 E} (g : C.prime_matrix_condition_of_siegel_geometry = 0) (g' : C'.prime_matrix_condition_of_siegel_geometry = 0)
    (y : Fin 3 → C.FieldValuedPoint) (y' : Fin 3 → C'.FieldValuedPoint) (hy : Function.Injective y) (hy' : Function.Injective y') :
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom ∧ ∀ k, (y k).1 ≫ f.hom = (y' k).1 := by
  obtain ⟨W, w⟩ := EquivariantVectorCovectorFamily.valuations_centered_on b.toValuationChainHypotheses C
  obtain ⟨W', w'⟩ := EquivariantVectorCovectorFamily.valuations_centered_on b.toValuationChainHypotheses C'
  obtain ⟨v, t, top, h⟩ := exists_torsion_scalar_translate b g w y hy
  obtain ⟨v', t', top', h'⟩ := exists_torsion_scalar_translate b g' w' y' hy'
  obtain ⟨e, rfl⟩ := option_equiv_marked_label t' t top' top
  obtain ⟨f, h₁, h₂⟩ := c E C C' e
  refine ⟨f, h₁, fun k => h₂ _ _ fun a => ?_⟩
  have eq : e (prime_power_modulus_comparison v' k) = prime_power_modulus_comparison (e v') k := by fin_cases k <;> simp [prime_power_modulus_comparison]
  have : (W (y k).exists_balanced_affine_rescaling).comap (e : C'.field →+* C.field) = W' (y' k).exists_balanced_affine_rescaling := by
    refine plane_interpolation_bound (adjoin_transformed_generator_eq_top top' k) (fun a => ?_) (w'.base _) ?_ (h' k)
    · change e (algebraMap E _ a) ∈ W _
      rw [e.commutes]
      exact w.base _ _
    · rcases eq_or_ne (prime_power_modulus_comparison v' k) 0 with z | z
      · rw [z, map_zero]
        exact one_pos
      · rw [← inv_inv (prime_power_modulus_comparison v' k)]
        refine valuation_inv_lt_inv_iff fun m => not_inv_valuation_lt_one (u := e (prime_power_modulus_comparison v' k)⁻¹) (by simpa using z) m ?_
        rw [map_inv₀ e, inv_inv, eq]
        exact h k
  rw [w.mem, w'.mem, ← this]
  rfl

theorem change (b : WittHomogeneityHypotheses) (c : FinitePrefixPermutation) {F : Type} [Field F] [NumberField F] [Algebra F E] {C₀ : SmoothCurve_1 F}
    {C : SmoothCurve_1 E} (g₀ : C₀.prime_matrix_condition_of_siegel_geometry = 0) (g : C.prime_matrix_condition_of_siegel_geometry = 0) (y₀ : Fin 3 → C₀.FieldValuedPoint) (y : Fin 3 → C.FieldValuedPoint)
    (hy₀ : Function.Injective y₀) (hy : Function.Injective y) : ∃ p : C.X ⟶ C₀.X, is_curve_cover p ∧
      p ⁻¹' (Set.range fun k => (y₀ k).exists_balanced_affine_rescaling) = Set.range fun k => (y k).exists_balanced_affine_rescaling := by
  obtain ⟨⟨C', p, hp⟩, H⟩ := b.sharp_mordell_conjecture_holds_3 F E C₀
  obtain ⟨g', e, he, -⟩ := H C' p hp
  obtain ⟨W, w⟩ := EquivariantVectorCovectorFamily.valuations_centered_on b.toValuationChainHypotheses C₀
  have is_term_eval_section : ∀ x, p (e x).exists_balanced_affine_rescaling = x.exists_balanced_affine_rescaling := fun x => (he x).ge rfl
  obtain ⟨f, h₁, h₂⟩ := symplectic_similitude_product_transport b c g (g'.trans g₀) y (e ∘ y₀) hy fun j k h =>
    hy₀ (w.centre _ _ (by rw [← is_term_eval_section, ← is_term_eval_section (y₀ k)]; exact congrArg (fun x : C'.FieldValuedPoint => p x.exists_balanced_affine_rescaling) h))
  have h₃ : ∀ k, f.hom (y k).exists_balanced_affine_rescaling = (e (y₀ k)).exists_balanced_affine_rescaling := fun k =>
    congrArg (fun q : Spec (.of E) ⟶ C'.X => q (IsLocalRing.closedPoint E)) (h₂ k)
  refine ⟨f.hom ≫ p, ?_, Set.ext fun x => exists_congr fun k => ⟨fun h => ?_, ?_⟩⟩
  · have : IsPullback f.hom C.hom C'.hom (𝟙 _) := .of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
    simpa [is_curve_cover] using this.paste_horiz hp
  · refine f.hom.isOpenEmbedding.injective ((h₃ k).trans (Eq.symm ((he (y₀ k)).le ?_)))
    exact h.symm
  · rintro rfl
    exact ((congrArg p (h₃ k)).trans (is_term_eval_section _)).symm

end NumberFieldTower

theorem dedekind_bound_of_marked_curve_family (b : WittHomogeneityHypotheses) (c : FinitePrefixPermutation) (split : spectral_sharp_mordell_condition) (exists_marked_curve_family : marked_curve_family_with_prescribed_values) : mordell_bound_hypothesis := by
  classical
  obtain ⟨Φ, s, relative_function_field_iff_valuation_patch_cover, derivation_vanishes_on_generated_field, mem_valuation_subring_of_monic, H⟩ := exists_marked_curve_family
  obtain ⟨P₀, σ₀, t, i, g₀, hi, hz, -⟩ := H 2 (by norm_num) (by norm_num)
  have g₁ := (((b.sharp_mordell_conjecture_holds_3 _ _ P₀.C).2 _ _ σ₀.change).1).trans g₀
  have key : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), ∃ w, P.C.prime_matrix_condition_of_siegel_geometry = 0 → P.residue_degree_eq_finrank_of_surjective = 3 →
      Φ.pair_weight_condition s ![1] 1 3 P w := fun F _ _ P => by
    by_cases h : P.C.prime_matrix_condition_of_siegel_geometry = 0 ∧ P.residue_degree_eq_finrank_of_surjective = 3
    swap
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨E, _, _, _, -, -, hσ⟩ := (split F P F).2
    rw [h.2] at hσ
    obtain ⟨σ⟩ := hσ
    obtain ⟨p, hp, hy⟩ := NumberFieldTower.change b c g₁ ((((b.sharp_mordell_conjecture_holds_3 _ _ P.C).2 _ _ σ.change).1).trans h.1) σ₀.y σ.y
      σ₀.injective σ.injective
    obtain ⟨u, h₁, h₂⟩ := mem_valuation_subring_of_monic ((σ.x.1 ≫ p ≫ i) (IsLocalRing.closedPoint E))
    obtain ⟨a, ha⟩ := (b.scheme_integrality_1 _ E _ _ _).1.2 ⟨_, h₁⟩
    obtain ⟨a', ha'⟩ := (b.scheme_integrality_1 _ E _ _ _).1.2 ⟨_, h₂⟩
    refine ⟨_, fun _ _ => ⟨E, _, inferInstance, _, σ, _, p ≫ i, a, a', hp.paste_horiz hi, ?_, ha, ha', rfl⟩⟩
    rw [σ.divisor, ← hy, ← σ₀.divisor, ← hz]
    rfl
  choose h hh using key
  exact ⟨h, Φ, _, _, s, ![1], 1, 0, relative_function_field_iff_valuation_patch_cover, derivation_vanishes_on_generated_field, one_pos, mem_valuation_subring_of_monic, fun F _ _ P h₁ h₂ => ⟨_, hh F P h₁ h₂, by simp⟩⟩

theorem dedekind_condition_of_model_lifting (b : ValuationChainHypotheses) (S : witt_homogeneous_certificate.ModelLiftingPrinciples) (split : spectral_sharp_mordell_condition) : mordell_bound_hypothesis :=
  dedekind_bound_of_marked_curve_family (bound_index S b) (finite_prefix_permutation (bound_index S b)) split (field_tests_of_model_lifting b S)

end w_arith.SmoothCurve_1
