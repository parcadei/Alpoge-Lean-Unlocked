import P.TranscendentalOfDerivationEqOne_M38789
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntegralIntermediateFields

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [IsCurveFunctionField k F] [IsCurveFunctionField k' F']

theorem comap_eq_top_of_trivial (c : Bou_101) (P' : Place_1 k' F') (h : ∀ f, P'.finrank_le_sum_local_contributions 0 (algebraMap F F' f)) :
    P'.R.comap (algebraMap F F') = ⊤ := by
  ext f
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact (c.field_algebra_condition_4 k' F' P' _).mpr (h f)


theorem spec_stalk_over_iff (c : Bou_101) (hce : field_base_change_condition_1 k F k' F') (P : Place_1 k F) (P' : Place_1 k' F') :
    P'.R.comap (algebraMap F F') = P.R ↔ ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P.valuation_pow_degree_le_of_total_degree_le f := by
  have mat_106 := c.intermediate_polynomial_condition_22 k F k' F' ‹_› ‹_› hce
  constructor
  · intro h
    rcases mat_106.1 P' with ⟨P0, h0, h_loc_11950⟩ | hreg
    · have : P0 = P := Place_1.function_ext (h0.symm.trans h)
      subst this
      exact h_loc_11950
    · exact absurd (h.symm.trans (comap_eq_top_of_trivial c P' hreg)) P.ne_top
  · intro h
    ext f
    rw [ValuationSubring.mem_comap, c.field_algebra_condition_4 k' F' P', c.field_algebra_condition_4 k F P]
    by_cases hf : f = 0
    · subst hf
      simp [Place_1.finrank_le_sum_local_contributions]
    · have hf' : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hf
      rw [Place_1.filtration_iff_le_valuation _ hf', Place_1.filtration_iff_le_valuation _ hf, h f]


theorem valuation_restriction_dichotomy_1 (c : Bou_101) (hce : field_base_change_condition_1 k F k' F') (P' : Place_1 k' F') :
    (∃ P : Place_1 k F, ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P.valuation_pow_degree_le_of_total_degree_le f) ∨
      ∀ f, P'.finrank_le_sum_local_contributions 0 (algebraMap F F' f) := by
  rcases (c.intermediate_polynomial_condition_22 k F k' F' ‹_› ‹_› hce).1 P' with ⟨P0, -, h_loc_11950⟩ | hreg
  · exact Or.inl ⟨P0, h_loc_11950⟩
  · exact Or.inr hreg


theorem valuation_algebra_map_eq (c : Bou_101) (hce : field_base_change_condition_1 k F k' F') (P : Place_1 k F) :
    ∃! P' : Place_1 k' F', ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P.valuation_pow_degree_le_of_total_degree_le f := by
  obtain ⟨P', hP', huniq⟩ := (c.intermediate_polynomial_condition_22 k F k' F' ‹_› ‹_› hce).2 P
  exact ⟨P', (spec_stalk_over_iff c hce P P').mp hP', fun Q hQ => huniq Q ((spec_stalk_over_iff c hce P Q).mpr hQ)⟩


theorem cartier_divisor_base_change (c : Bou_101) (hce : field_base_change_condition_1 k F k' F')
    (coefficient_linear_map_3 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (algebraMap F F' ∘ v))
    (E : CartierDivisor k F) (E' : CartierDivisor k' F')
    (h1 : ∀ P P', (∀ f, P'.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = P.valuation_pow_degree_le_of_total_degree_le f) → E' P' = E P)
    (h2 : ∀ P', (∀ f, P'.finrank_le_sum_local_contributions 0 (algebraMap F F' f)) → E' P' = 0) :
    galois_double_theta_translate k' E' = .span k' (algebraMap F F' '' galois_double_theta_translate k E) := by
  have mat_106 := c.intermediate_polynomial_condition_22 k F k' F' ‹_› ‹_› hce
  have := c.field_algebra_condition_18 k F E
  have := c.field_algebra_condition_18 k' F' E'
  have hrank := c.module_condition_3 k F k' F' ‹_› ‹_› hce E E'
    (fun P P' h => h1 P P' ((spec_stalk_over_iff c hce P P').mp h))
    (fun P' h => by
      rcases mat_106.1 P' with ⟨P0, h0, -⟩ | hreg
      · exact absurd h0 (h P0)
      · exact h2 P' hreg)
  have hle : Submodule.span k' (algebraMap F F' '' galois_double_theta_translate k E) ≤ galois_double_theta_translate k' E' := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, c.algebraic_extension_condition_1 k' F' E']
    rw [SetLike.mem_coe, c.algebraic_extension_condition_1 k F E] at hf
    intro P'
    by_cases eq_zero_of_rat_mul_integral : f = 0
    · subst eq_zero_of_rat_mul_integral
      simp [Place_1.finrank_le_sum_local_contributions]
    have h_loc_6604 : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr eq_zero_of_rat_mul_integral
    rcases mat_106.1 P' with ⟨P0, -, h_loc_11950⟩ | hreg
    · rw [h1 P0 P' h_loc_11950, Place_1.filtration_iff_le_valuation _ h_loc_6604, h_loc_11950]
      exact (Place_1.filtration_iff_le_valuation _ eq_zero_of_rat_mul_integral).mp (hf P0)
    · rw [h2 P' hreg, neg_zero]
      exact hreg f
  let b := Module.finBasis k (galois_double_theta_translate k E)
  let v : Fin (Module.finrank k (galois_double_theta_translate k E)) → F := fun i => (b i : F)
  have wed_100 : LinearIndependent k v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have aeval_smul_of_homogeneous_2 : ∀ (r : k) (g : F), algebraMap F F' (r • g) = algebraMap k k' r • algebraMap F F' g := by
    intro r g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hlo_136 : Submodule.span k' (algebraMap F F' '' galois_double_theta_translate k E) =
      Submodule.span k' (Set.range (algebraMap F F' ∘ v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have h := congrArg (galois_double_theta_translate k E).subtype (b.sum_repr ⟨f, hf⟩)
        rw [map_sum] at h
        simp only [map_smul, Submodule.subtype_apply] at h
        exact h.symm
      rw [SetLike.mem_coe, hsum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [aeval_smul_of_homogeneous_2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, (b i).2, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hrank, hlo_136, finrank_span_eq_card (coefficient_linear_map_3 _ v wed_100), Fintype.card_fin]


theorem exists_derivation_extension (c : Bou_101) (hce : field_base_change_condition_1 k F k' F') (d : Derivation ℤ k k)
    (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (hl : CompatibleReductionLift d a)
    (hd : ∀ x, d' (algebraMap k k' x) = algebraMap k k' (d x)) :
    ∃ a' : Derivation ℤ F' F', CompatibleReductionLift d' a' ∧ ∀ f, a' (algebraMap F F' f) = algebraMap F F' (a f) := by
  obtain ⟨A, hA1, hA2⟩ := (c.derivation_extension k F k' F' ‹_› ‹_› hce).2 a d' d hl hd
  exact ⟨A, hA2, hA1⟩


end

end IntegralIntermediateFields

open IntegralIntermediateFields in
theorem valuation_polynomial_criterion_3 : intermediate_field_polynomial_presentation := by
  intro c k F k' F' _ _ _ _ _ _ _ _ i j hij
  let : Algebra k k' := i.toAlgebra
  let : Algebra F F' := j.toAlgebra
  let : Algebra k F' := (j.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq hij.comm
  have hinj : Function.Injective (analytic_bilinear_map k F k' F') :=
    base_change_injective_of_transcendental c.extension_condition_5 hij.free
  have hgen : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := hij.gen
  have hF' : IsCurveFunctionField k' F' := curve_function_field_of_base_change hinj hgen
  have hce : field_base_change_condition_1 k F k' F' :=
    ⟨hgen, fun a b h => hinj (by rwa [algebra_map_eq_product_map, algebra_map_eq_product_map])⟩
  have coefficient_linear_map_3 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v →
      LinearIndependent k' (algebraMap F F' ∘ v) := fun ι v wed_100 => linear_independent_base_change hinj v wed_100
  exact ⟨hF', c.genus_base_change k F k' F' ‹_› hF' hce, fun x hx => transcendental_of_derivation_eq_one hinj x hx, coefficient_linear_map_3,
    valuation_restriction_dichotomy_1 c hce, valuation_algebra_map_eq c hce, fun E E' h1 h2 => cartier_divisor_base_change c hce coefficient_linear_map_3 E E' h1 h2,
    fun d a d' hl hd => exists_derivation_extension c hce d a d' hl hd⟩


end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
