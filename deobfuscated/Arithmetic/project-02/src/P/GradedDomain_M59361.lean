import P.ThetaDivisionTower_M25784
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialAtlas
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

abbrev GradedDomain (Γ : AnalyticLocalSection) : AnalyticLocalSection := Γ.linear_differential_operator_identity.exists_exponential_counting_parameters fun _ => B

def graded_domain_projection (Γ : AnalyticLocalSection) : Hom (GradedDomain Γ) Γ := (Hom.family_projection Γ.linear_differential_operator_identity _).trans (Hom.period_uniformization_nat_cast Γ)

abbrev local_section_transform_2 (Γ : AnalyticLocalSection) : AnalyticLocalSection := (GradedDomain Γ).exists_exponential_counting_parameters fun _ => Bool × B

def local_section_morphism (Γ : AnalyticLocalSection) : Hom (local_section_transform_2 Γ) Γ := (Hom.family_projection (GradedDomain Γ) _).trans (graded_domain_projection Γ)

theorem generator_polynomial_zero (y : ℕ × ℕ → ℂ) : cont_diff_and_polynomial_of_linear_generators 0 y = MvPolynomial.C (y (0, 0)) := by simp [cont_diff_and_polynomial_of_linear_generators]

theorem div_add_div_eq_iff {K : Type} [Field K] {a b c d t : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = t ↔ (a * d + c * b) / (b * d) = t := by
  rw [div_add_div _ _ hb hd, mul_comm b c]

theorem exists_common_denominator_representation (hR : SubmoduleLimitModel) (hP : BivariateEncodingLaws) {C0 : ComplexFieldWithCoordinates} {n : ℕ} (hn : C0.PolynomialGrowthFiltration n) {f g : C0.K} {D : ℕ}
    (hf : frobenius_filtration_independence_bound ℂ f + (n + 1) ^ 2 ≤ D) (hg : frobenius_filtration_independence_bound ℂ g + (n + 1) ^ 2 ≤ D) :
    ∃ v : Bool × B → ℂ, f = C0.bounded_aeval_of_common_denominator D (fun w => v (true, w)) ∧ g = C0.bounded_aeval_of_common_denominator D (fun w => v (false, w)) ∧
      aeval C0.z (cont_diff_and_polynomial_of_linear_generators D fun m => v (true, false, m)) ≠ 0 ∧ aeval C0.z (cont_diff_and_polynomial_of_linear_generators D fun m => v (false, false, m)) ≠ 0 := by
  obtain ⟨v1, e1, map_zeta_ratio_inv_action⟩ := exists_nonvanishing_limit_vector hR hP _ _ hn _ _ hf
  obtain ⟨v2, e2, determinant_product_equations_of_fintype⟩ := exists_nonvanishing_limit_vector hR hP _ _ hn _ _ hg
  exact ⟨fun q => cond q.1 (v1 q.2) (v2 q.2), e1, e2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩

def period_pairing_sequence (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem period_pairing_eval_eq_coordinate (C0 : ComplexFieldWithCoordinates) (i : Fin 2) :
    C0.bounded_aeval_of_common_denominator 1 (fun q => if q = (true, period_pairing_sequence i) ∨ q = (false, 0, 0) then 1 else 0) = C0.z i := by
  fin_cases i <;> simp [ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, cont_diff_and_polynomial_of_linear_generators, Finset.sum_product, Finset.sum_range_succ, period_pairing_sequence]

section
variable (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (h_loc_13041 : intermediate_field_polynomial_condition_8) (hP : BivariateEncodingLaws) (hR : SubmoduleLimitModel)
variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
include hD hT hP hR

theorem compatible_section_base_change (hC : TranscendentalParameter Γ C) {D : Γ.P → ℕ} (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) {y : ∀ π, Γ.X π → B → ℂ} (hy : parameterized_family_condition Γ (fun _ => B) y) :
    compatible_field_section Γ C fun π x => (C π x).bounded_aeval_of_common_denominator (D π) (y π x) := by
  obtain ⟨n, first_factor_relation_of_product, hn⟩ := hC.1
  exact ⟨⟨fun π => 4 * D π * n π, ((SublatticeShiftAndTailConditions.const 4).mul packing_degree_bound_1).mul first_factor_relation_of_product, fun π x => (hR _ _ (hn π x)).1 _ _⟩,
    bivariate_family_comparison hD hT hP (hC.pull (graded_domain_projection Γ)) (packing_degree_bound_1.comp (graded_domain_projection Γ).inertia_action_of_finite_order) (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id') (parameterized_family_condition.pull hy (graded_domain_projection Γ))
      (hD.var _)⟩

theorem absolute_value_extension_estimate (hC : TranscendentalParameter Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) (hψ : compatible_field_section Γ C ψ) :
    ∃ D : Γ.P → ℕ, SublatticeShiftAndTailConditions D ∧ (∀ π x, frobenius_filtration_independence_bound ℂ (φ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π) ∧
      ∀ π x, frobenius_filtration_independence_bound ℂ (ψ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π := by
  obtain ⟨first_factor_relation_of_product, -⟩ := hC.1.choose_spec
  obtain ⟨e, cartan_sum_bracket_generators, he⟩ := hφ.1
  obtain ⟨e', h_arg_4398, lie_bracket_eq_zero_of_ne⟩ := hψ.1
  exact ⟨_, (cartan_sum_bracket_generators.add h_arg_4398).add ((first_factor_relation_of_product.add (SublatticeShiftAndTailConditions.const 1)).pow (SublatticeShiftAndTailConditions.const 2)),
    fun π x => Nat.add_le_add_right (Nat.le_add_right_of_le (he π x)) _,
    fun π x => Nat.add_le_add_right ((lie_bracket_eq_zero_of_ne π x).trans (Nat.le_add_left _ _)) _⟩

theorem matrix_abs_value_section_eq (hC : TranscendentalParameter Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : compatible_field_section Γ C φ) (hψ : compatible_field_section Γ C ψ) :
    matrix_abs_value Γ fun π x => φ π x = ψ π x := by
  obtain ⟨D, packing_degree_bound_1, h_loc_4093, -⟩ := absolute_value_extension_estimate hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  have h_loc_937 := packing_degree_bound_1.comp (Hom.family_projection Γ fun _ => B).inertia_action_of_finite_order
  refine matrix_abs_value.congr (matrix_bound_exists hD (R := fun π x v => φ π x = (C π x).bounded_aeval_of_common_denominator (D π) v ∧ ψ π x = (C π x).bounded_aeval_of_common_denominator (D π) v)
    (hD.and (matrix_predicate_of_family hD (hφ.pull (Hom.family_projection Γ _)) h_loc_937 (hD.var _))
      (matrix_predicate_of_family hD (hψ.pull (Hom.family_projection Γ _)) h_loc_937 (hD.var _)))) fun π x => ⟨fun h => ?_, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  obtain ⟨v, wed_100⟩ := (hR _ _ (hn π x)).2 _ _ (h_loc_4093 π x)
  exact ⟨v, wed_100, h ▸ wed_100⟩

theorem compatible_field_section_algebra_map (hC : TranscendentalParameter Γ C) {a : ∀ π, Γ.X π → ℂ} (ha : scalar_family_condition Γ a) :
    compatible_field_section Γ C fun π x => algebraMap ℂ _ (a π x) := by
  have hy : parameterized_family_condition Γ (fun _ => B) fun π x q => if q = (true, 0, 0) then a π x else if q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.exists_common_coordinate_indexing fun _ => B) fun p => p.2 = (true, 0, 0)) (scalar_family_condition.pull ha (Hom.reindex_projection Γ _))
      (hT.ite (hD.pure (Γ := Γ.exists_common_coordinate_indexing fun _ => B) fun p => p.2 = (false, 0, 0)) hT.one hT.zero)
  exact compatible_field_section.congr (compatible_section_base_change hD hT hP hR hC (SublatticeShiftAndTailConditions.const 0) hy) fun π x => by simp [ComplexFieldWithCoordinates.bounded_aeval_of_common_denominator, generator_polynomial_zero]

theorem compatible_field_section_coordinate (hC : TranscendentalParameter Γ C) (j : Γ.P → Fin 2) : compatible_field_section Γ C fun π x => (C π x).z (j π) := by
  have hy : parameterized_family_condition Γ (fun _ => B) fun π _ q => if q = (true, period_pairing_sequence (j π)) ∨ q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.exists_common_coordinate_indexing fun _ => B) fun p => p.2 = (true, period_pairing_sequence (j p.1)) ∨ p.2 = (false, 0, 0)) hT.one hT.zero
  exact compatible_field_section.congr (compatible_section_base_change hD hT hP hR hC (SublatticeShiftAndTailConditions.const 1) hy) fun π x => (period_pairing_eval_eq_coordinate (C π x) (j π)).symm

end
end PolynomialAtlas
end w_arith.EffectiveForm_1

