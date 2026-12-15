import P.GradedDomain_M59361
noncomputable section
namespace w_arith.EffectiveForm_1
namespace PolynomialAtlas
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

abbrev Inv_100 {Γ : AnalyticLocalSection} (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π) : Type 1 :=
  ULift.{1} {f : W π → (C π x).K // ∀ w, ∃ y, f w = (C π x).bounded_aeval_of_common_denominator (D π) y}

def invariant_siegel_vector_condition {Γ : AnalyticLocalSection} (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : Inv_100 C W D π x) (v : W π × B → ℂ) : Prop :=
  ∀ w, a.down.1 w = (C π x).bounded_aeval_of_common_denominator (D π) fun m => v (w, m)

theorem exists_siegel_witness {Γ : AnalyticLocalSection} (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : Inv_100 C W D π x) : ∃ v, invariant_siegel_vector_condition C W D π x a v := by
  choose y hy using a.down.2
  exact ⟨fun q => y q.1 q.2, hy⟩

abbrev family_local_section (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ) : AnalyticLocalSection :=
  Γ.ext (Inv_100 C W D) (fun π => W π × B) (invariant_siegel_vector_condition C W D) (exists_siegel_witness C W D)

abbrev extend_analytic_local_section (Γ : AnalyticLocalSection) (W : Γ.P → Type) : AnalyticLocalSection := (Γ.exists_common_coordinate_indexing W).linear_differential_operator_identity.exists_exponential_counting_parameters fun _ => B

abbrev extend_local_section_1 (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ) : AnalyticLocalSection :=
  (extend_analytic_local_section Γ W).ext (fun q x => Inv_100 C W D q.1.1 x.1) (fun q => W q.1.1 × B)
    (fun q x a v => invariant_siegel_vector_condition C W D q.1.1 x.1 a v) (fun q x a => exists_siegel_witness C W D q.1.1 x.1 a)

def analytic_section_polynomial_family (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    Hom (((family_local_section Γ C W D).exists_common_coordinate_indexing W).linear_differential_operator_identity.exists_exponential_counting_parameters fun _ => B) (extend_local_section_1 Γ C W D) :=
  ⟨fun q => q, SublatticeShiftAndTailConditions.id', fun s => ⟨(s.1.1, s.2), s.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun g => .inl (.inl g)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

def counting_parameter_extension (Γ : AnalyticLocalSection) (W : Γ.P → Type) (W' : (extend_analytic_local_section Γ W).P → Type) : Hom ((extend_analytic_local_section Γ W).exists_exponential_counting_parameters W') Γ :=
  (Hom.family_projection _ _).trans ((Hom.family_projection _ _).trans ((Hom.period_uniformization_nat_cast _).trans (Hom.reindex_projection Γ W)))

section
variable (hD : PredicateClosureAxioms) (hT : AnalyticGraphCriterion) (hP : BivariateEncodingLaws) (hR : SubmoduleLimitModel)
variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates}
include hD hT hP hR

theorem local_section_pullback_condition (hC : TranscendentalParameter Γ C) {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} (cartan_sum_bracket_generators : SublatticeShiftAndTailConditions e) (he : ∀ π x, frobenius_filtration_independence_bound ℂ (φ π x) ≤ e π)
    (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) ψ, compatible_field_section Γ' (ρ.transcendental_second_coordinate C) ψ → matrix_abs_value Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) :
    compatible_field_section Γ C φ :=
  ⟨⟨e, cartan_sum_bracket_generators, he⟩, matrix_abs_value.congr (h _ (graded_domain_projection Γ) _ (compatible_section_base_change hD hT hP hR (hC.pull (graded_domain_projection Γ)) (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id')
    (hD.var (Γ := Γ.linear_differential_operator_identity) fun _ => B))) fun _ _ => eq_comm⟩

theorem transcendental_coordinate_family_condition (hC : TranscendentalParameter Γ C) {W : Γ.P → Type} {D : Γ.P → ℕ} (packing_degree_bound_1 : SublatticeShiftAndTailConditions D) :
    coordinate_family_compatible (family_local_section Γ C W D) ((Hom.extension_to_section Γ _ _ _ _).transcendental_second_coordinate C) W fun _ x => x.2.down.1 := by
  obtain ⟨n, first_factor_relation_of_product, hn⟩ := hC.1
  refine ⟨⟨fun p => 4 * D p.1 * n p.1, (((SublatticeShiftAndTailConditions.const 4).mul packing_degree_bound_1).mul first_factor_relation_of_product).comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support SublatticeShiftAndTailConditions.id'), fun p x => ?_⟩, ?_⟩
  · show frobenius_filtration_independence_bound ℂ (x.2.down.1 p.2) ≤ 4 * D p.1 * n p.1
    obtain ⟨y, hy⟩ := x.2.down.2 p.2
    rw [hy]
    exact (hR _ _ (hn p.1 x.1)).1 _ _
  have hb : matrix_abs_value ((extend_analytic_local_section Γ W).exists_exponential_counting_parameters fun q => W q.1.1 × B) fun q x =>
      (C q.1.1 x.1.1).bounded_aeval_of_common_denominator (D q.1.1) (fun m => x.2 (q.1.2, m)) = (C q.1.1 x.1.1).bounded_aeval_of_common_denominator q.2 x.1.2 :=
    bivariate_family_comparison hD hT hP (hC.pull (counting_parameter_extension Γ W fun q => W q.1.1 × B))
      (packing_degree_bound_1.comp (counting_parameter_extension Γ W fun q => W q.1.1 × B).inertia_action_of_finite_order) (SublatticeShiftAndTailConditions.snd SublatticeShiftAndTailConditions.id')
      (parameterized_family_precomp (hD.var (Γ := extend_analytic_local_section Γ W) fun q => W q.1.1 × B) fun q m => (q.1.2, m))
      (parameterized_family_condition.pull (hD.var (Γ := (Γ.exists_common_coordinate_indexing W).linear_differential_operator_identity) fun _ => B) (Hom.family_projection (extend_analytic_local_section Γ W) _))
  have he : matrix_abs_value (extend_local_section_1 Γ C W D) fun q x => x.2.down.1 q.1.2 = (C q.1.1 x.1.1).bounded_aeval_of_common_denominator q.2 x.1.2 :=
    hD.polynomial_criterion_3 (Γ := extend_analytic_local_section Γ W) (Y := fun q x => Inv_100 C W D q.1.1 x.1) (W := fun q => W q.1.1 × B)
      (r := fun q x a v => invariant_siegel_vector_condition C W D q.1.1 x.1 a v) (h := fun q x a => exists_siegel_witness C W D q.1.1 x.1 a)
      (R := fun q x a => a.down.1 q.1.2 = (C q.1.1 x.1).bounded_aeval_of_common_denominator q.2 x.2)
      (R' := fun q x v => (C q.1.1 x.1).bounded_aeval_of_common_denominator (D q.1.1) (fun m => v (q.1.2, m)) = (C q.1.1 x.1).bounded_aeval_of_common_denominator q.2 x.2) hb
      fun q x a v wed_100 => by rw [wed_100 q.1.2]
  exact matrix_abs_value.congr (he.pull (analytic_section_polynomial_family Γ C W D)) fun _ _ => Iff.rfl

theorem exists_local_section_with_bound (hC : TranscendentalParameter Γ C) {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) (cartan_sum_bracket_generators : SublatticeShiftAndTailConditions e)
    (hb : ∀ π x f, R π x f → ∃ f', (∀ w, frobenius_filtration_independence_bound ℂ (f' w) ≤ e π) ∧ R π x f')
    (h_loc_13445 : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) f, coordinate_family_compatible Γ' (ρ.transcendental_second_coordinate C) (fun π => W (ρ.par π)) f →
      matrix_abs_value Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : matrix_abs_value Γ fun π x => ∃ f, R π x f := by
  obtain ⟨n, first_factor_relation_of_product, hn⟩ := hC.1
  obtain ⟨D, packing_degree_bound_1, h_le_3096⟩ : ∃ D : Γ.P → ℕ, SublatticeShiftAndTailConditions D ∧ ∀ π k, k ≤ e π → k + (n π + 1) ^ 2 ≤ D π :=
    ⟨_, cartan_sum_bracket_generators.add ((first_factor_relation_of_product.add (SublatticeShiftAndTailConditions.const 1)).pow (SublatticeShiftAndTailConditions.const 2)), fun π k hk => Nat.add_le_add_right hk _⟩
  have h1 : matrix_abs_value (Γ.exists_exponential_counting_parameters fun π => W π × B) fun π x => ∃ a, invariant_siegel_vector_condition C W D π x.1 a x.2 :=
    matrix_abs_value.congr (hD.pure fun _ => True) fun π x => iff_true_intro
      ⟨⟨⟨fun w => (C π x.1).bounded_aeval_of_common_denominator (D π) fun m => x.2 (w, m), fun _ => ⟨_, rfl⟩⟩⟩, fun _ => rfl⟩
  have h2 : matrix_abs_value (family_local_section Γ C W D) fun π x => R π x.1 x.2.down.1 :=
    h_loc_13445 (family_local_section Γ C W D) (Hom.extension_to_section Γ (Inv_100 C W D) (fun π => W π × B) (invariant_siegel_vector_condition C W D) (exists_siegel_witness C W D))
      (fun _ x => x.2.down.1) (transcendental_coordinate_family_condition hD hT hP hR hC packing_degree_bound_1)
  refine matrix_abs_value.congr (hD.exists_polynomial_witness_1 (Γ := Γ) (Y := Inv_100 C W D) (W := fun π => W π × B) (r := invariant_siegel_vector_condition C W D)
    (h := exists_siegel_witness C W D) (R := fun π x a => R π x a.down.1) h1 h2) fun π x =>
    ⟨fun ⟨f, hf⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨f', hf', hr⟩ := hb π x f hf
  exact ⟨⟨⟨f', fun w => (hR _ _ (hn π x)).2 _ _ (h_le_3096 π _ (hf' w))⟩⟩, hr⟩

end
end PolynomialAtlas
end w_arith.EffectiveForm_1

