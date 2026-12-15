import P.FieldRangeLeOfRatiosGenerate_M86899
import P.BracketQuadraticFormLe_M91966
import P.ExistsAnalyticInverseAdd_M03796
import P.ExistsBoundedIrreducibleCover_M30588
import P.ExistsUniformAdjointResidualBound_M76371
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints_1.RecursivePolynomials
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition IndependentTriple LocalPeriodChart AuxiliaryPolynomialBounds exists_section_derivative_matrix exi_138)

def nondegenerate_matrix_conditions {p c : ℕ} (b m : ℕ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) (v : Fin c → Fin p → Fin p → ℂ) : Prop :=
  (∀ j, exists_section_derivative_matrix (u j) (v j) ≠ 0 ∧ ∀ i, LocalPeriodChart b τ (u j i) fun a => v j a i) ∧ AuxiliaryPolynomialBounds b (fun _ : Unit => (0 : ℂ)) (fun j => exi_138 (exists_section_derivative_matrix (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
def coefficientNorm_1 {ι : Type} [Fintype ι] {p c : ℕ} (E b n m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) : Prop :=
  CompatibleTorsionAction E b m τ u f ∧ bounded_family_relation n y f ∧ ∀ i, bounded_family_relation n y (τ i) ∧ ∀ j, bounded_family_relation n y (u j i)
theorem exists_coeff_norm_iff_branched_fiber {ι : Type} [Fintype ι] (E b n : ℕ) (y : ι → ℂ) :
    (∃ m ≤ b, ∃ p ≤ b, ∃ c ≤ b, ∃ (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ), coefficientNorm_1 E b n m y τ u f) ↔ BranchedFiberData E b n y :=
  ⟨fun ⟨m, _, p, _, c, _, h⟩ => ⟨m, p, c, h⟩, fun ⟨m, p, c, τ, u, f, h⟩ => ⟨m, h.1.2.2.2.1, p, h.1.2.1, c, h.1.2.2.1, τ, u, f, h⟩⟩

variable {Γ : BoundedCoefficientFamily} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {E b n m p c : Γ.α → ℕ} {f g : Γ.α → ℂ} (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup)
include K
theorem is_term_zero : IsTerm Γ fun _ => (0 : ℂ) := is_term_congr (K.homogeneous_term_weight.2.1 Γ (fun _ => 0) (bounded_polynomial_projection (0 : ℤ))) fun _ => Int.cast_zero
theorem complex_coordinate_condition_zero : complex_coordinate_condition Γ fun a (_ : ι a) => (0 : ℂ) := is_term_zero K
theorem is_term_div (hf : IsTerm Γ f) (hg : IsTerm Γ g) : IsTerm Γ fun a => f a / g a := SmoothHypersurfaces_1.EffectiveForm_1.CoordinateDifferentiation.exists_monic_division_degree_bound (SmoothHypersurfaces_1.EffectiveForm_1.arithmetic_geometry_of_subgroup K) hf hg
theorem definable_positive (h : GeometricallyPrimeLinearPresentation Γ n) : DefinableFormula Γ fun a => 0 < n a := symplectic_similitude_restriction (le K (algebraic_relation_of_cofinite_specializations 1) h) fun _ => Nat.succ_le_iff
theorem complex_coordinate_column {x : ∀ a, ι a × κ a → ℂ} (h : complex_coordinate_condition Γ x) {j : ∀ a, κ a} (hj : IsHypersurfacePresentation Γ j) : complex_coordinate_condition Γ fun a l => x a (l, j a) :=
  coordinate_condition_of_terms K (x := fun a l => x a (l, j a)) fun Δ σ μ l hl => by
    have j' := hypersurface_presentation_reindex K μ hj
    have q := hypersurface_presentation_pair K hl j'
    exact (is_term_of_hypersurface K μ h q :)
theorem complex_coordinates_some {x : ∀ a, Option (ι a) → ℂ} (h : complex_coordinate_condition Γ x) : complex_coordinate_condition Γ fun a => x a ∘ some :=
  coordinate_condition_of_terms K (x := fun a => x a ∘ some) fun Δ σ μ l hl => by
    have q := hypersurface_presentation_some K hl
    have a := is_term_of_hypersurface K μ h q
    exact a
theorem derivative_matrix_is_term (hp : GeometricallyPrimeLinearPresentation Γ p) {u : ∀ a, Fin (p a) → ℂ} (hu : complex_coordinate_condition Γ u) {x : ∀ a, Fin (p a) × Fin (p a) → ℂ} (hx : complex_coordinate_condition Γ x) : IsTerm Γ fun a => exists_section_derivative_matrix (u a) fun l i => x a (l, i) :=
  SmoothHypersurfaces_1.EffectiveForm_1.CoordinateDifferentiation.is_term_section_matrix K (SmoothHypersurfaces_1.EffectiveForm_1.arithmetic_geometry_of_subgroup K) (v := fun a l i => x a (l, i)) hp hu hx
section
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (hn : GeometricallyPrimeLinearPresentation Γ n) {y : ∀ a, ι a → ℂ} (hy : complex_coordinate_condition Γ y) {x : ∀ a, κ a → ℂ} (hx : complex_coordinate_condition Γ x)
include t t' hn hy hx
theorem dependent_add_iterate : DefinableFormula Γ fun a => ∀ w, NaturalScalarFamilyCondition (n a) (y a) (x a w) :=
  definable_forall_of_hypersurface_presentations K t' (Φ := fun a w => NaturalScalarFamilyCondition (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := lie_projection_bound_mono K μ t
    have n₁ := mul_le_small_rpow K μ hn
    have y₁ := valuation_nat_eq_one_of_comap_eq K μ hy
    have v := is_term_of_hypersurface K μ hx hw
    exact (definable_parametric_polynomial K t₁ n₁ y₁ v :)
theorem definable_forall_bounded_relation : DefinableFormula Γ fun a => ∀ w, bounded_family_relation (n a) (y a) (x a w) :=
  definable_forall_of_hypersurface_presentations K t' (Φ := fun a w => bounded_family_relation (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := lie_projection_bound_mono K μ t
    have n₁ := mul_le_small_rpow K μ hn
    have y₁ := valuation_nat_eq_one_of_comap_eq K μ hy
    have v := is_term_of_hypersurface K μ hx hw
    exact (definable_bounded_relation K t₁ n₁ y₁ v :)
end

section
variable (hb : GeometricallyPrimeLinearPresentation Γ b) (hm : GeometricallyPrimeLinearPresentation Γ m) (hp : GeometricallyPrimeLinearPresentation Γ p) (hc : GeometricallyPrimeLinearPresentation Γ c) {τ : ∀ a, Fin (p a) → ℂ} (hτ : complex_coordinate_condition Γ τ) {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} (hu : InvolutionPreservingRepresentation Γ u) (hf : IsTerm Γ f)
include hb hm hp hc hτ hu hf
theorem definable_nondegenerate_matrix {x : ∀ a, Fin (c a) → Fin (p a) × Fin (p a) → ℂ} (hx : InvolutionPreservingRepresentation Γ x) : DefinableFormula Γ fun a => nondegenerate_matrix_conditions (b a) (m a) (τ a) (u a) (f a) fun j l i => x a j (l, i) := by
  have yp := self_adjoint_of_geometrically_prime K hp
  have derivation_expansion_with_integral_remainder := self_adjoint_of_geometrically_prime K hc
  have J : complex_coordinate_condition Γ fun a j => exists_section_derivative_matrix (u a j) fun l i => x a j (l, i) :=
    coordinate_condition_of_terms K (x := fun a j => exists_section_derivative_matrix (u a j) fun l i => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := mul_le_small_rpow K μ hp
      have u₁ := coordinate_condition_of_presentation K (representation_reindex K μ hu) hj
      have x₁ := coordinate_condition_of_presentation K (representation_reindex K μ hx) hj
      exact (derivative_matrix_is_term K p₁ u₁ x₁ :)
  have a1 : DefinableFormula Γ fun a => ∀ j, (exists_section_derivative_matrix (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, LocalPeriodChart (b a) (τ a) (u a j i) fun l => x a j (l, i) :=
    definable_forall_of_hypersurface_presentations K derivation_expansion_with_integral_remainder (Φ := fun a j => (exists_section_derivative_matrix (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, LocalPeriodChart (b a) (τ a) (u a j i) fun l => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := lie_projection_bound_mono K μ yp
      have u₁ := coordinate_condition_of_presentation K (representation_reindex K μ hu) hj
      have x₁ := coordinate_condition_of_presentation K (representation_reindex K μ hx) hj
      have evr_100 := o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_of_hypersurface K μ J hj))
      have blm_100 : DefinableFormula Δ fun z => ∀ i, LocalPeriodChart (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i) :=
        definable_forall_of_hypersurface_presentations K p₁ (Φ := fun z i => LocalPeriodChart (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i)) fun Θ θ μ' i hi => by
          have M := exists_computable_bound K μ μ'
          have p₂ := lie_projection_bound_mono K M yp
          have b₂ := mul_le_small_rpow K M hb
          have τ₂ := valuation_nat_eq_one_of_comap_eq K M hτ
          have finite_index_system_data := is_term_of_hypersurface K μ' u₁ hi
          have x₂ := valuation_nat_eq_one_of_comap_eq K μ' x₁
          have x₃ := complex_coordinate_column K x₂ hi
          exact (definable_local_period_chart K p₂ b₂ τ₂ finite_index_system_data x₃ :)
      exact (ana_103 K evr_100 blm_100 :)
  have yb := cont_diff_at_smul_fderiv_apply K (self_adjoint_projection_option K yp) (self_adjoint_projection_option K (cont_diff_at_smul_fderiv_apply K yp yp))
  have B : complex_coordinate_condition Γ fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      exi_138 ((exists_section_derivative_matrix (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2 :=
    coordinate_condition_of_terms K (x := fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      exi_138 ((exists_section_derivative_matrix (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2) fun Δ σ μ q hq => by
      have d := (product_presentation_iff K).1 hq
      have p₁ := mul_le_small_rpow K μ hp
      have m₁ := mul_le_small_rpow K μ hm
      have f₁ := coordinate_field_condition_matrix K μ hf
      have τ₁ := valuation_nat_eq_one_of_comap_eq K μ hτ
      have u₁ := coordinate_condition_of_presentation K (representation_reindex K μ hu) d.1
      have j₁ := is_term_of_hypersurface K μ J d.1
      have s := is_term_div K (is_term_pow K j₁ m₁) f₁
      have w := SmoothHypersurfaces_1.EffectiveForm_1.CoordinateDifferentiation.definable_vector_combination K (SmoothHypersurfaces_1.EffectiveForm_1.arithmetic_geometry_of_subgroup K) p₁ s τ₁ u₁ (is_term_complex_one K)
      have a := is_term_apply K w d.2
      exact a
  have a2 := SmoothHypersurfaces_1.EffectiveForm_1.finite_level_of_normal_subgroup K (SmoothHypersurfaces_1.EffectiveForm_1.arithmetic_geometry_of_subgroup K) (bracket_quadratic_form_le K) Γ (fun _ => Unit) (bounded_doubled_coordinates K) (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c (fun _ _ => 0)
    (fun a j => exi_138 ((exists_section_derivative_matrix (u a j) fun l i => x a j (l, i)) ^ m a / f a) (τ a) (u a j) 1) (fun _ _ _ => 0) yb hb hc (is_term_zero K) B (is_term_zero K)
  have a := ana_103 K a1 a2
  exact a
theorem definable_torsion_action (hE : GeometricallyPrimeLinearPresentation Γ E) : DefinableFormula Γ fun a => CompatibleTorsionAction (E a) (b a) (m a) (τ a) (u a) (f a) := by
  have yp := self_adjoint_of_geometrically_prime K hp
  have derivation_expansion_with_integral_remainder := self_adjoint_of_geometrically_prime K hc
  have a1 : DefinableFormula Γ fun a => ∀ i, τ a i ≠ 0 := definable_forall_of_hypersurface_presentations K yp (Φ := fun a i => τ a i ≠ 0) fun Δ σ μ i hi => (o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_of_hypersurface K μ hτ hi)) :)
  have a2 : DefinableFormula Γ fun a => ∃ v, nondegenerate_matrix_conditions (b a) (m a) (τ a) (u a) (f a) v := by
    refine symplectic_similitude_restriction (definable_exists_3 K (self_adjoint_projection_prod K yp yp) derivation_expansion_with_integral_remainder (Φ := fun a x => nondegenerate_matrix_conditions (b a) (m a) (τ a) (u a) (f a) fun j l i => x j (l, i)) fun Δ σ μ x hx => ?_)
      fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨fun j q => v j q.1 q.2, h⟩⟩
    have b₁ := mul_le_small_rpow K μ hb
    have m₁ := mul_le_small_rpow K μ hm
    have p₁ := mul_le_small_rpow K μ hp
    have c₁ := mul_le_small_rpow K μ hc
    have τ₁ := valuation_nat_eq_one_of_comap_eq K μ hτ
    have u₁ := representation_reindex K μ hu
    have f₁ := coordinate_field_condition_matrix K μ hf
    have a := definable_nondegenerate_matrix K b₁ m₁ p₁ c₁ τ₁ u₁ f₁ hx
    exact a
  have a := ana_103 K (definable_positive K hp) (ana_103 K (le K hp hb) (ana_103 K (le K hc hb) (ana_103 K (le K hm hb) (ana_103 K (definable_independent_triple K yp hE hτ) (ana_103 K (o153732 K (tendsto_padic_of_pow_dvd_sub K hf)) (ana_103 K a1 a2))))))
  exact a
theorem definable_coefficient_norm [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) (hE : GeometricallyPrimeLinearPresentation Γ E) (hn : GeometricallyPrimeLinearPresentation Γ n) {y : ∀ a, ι a → ℂ} (hy : complex_coordinate_condition Γ y) :
    DefinableFormula Γ fun a => coefficientNorm_1 (E a) (b a) (n a) (m a) (y a) (τ a) (u a) (f a) := by
  have yp := self_adjoint_of_geometrically_prime K hp
  have h_loc_16677 := self_adjoint_projection_prod K (self_adjoint_of_geometrically_prime K hc) yp
  have a1 := definable_torsion_action K hb hm hp hc hτ hu hf hE
  have a2 := definable_bounded_relation K t hn hy hf
  have a3 := definable_forall_bounded_relation K t yp hn hy hτ
  have le_one_sub_inv_mul := definable_forall_bounded_relation K t h_loc_16677 hn hy (x := fun a q => u a q.1 q.2) hu
  exact symplectic_similitude_restriction (ana_103 K a1 (ana_103 K a2 (ana_103 K a3 le_one_sub_inv_mul))) fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h.1 i, fun j => h.2 (j, i)⟩, fun h => ⟨fun i => (h i).1, fun q => (h q.2).2 q.1⟩⟩
end

theorem definable_branched_fiber_data [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) (hE : GeometricallyPrimeLinearPresentation Γ E) (hb : GeometricallyPrimeLinearPresentation Γ b) (hn : GeometricallyPrimeLinearPresentation Γ n) {y : ∀ a, ι a → ℂ} (hy : complex_coordinate_condition Γ y) :
    DefinableFormula Γ fun a => BranchedFiberData (E a) (b a) (n a) (y a) := by
  refine symplectic_similitude_restriction ?_ fun a => exists_coeff_norm_iff_branched_fiber (E a) (b a) (n a) (y a)
  refine exists_scale_matrix_representation K hb fun Δ₁ σ₁ m₁ m hm => ?_
  have b₁ := mul_le_small_rpow K m₁ hb
  refine exists_scale_matrix_representation K b₁ fun Δ₂ σ₂ m₂ p hp => ?_
  have b₂ := mul_le_small_rpow K m₂ b₁
  refine exists_scale_matrix_representation K b₂ fun h_arg_5434 σ₃ m₃ c hc => ?_
  have p₃ := mul_le_small_rpow K m₃ hp
  have y₃ := self_adjoint_of_geometrically_prime K p₃
  refine mem_of_determinant_product_equations K y₃ fun h_arg_5790 σ₄ m₄ τ hτ => ?_
  have y₄ := lie_projection_bound_mono K m₄ y₃
  have c₄ := lie_projection_bound_mono K m₄ (self_adjoint_of_geometrically_prime K hc)
  refine definable_exists_3 K y₄ c₄ fun h_arg_1362 σ₅ h_loc_20820 u hu => ?_
  refine definable_exists_2 K fun Δ σ h_loc_8124 f hf => ?_
  have M₅ := exists_computable_bound K h_loc_20820 h_loc_8124
  have M₄ := exists_computable_bound K m₄ M₅
  have M₃ := exists_computable_bound K m₃ M₄
  have M₂ := exists_computable_bound K m₂ M₃
  have M := exists_computable_bound K m₁ M₂
  have b' := mul_le_small_rpow K M hb
  have m' := mul_le_small_rpow K M₂ hm
  have p' := mul_le_small_rpow K M₃ hp
  have c' := mul_le_small_rpow K M₄ hc
  have τ' := valuation_nat_eq_one_of_comap_eq K M₅ hτ
  have u' := representation_reindex K h_loc_8124 hu
  have t' := lie_projection_bound_mono K M t
  have E' := mul_le_small_rpow K M hE
  have n' := mul_le_small_rpow K M hn
  have y' := valuation_nat_eq_one_of_comap_eq K M hy
  have a := definable_coefficient_norm K b' m' p' c' τ' u' hf t' E' n' y'
  exact a
end UniformPoints_1.RecursivePolynomials

theorem UniformPoints_1.RecursivePolynomials.valuation_bound_of_integrality_2 (exists_map_of_projective_relations : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) : UniformPoints_1.lang_of_even_theta_and_invariance := fun _ _ _ _ t _ _ _ _ hE hb hn hy => UniformPoints_1.RecursivePolynomials.definable_branched_fiber_data exists_map_of_projective_relations t hE hb hn hy
