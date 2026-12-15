import P.CoordinateFieldConst_M91800
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
namespace IntegralPolynomial_2

structure BoundedPolynomialData (Γ : BoundedCoefficientFamily) (J : Γ.α → Type) [∀ a, period_endomorphism_algebra (J a)] (N : Γ.α → ℕ) (G : ∀ a, J a → is_polynomial_map (N a) ℂ) (Z : Γ.α → Set ℂ) (e : Γ.α → ℕ) : Prop where
  t : SelfAdjointLieProjection Γ J
  hN : GeometricallyPrimeLinearPresentation Γ N
  hG : InseparableResidueComparison Γ G
  int_109 : PolynomialExpressionBound Γ Z
  he : GeometricallyPrimeLinearPresentation Γ e
def ScaledLaurentMonomialData {N c : ℕ} {J : Type} [Fintype J] (Z : Set ℂ) (e : ℕ) (G : J → is_polynomial_map N ℂ) (l : Fin N) (h : (Fin c → J) × (Fin c → Fin N) → is_polynomial_map N ℂ) : Prop :=
  (∀ u, GeneratedFunctionAlgebra Z e (h u) ∧ ∀ j, point_lies_in_open Z e (G ∘ u.1) (h u * G j)) ∧ ∃ k ≤ e, point_lies_in_open Z e G (X l ^ k - ∑ u, h u * row_100 G u.1 u.2)

variable {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, Fintype (J a)] {N e c n u b e' : Γ.α → ℕ} {G : ∀ a, J a → is_polynomial_map (N a) ℂ} {Z : Γ.α → Set ℂ}
  {f : ∀ a, is_polynomial_map (N a) ℂ} {l : ∀ a, Fin (N a)} (K : NormalLevelSubgroup) (P : mv_polynomial_data_condition) (M : mv_polynomial_relation_hypothesis) (D : BoundedPolynomialData Γ J N G Z e)
include K D in
theorem configuration_reindex (μ : DifferentialLieComparison Γ Δ σ) : BoundedPolynomialData Δ (fun z => J (σ z)) (fun z => N (σ z)) (fun z => G (σ z)) (fun z => Z (σ z)) fun z => e (σ z) :=
  ⟨(lie_projection_bound_mono K μ D.t :), (mul_le_small_rpow K μ D.hN :), (inseparable_comparison_comp K μ D.hG :), (polynomial_expression_bound_reindex K μ D.int_109 :), (mul_le_small_rpow K μ D.he :)⟩
include M D in
theorem definable_valuation_condition (hf : complex_coordinate_families_condition Γ f) : DefinableFormula Γ fun a => point_lies_in_open (Z a) (e a) (G a) (f a) := M.2.1 Γ J D.t N G D.hN D.hG Z e f D.int_109 D.he hf
include K P M D
theorem definable_generated_function_algebra (hf : complex_coordinate_families_condition Γ f) : DefinableFormula Γ fun a => GeneratedFunctionAlgebra (Z a) (e a) (f a) := ((M.1 Γ _ (self_adjoint_of_geometrically_prime K D.hN)).2 Z f e D.int_109 hf D.he).2.1
theorem definable_is_homogeneous (hf : complex_coordinate_families_condition Γ f) (hb : GeometricallyPrimeLinearPresentation Γ b) : DefinableFormula Γ fun a => (f a).IsHomogeneous (b a) := ((M.1 Γ _ (self_adjoint_of_geometrically_prime K D.hN)).2 Z f b D.int_109 hf hb).2.2.1
theorem definable_of_coordinate_preservation (hl : IsHypersurfacePresentation Γ l) {Φ : ∀ a, is_polynomial_map (N a) ℂ → is_polynomial_map (N a) ℂ}
    (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ q : ∀ z, is_polynomial_map (N (σ z)) ℂ, complex_coordinate_families_condition Δ q → complex_coordinate_families_condition Δ fun z => Φ (σ z) (q z)) :
    DefinableFormula Γ fun a => ∃ k ≤ e a, point_lies_in_open (Z a) (e a) (G a) (Φ a (X (l a) ^ k)) :=
  exists_scale_matrix_representation K D.he (Φ := fun a k => point_lies_in_open (Z a) (e a) (G a) (Φ a (X (l a) ^ k))) fun Δ σ μ k hk => by
    have D' := configuration_reindex K D μ
    have t := self_adjoint_of_geometrically_prime K D'.hN
    have l' := hypersurface_presentation_reindex K μ hl
    have x := coordinate_field_condition_pow P t (coordinate_field_variable P t l') hk
    have y := h Δ σ μ _ x
    have a := definable_valuation_condition M D' y
    exact a
theorem definable_differential_valuation_family (hc : GeometricallyPrimeLinearPresentation Γ c) (hl : IsHypersurfacePresentation Γ l) {h : ∀ a, (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → is_polynomial_map (N a) ℂ} (hh : InseparableResidueComparison Γ h) :
    DefinableFormula Γ fun a => ScaledLaurentMonomialData (Z a) (e a) (G a) (l a) (h a) := by
  have t := self_adjoint_of_geometrically_prime K D.hN
  have y := self_adjoint_projection_prod K (self_adjoint_projection_pi K D.t hc) (self_adjoint_projection_pi K t hc)
  have a1 : DefinableFormula Γ fun a => ∀ v, GeneratedFunctionAlgebra (Z a) (e a) (h a v) ∧ ∀ j, point_lies_in_open (Z a) (e a) (G a ∘ v.1) (h a v * G a j) :=
    definable_forall_of_hypersurface_presentations K y (Φ := fun a v => GeneratedFunctionAlgebra (Z a) (e a) (h a v) ∧ ∀ j, point_lies_in_open (Z a) (e a) (G a ∘ v.1) (h a v * G a j)) fun Δ σ μ v wed_100 => by
      have D' := configuration_reindex K D μ
      have d := (product_presentation_iff K).1 wed_100
      have h₁ := independent_residue_weight K μ hh wed_100
      have c₁ := mul_le_small_rpow K μ hc
      have g₁ := residue_comparison_of_hypersurface K D'.hG d.1
      have E : BoundedPolynomialData Δ (fun z => Fin (c (σ z))) (fun z => N (σ z)) (fun z => G (σ z) ∘ (v z).1) (fun z => Z (σ z)) fun z => e (σ z) :=
        ⟨(self_adjoint_of_geometrically_prime K c₁ :), D'.hN, (g₁ :), D'.int_109, D'.he⟩
      have evr_100 := definable_generated_function_algebra K P M D' h₁
      have blm_100 : DefinableFormula Δ fun z => ∀ j, point_lies_in_open (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j) :=
        definable_forall_of_hypersurface_presentations K D'.t (Φ := fun z j => point_lies_in_open (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j)) fun Θ θ μ' j hj => by
          have E' := configuration_reindex K E μ'
          have t₂ := self_adjoint_of_geometrically_prime K E'.hN
          have h₂ := filtered_coefficient_height_estimate K μ' h₁
          have g₂ := independent_residue_weight K μ' D'.hG hj
          have m := coordinate_field_mul_1 P t₂ h₂ g₂
          have a := definable_valuation_condition M E' m
          exact a
      have a := ana_103 K evr_100 blm_100
      exact a
  have sg : InseparableResidueComparison Γ fun a => exists_character_of_lie_compatibility (c a) (G a) := (P.2 Γ J D.t N G D.hN D.hG).2 c hc
  have A : InseparableResidueComparison Γ fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * row_100 (G a) v.1 v.2 :=
    coordinate_field_sigma K (G := fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * row_100 (G a) v.1 v.2) fun Δ σ μ v wed_100 => by
      have t₂ := lie_projection_bound_mono K μ t
      have h₁ := independent_residue_weight K μ hh wed_100
      have i := hypersurface_presentation_inr_1 K (J' := fun z => J (σ z)) wed_100
      have s := independent_residue_weight K μ sg i
      have a := coordinate_field_mul_1 P t₂ h₁ s
      exact a
  have s := cont_diff_at_matrix_pullback P t y A
  have a2 := definable_of_coordinate_preservation K P M D hl (Φ := fun a q => q - ∑ v, h a v * row_100 (G a) v.1 v.2) fun Δ σ μ q hq => by
    have t₂ := lie_projection_bound_mono K μ t
    have s₂ := filtered_coefficient_height_estimate K μ s
    have a := coordinate_field_condition_sub P t₂ hq s₂
    exact a
  have a := ana_103 K a1 a2
  exact a
theorem definable_exists_differential_family (hc : GeometricallyPrimeLinearPresentation Γ c) (hl : IsHypersurfacePresentation Γ l) : DefinableFormula Γ fun a => ∃ h : (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → is_polynomial_map (N a) ℂ, ScaledLaurentMonomialData (Z a) (e a) (G a) (l a) h := by
  have y := self_adjoint_projection_prod K (self_adjoint_projection_pi K D.t hc) (self_adjoint_projection_pi K (self_adjoint_of_geometrically_prime K D.hN) hc)
  have a := M.2.2 Γ _ y N e (fun a h => ScaledLaurentMonomialData (Z a) (e a) (G a) (l a) h) D.hN D.he fun Δ σ q μ hq => by
    have D' := configuration_reindex K D μ
    have c' := mul_le_small_rpow K μ hc
    have l' := hypersurface_presentation_reindex K μ hl
    have a := definable_differential_valuation_family K P M D' c' l' hq
    exact a
  exact symplectic_similitude_restriction a fun _ => exists_congr fun _ => ⟨fun h => h.2, fun h => ⟨fun v => (h.1 v).1.1, h⟩⟩

variable (hn : GeometricallyPrimeLinearPresentation Γ n) (hu : GeometricallyPrimeLinearPresentation Γ u) (lie_bracket_eq_zero_of_ne : GeometricallyPrimeLinearPresentation Γ e') {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → is_polynomial_map (N a) ℂ} (hγ : InseparableResidueComparison Γ γ)
include hn hu lie_bracket_eq_zero_of_ne hγ
theorem definable_localized_relation (hc : GeometricallyPrimeLinearPresentation Γ c) (hl : IsHypersurfacePresentation Γ l) : DefinableFormula Γ fun a => ∀ (ι : Fin (c a) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
    point_lies_in_open (Z a) (e a) (G a) (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S') := by
  have t := self_adjoint_of_geometrically_prime K D.hN
  have y₁ := self_adjoint_projection_prod K (self_adjoint_projection_pi K D.t hc) (self_adjoint_projection_pi K t hc)
  have y₂ := self_adjoint_projection_pi K t (succ_le_mul_of_two_le hn)
  have y₃ := self_adjoint_projection_prod K t (self_adjoint_projection_pi K y₂ hu)
  have y := self_adjoint_projection_prod K (self_adjoint_projection_prod K y₁ y₂) (self_adjoint_projection_prod K y₃ y₃)
  have a := definable_forall_of_hypersurface_presentations K y (Φ := fun a q => ∃ k ≤ e a, point_lies_in_open (Z a) (e a) (G a)
      (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ q.1.1.1) q.1.1.2 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2)) fun Δ σ μ q hq => by
    have D' := configuration_reindex K D μ
    have d := (product_presentation_iff K).1 hq
    have d₁ := (product_presentation_iff K).1 d.1
    have d₂ := (product_presentation_iff K).1 d.2
    have d₃ := (product_presentation_iff K).1 d₁.1
    have t' := lie_projection_bound_mono K μ t
    have c' := mul_le_small_rpow K μ hc
    have n' := mul_le_small_rpow K μ hn
    have u' := mul_le_small_rpow K μ hu
    have e₁ := mul_le_small_rpow K μ lie_bracket_eq_zero_of_ne
    have l' := hypersurface_presentation_reindex K μ hl
    have γ' := inseparable_comparison_comp K μ hγ
    have g := residue_comparison_of_hypersurface K D'.hG d₃.1
    have r := residue_comparison_reindex K P D'.hN c' g d₃.2 n' u' e₁ γ' d₁.2 d₂.1 d₂.2
    have a := definable_of_coordinate_preservation K P M D' l' (Φ := fun z p => p * rel (e' (σ z)) (fun l S => γ (σ z) (l, S)) (G (σ z) ∘ (q z).1.1.1) (q z).1.1.2 (q z).1.2
      (q z).2.1.1 (q z).2.2.1 (q z).2.1.2 (q z).2.2.2) fun Θ θ μ' p hp => by
      have t₂ := lie_projection_bound_mono K μ' t'
      have r₂ := filtered_coefficient_height_estimate K μ' r
      have a := coordinate_field_mul_1 P t₂ hp r₂
      exact a
    exact a
  exact symplectic_similitude_restriction a fun _ => ⟨fun h ι κ ν l₁ l₂ S S' => h (((ι, κ), ν), (l₁, S), (l₂, S')), fun h q => h _ _ _ _ _ _ _⟩
theorem definable_finite_relation_system (hb : GeometricallyPrimeLinearPresentation Γ b) : DefinableFormula Γ fun a => witt_lift_polynomial_map_filtration_condition (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ a (l, S) := by
  have t := self_adjoint_of_geometrically_prime K D.hN
  have y := self_adjoint_projection_prod K t (self_adjoint_projection_pi K (self_adjoint_projection_pi K t (succ_le_mul_of_two_le hn)) hu)
  have hc := linear_presentation_nat_sub K D.hN (succ_le_mul_of_two_le hn)
  have hd := prime_presentation_add K (prime_presentation_add K lie_bracket_eq_zero_of_ne (geometrically_prime_mul K hu (succ_le_mul_of_two_le hn))) hb
  have a1 : DefinableFormula Γ fun a => ∀ v, (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ GeneratedFunctionAlgebra (Z a) (e a) (γ a v) :=
    definable_forall_of_hypersurface_presentations K y (Φ := fun a v => (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ GeneratedFunctionAlgebra (Z a) (e a) (γ a v)) fun Δ σ μ v wed_100 => by
      have D' := configuration_reindex K D μ
      have g := independent_residue_weight K μ hγ wed_100
      have d := mul_le_small_rpow K μ hd
      have a := ana_103 K (definable_is_homogeneous K P M D' g d) (definable_generated_function_algebra K P M D' g)
      exact a
  have el := residue_comparison_sum_elim P t D.t D.hG hγ
  have E : BoundedPolynomialData Γ (fun a => J a ⊕ Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))) N (fun a => Sum.elim (G a) (γ a)) Z e :=
    ⟨(cont_diff_at_smul_fderiv_apply K D.t y :), D.hN, (el :), D.int_109, D.he⟩
  have a2 := definable_forall_of_hypersurface_presentations K t (Φ := fun a l => (∃ h : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a)) → is_polynomial_map (N a) ℂ, ScaledLaurentMonomialData (Z a) (e a) (G a) l h) ∧
      (∃ k ≤ e a, point_lies_in_open (Z a) (e a) (Sum.elim (G a) (γ a)) (X l ^ k)) ∧ ∀ (ι : Fin (N a - (n a + 1)) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
        point_lies_in_open (Z a) (e a) (G a) (X l ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S')) fun Δ σ μ l hl => by
    have D' := configuration_reindex K D μ
    have E' := configuration_reindex K E μ
    have c' := mul_le_small_rpow K μ hc
    have n' := mul_le_small_rpow K μ hn
    have u' := mul_le_small_rpow K μ hu
    have e₁ := mul_le_small_rpow K μ lie_bracket_eq_zero_of_ne
    have γ' := inseparable_comparison_comp K μ hγ
    have evr_100 := definable_exists_differential_family K P M D' c' hl
    have blm_100 := definable_of_coordinate_preservation K P M E' hl (Φ := fun _ p => p) fun _ _ _ _ hp => hp
    have def_100 := definable_localized_relation K P M D' n' u' e₁ γ' c' hl
    have a := ana_103 K evr_100 (ana_103 K blm_100 def_100)
    exact a
  exact symplectic_similitude_restriction (ana_103 K a1 a2) fun _ => and_congr Prod.forall Iff.rfl
end IntegralPolynomial_2
open IntegralPolynomial_2

theorem polynomial_data_of_effective_relations : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → polynomial_degree_hypothesis_4 := by
  intro f M P Γ J _ _ t N G hN hG Z n u b e e' int_109 hn hu hb he lie_bracket_eq_zero_of_ne
  have K := f.toNormalLevelSubgroup
  have D : BoundedPolynomialData Γ J N G Z e := ⟨t, hN, hG, int_109, he⟩
  have y := self_adjoint_projection_prod K (self_adjoint_of_geometrically_prime K hN) (self_adjoint_projection_pi K (self_adjoint_projection_pi K (self_adjoint_of_geometrically_prime K hN) (succ_le_mul_of_two_le hn)) hu)
  have a := M.2.2 Γ _ y N e (fun a γ => witt_lift_polynomial_map_filtration_condition (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ (l, S)) hN he fun Δ σ q μ hq => by
    have D' := configuration_reindex K D μ
    have n' := mul_le_small_rpow K μ hn
    have u' := mul_le_small_rpow K μ hu
    have b' := mul_le_small_rpow K μ hb
    have e₁ := mul_le_small_rpow K μ lie_bracket_eq_zero_of_ne
    have a := definable_finite_relation_system K P M D' n' u' e₁ hq b'
    exact a
  exact symplectic_similitude_restriction a fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.2⟩, fun ⟨γ, h⟩ => ⟨fun v => γ v.1 v.2, fun v => (h.1 v.1 v.2).2.1, h⟩⟩

end ProjectiveVarieties_1.E
