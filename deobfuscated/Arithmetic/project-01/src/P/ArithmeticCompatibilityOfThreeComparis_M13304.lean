import P.BoundedLatticePairs_M29319
import P.ArithmeticAction_M95362

set_option autoImplicit false
noncomputable section
namespace Ana_100.W
open MvPolynomial IntermediateField ValuedFieldExtensions_6 Filter Topology Matrix MeasureTheory

structure DifferentialGeneratingSystem (W : BoundedLatticePairs) (K : W.F) (R : ℕ) where
  t : Fin R → W.Ω
  D : Fin R → Derivation ℂ W.Ω W.Ω
  kill : ∀ i, ∀ a ∈ K, D i a = 0
  dual : ∀ i j, D i (t j) = if i = j then 1 else 0
  gen : EquivariantAnalyticProjection K ∧ is_algebraic_of_mem_adjoin_1 (K ∪ Set.range t) = ⊤ ∧ ∃ m : PadicComplexRealization W.s W.d ⊤, ∀ i, t i ∈ adjoin ℂ (exists_intermediate_field_with_indep_generators m.y)
abbrev is_projective_tensor_power (k R : ℕ) := Fin k × (Fin R →₀ ℕ)
def Ari_100 {k R : ℕ} {A : Type} [CommRing A] (c : ℕ) (P : MvPolynomial (is_projective_tensor_power k R) A) : Prop := ∀ v ∈ P.vars, 0 < v.2.degree ∧ v.2.degree ≤ c
def det_scaled_evaluations_eq_smul {R : ℕ} {A : Type} (D : Fin R → A → A) (α : Fin R →₀ ℕ) (a : A) : A := α.toMultiset.toList.foldr D a
def factorial_mem_prime_of_log_norm_bound {R : ℕ} (α : Fin R →₀ ℕ) : ℕ := ∏ i, (α i).factorial
section
variable {W : BoundedLatticePairs} {K : W.F} {R k : ℕ} (f : DifferentialGeneratingSystem W K R) (c : ℕ)
abbrev GradedVanishingFiltration (W : BoundedLatticePairs) (R : ℕ) := MvPolynomial (Fin R) W.Ω
def eval_two_relation_of_algebraic_coefficients (z : Fin k → GradedVanishingFiltration W R) : is_projective_tensor_power k R → W.Ω := fun v => (z v.1).coeff v.2
def DifferentialGeneratingSystem.exists_unique_power_series_lift (a : W.Ω) : GradedVanishingFiltration W R :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => c)).erase 0, monomial α (det_scaled_evaluations_eq_smul (fun i x => f.D i x) α a / (factorial_mem_prime_of_log_norm_bound α : W.Ω))
def DifferentialGeneratingSystem.valuation_of_directional_difference (σ : W.Ω ≃ₐ[ℂ] W.Ω) (z : GradedVanishingFiltration W R) : GradedVanishingFiltration W R := aeval (fun i => f.exists_unique_power_series_lift c (σ (f.t i))) (MvPolynomial.map (σ : W.Ω →+* W.Ω) z)
def PolynomialListBounds (Z : Set (Fin k → GradedVanishingFiltration W R)) : Prop := ∃ T : Set (MvPolynomial (is_projective_tensor_power k R) W.Ω), (∀ P ∈ T, Ari_100 c P) ∧ Z = {z | ∀ P ∈ T, eval (eval_two_relation_of_algebraic_coefficients z) P = 0}
def DifferentialGeneratingSystem.ComplexityInterpretation (Z : Set (Fin k → GradedVanishingFiltration W R)) : Prop := PolynomialListBounds c Z ∧ ∃ b, 0 < b ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ ∀ z, f.valuation_of_directional_difference c (W.s ^ b) ∘ z ∈ Z ↔ z ∈ Z
def weighted_witt_matrix_condition (X : Fin R → GradedVanishingFiltration W R) (Z : Set (Fin k → GradedVanishingFiltration W R)) : Prop := ∀ P : MvPolynomial (is_projective_tensor_power k R) W.Ω, Ari_100 c P → (∀ z ∈ Z, eval (eval_two_relation_of_algebraic_coefficients z) P = 0) → ∀ z ∈ Z,
  ∑ v ∈ P.vars, eval (eval_two_relation_of_algebraic_coefficients z) (pderiv v P) * (∑ j, X j * pderiv j (z v.1)).coeff v.2 = 0
def DifferentialGeneratingSystem.transfer_derivation_bounds : Set (Fin R → GradedVanishingFiltration W R) := {X | (∀ j, (X j).coeff 0 = 0) ∧ ∀ k (Z : Set (Fin k → GradedVanishingFiltration W R)), f.ComplexityInterpretation c Z → weighted_witt_matrix_condition c X Z}
def DifferentialGeneratingSystem.arithmetic_compatibility_of_three_comparisons (φ v : Fin R → W.Ω) : Prop := φ ⬝ᵥ v = 1 ∧ ∀ e, 0 < e → e ≤ c → ∃ Y ∈ f.transfer_derivation_bounds c, ∀ j (α : Fin R →₀ ℕ), α.degree ≤ e →
  (Y j).coeff α = ((∑ i, φ i • X i : GradedVanishingFiltration W R) ^ e).coeff α * v j
def DifferentialGeneratingSystem.rational_exponent_condition : Prop := ∀ c (Y : Fin R → GradedVanishingFiltration W R), (∀ j, (Y j).coeff 0 = 0) → Y ∈ f.transfer_derivation_bounds c
def DifferentialGeneratingSystem.exists_ball_eventually_regular (u : Fin R → W.Ω) (a : W.Ω) : W.Ω := ∑ i, u i * f.D i a
def DifferentialGeneratingSystem.stable_submodule (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := ∃ b, 0 < b ∧ ∀ u ∈ U, ∃ u' ∈ U, ∀ a, (W.s ^ b) (f.exists_ball_eventually_regular u a) = f.exists_ball_eventually_regular u' ((W.s ^ b) a)
def DifferentialGeneratingSystem.PolynomialDifferentialSystem (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := f.stable_submodule U ∧ ∀ u ∈ U, ∀ u' ∈ U, (fun i => f.exists_ball_eventually_regular u (u' i) - f.exists_ball_eventually_regular u' (u i)) ∈ U
def DifferentialGeneratingSystem.analytic_ideal_condition_1 (g : Fin R → GradedVanishingFiltration W R) : Prop := (∀ j, (g j).coeff 0 = 0) ∧ (of fun i j => (g i).coeff (.single j 1)).det ≠ 0 ∧
  ∀ k (Z : Set (Fin k → GradedVanishingFiltration W R)), f.ComplexityInterpretation c Z ↔ (∀ Y ∈ f.transfer_derivation_bounds c, weighted_witt_matrix_condition c Y Z) ∧ ∃ T : Set (MvPolynomial (is_projective_tensor_power k R) ℂ), (∀ P ∈ T, Ari_100 c P) ∧ PolynomialListBounds c Z ∧
    ∀ z : Fin k → GradedVanishingFiltration W R, aeval g ∘ z ∈ Z ↔ ∀ P ∈ T, aeval (eval_two_relation_of_algebraic_coefficients z) P = 0
def residue_polynomial_condition (K : W.F) (P : W.V → W.Ω → W.F → Prop) : Prop := ∀ (m : PadicComplexRealization W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z → ∃ (V : W.V) (D : Ideal m.S.R) (u : W.Ω) (n : ℕ),
  (∀ a ∈ K, a ∈ V) ∧ matrix_sequence_congruence V m.y D ∧ Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1) ∧ u ∈ adjoin ℂ (exists_intermediate_field_with_indep_generators m.y) ∧ V.valuation u < 1 ∧
    (∀ a ∈ adjoin ℂ (exists_intermediate_field_with_indep_generators m.y), V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧ P V u (adjoin ℂ (exists_intermediate_field_with_indep_generators ((W.s ^ (m.b * n)) ∘ m.y)))
def DifferentialGeneratingSystem.FiniteComparisonData (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := residue_polynomial_condition K fun V u F => ∃ v ∈ U, (∀ i, v i ∈ V) ∧ f.exists_ball_eventually_regular v u = 1 ∧ ∀ a ∈ F, a ∈ V → V.valuation (f.exists_ball_eventually_regular v a) < 1
def DifferentialGeneratingSystem.compatible_presentation_maps (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := residue_polynomial_condition K fun V u _ => ∀ v ∈ U, (∀ i, v i ∈ V) → V.valuation (f.exists_ball_eventually_regular v u) < 1
def DifferentialGeneratingSystem.subgroup_set_condition (U : Submodule W.Ω (Fin R → W.Ω)) (K₁ : W.F) : Prop := ∀ a, a ∈ K₁ ↔ ∀ u ∈ U, f.exists_ball_eventually_regular u a = 0
end
def uniform_local_cover_condition (P : ∀ {W : BoundedLatticePairs} {K : W.F} {R : ℕ}, DifferentialGeneratingSystem W K R → Prop) : Prop := ∀ W K R (f : DifferentialGeneratingSystem W K R), P f
def local_section_family_1 : Prop := uniform_local_cover_condition fun f => ∀ c, ∃ g, f.analytic_ideal_condition_1 c g
def analytic_extension_condition_67 : Prop := uniform_local_cover_condition fun {_ K _} f => ∀ U, f.PolynomialDifferentialSystem U → f.compatible_presentation_maps U → ¬ f.subgroup_set_condition U K
def intermediate_field_analyticity : Prop := uniform_local_cover_condition fun {W K _} f => ∀ U K₁, f.PolynomialDifferentialSystem U → f.subgroup_set_condition U K₁ → total_degree_aeval_le_sq K₁ + Module.finrank W.Ω U = total_degree_aeval_le_sq (⊤ : W.F) ∨
  ∃ U' < U, f.stable_submodule U' ∧ ∃ (m : PadicComplexRealization W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z ∧ ∀ (V : W.V) D (n : ℕ), matrix_sequence_congruence V m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n →
    (∀ a ∈ K, a ∈ V) → (∀ a ∈ Z, V.valuation a = 1) → ∀ v ∈ U, (∀ i, v i ∈ V) →
      (∀ a ∈ adjoin ℂ (exists_intermediate_field_with_indep_generators ((W.s ^ (m.b * n)) ∘ m.y)), a ∈ V → V.valuation (f.exists_ball_eventually_regular v a) < 1) → ∃ v' ∈ U', ∀ i, V.valuation (v i - v' i) < 1
def analytic_extension_condition_55 : Prop := uniform_local_cover_condition fun {W K _} f => valuation_subring_index_condition K ⊤ → ∀ c, (∃ φ v, f.arithmetic_compatibility_of_three_comparisons c φ v) ∧ ∀ U U', f.stable_submodule U → f.stable_submodule U' →
  (∀ φ v, f.arithmetic_compatibility_of_three_comparisons c φ v → v ∈ U ∨ ∀ u ∈ U', φ ⬝ᵥ u = 0) → ∃ K₁ : W.F, EquivariantAnalyticProjection K₁ ∧
    (K ≤ K₁ ∧ K₁ < ⊤ ∧ (∀ u, (∀ a ∈ K₁, f.exists_ball_eventually_regular u a = 0) → u ∈ U) ∨ K < K₁ ∧ ∀ u ∈ U', ∀ a ∈ K₁, f.exists_ball_eventually_regular u a = 0)
def polynomial_descent_of_iterate : Prop := uniform_local_cover_condition fun {_ K _} f => scale_step_condition K ⊤ → valuation_subring_index_condition K ⊤ → f.rational_exponent_condition

section
variable {W : BoundedLatticePairs} {N s κ : ℕ}
structure ConnectedAlgebraRealization (W : BoundedLatticePairs) (N : ℕ) where
  A : Subalgebra ℂ W.Ω
  U : Set (E N)
  ι : A →ₐ[ℂ] E N → ℂ
  op : IsOpen U ∧ IsConnected U
  ana_103 : ∀ a, AnalyticOnNhd ℂ (ι a) U ∧ (a ≠ 0 → ∃ x ∈ U, ι a x ≠ 0)
def ConnectedAlgebraRealization.Le (b b' : ConnectedAlgebraRealization W N) : Prop := b'.U ⊆ b.U ∧ ∀ a : b.A, ∃ a' : b'.A, a'.1 = a.1 ∧ Set.EqOn (b'.ι a') (b.ι a) b'.U
structure ProjectiveBoxChart (W : BoundedLatticePairs) (X : Box N s κ) extends ConnectedAlgebraRealization W N where
  m : PadicComplexRealization W.s W.d ⊤
  j : m.S.ι
  t : Fin N → A
  dom : U = B N ∧ X.d = (m.S.d : NNReal) ∧ m.S.n = N + 1 ∧ m.y j ≠ 0 ∧ (∀ i, m.y i / m.y j ∈ A) ∧ ∀ a ∈ A, a ∈ adjoin ℂ (exists_intermediate_field_with_indep_generators m.y)
  co : ∀ i, ∀ x ∈ B N, ι (t i) x = x i
  exists_integral_commutator_expansion : ∀ i (a a' a'' : A), (W.s ^ (m.b * X.n i)) a * a'' = a' → ∀ x ∈ B N, ι a x * ι a'' (X.β i x) = ι a' (X.β i x)
def eval_tensor_polynomial {R k : ℕ} (e : Fin R → Fin N) (p : E N × (Fin k → E N → ℂ)) (P : MvPolynomial (is_projective_tensor_power k R) (E N → ℂ)) : ℂ :=
  eval (fun (v : is_projective_tensor_power k R) (x : E N) => det_scaled_evaluations_eq_smul (fun i (u : E N → ℂ) y => fderiv ℂ u y (Pi.single (e i) 1)) v.2 (p.2 v.1) x / (factorial_mem_prime_of_log_norm_bound v.2 : ℂ)) P p.1
section
variable (X : Box N s κ) {R k : ℕ} (e : Fin R → Fin N) (c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ)))
def analytic_interfield_condition : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∃ z, (X.β i p.1, z) ∈ S ∧ ∀ l, z l ∘ X.β i =ᶠ[𝓝 p.1] p.2 l
def analytic_subfield_extension_condition_1 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∀ x ∈ X.V, X.β i x = p.1 → ∃ z, (x, z) ∈ S ∧ ∀ l, p.2 l ∘ X.β i =ᶠ[𝓝 x] z l
def CanonicalAnticommutationRelations (U : Set (E N)) (P : MvPolynomial (is_projective_tensor_power k R) (E N → ℂ)) : Prop := Ari_100 c P ∧ (∀ α, AnalyticOnNhd ℂ (P.coeff α) U) ∧ (∃ α, ∃ x ∈ U, P.coeff α x ≠ 0) ∧
  ∀ᶠ p in 𝓕, p.1 ∈ U → eval_tensor_polynomial e p P = 0
def CompatibleTorsionAction : Prop := ∀ U ⊆ B N, IsOpen U → IsConnected U → X.μ U ≠ 0 → ∀ P, CanonicalAnticommutationRelations e c 𝓕 U P → ∃ P', P'.support ⊆ P.support ∧ CanonicalAnticommutationRelations e c 𝓕 (B N) P'
end
variable {X : Box N s κ} (L : ProjectiveBoxChart W X)
def entrywise_intertwining_condition (W : BoundedLatticePairs) := ∀ K : W.F, EquivariantAnalyticProjection K → Σ m : PadicComplexRealization W.s W.d K, {j : m.S.ι // m.y j ≠ 0}
def FinitelyGeneratedRelAlgClosedBase (O : W.V) (μ : entrywise_intertwining_condition W) {r : ℕ} (ψ : E r → E N) : Prop := ∀ (K : W.F) (k : EquivariantAnalyticProjection K) (b : ConnectedAlgebraRealization W N) (q : (μ K k).1.S.ι → b.A), L.toConnectedAlgebraRealization.Le b →
  (∀ i, (q i).1 = (μ K k).1.y i / (μ K k).1.y (μ K k).2) → ∃ (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ), EquivariantAnalyticProjection (W := W) (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) ∧ auxiliary_matrix_minor O (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) n ∧
    ∀ᵐ t ∂X.X.T (B r) ψ, ψ t ∈ b.U → n ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun u i => b.ι (q i) (ψ u)) t).toLinearMap)
end
def alg_of_size_of_invariant_siegel_quot : Prop := ∀ (W : BoundedLatticePairs) (N s κ : ℕ) (X : Box N s κ) (L : ProjectiveBoxChart W X) (K : W.F) (R : ℕ) (f : DifferentialGeneratingSystem W K R) (e : Fin R → Fin N) (k c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ))),
  (∀ i, f.t i = L.t (e i)) → (∀ j ∉ Set.range e, (L.t j).1 ∈ K) → (∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K) →
  Tendsto Prod.fst 𝓕 (MeasureTheory.ae X.μ) → (∀ᶠ p in 𝓕, ∀ i, AnalyticAt ℂ (p.2 i) p.1) →
  analytic_interfield_condition X 𝓕 ∨ analytic_subfield_extension_condition_1 X 𝓕 ∧ CompatibleTorsionAction X e c 𝓕 →
  ∃ Z : Set (Fin k → GradedVanishingFiltration W R), f.ComplexityInterpretation c Z ∧ ∀ Y : Finset W.Ω, ∃ b : ConnectedAlgebraRealization W N, L.toConnectedAlgebraRealization.Le b ∧ ↑Y ⊆ (b.A : Set W.Ω) ∧ X.μ b.U ≠ 0 ∧
    (∀ P : MvPolynomial (is_projective_tensor_power k R) b.A, Ari_100 c P → ((∀ z ∈ Z, aeval (eval_two_relation_of_algebraic_coefficients z) P = 0) ↔ ∀ᶠ p in 𝓕, p.1 ∈ b.U → eval_tensor_polynomial e p (MvPolynomial.map b.ι.toRingHom P) = 0)) ∧
    ∀ n (Q : Fin n → MvPolynomial (is_projective_tensor_power k R) b.A) (g : Fin n → E N → ℂ), (∀ i, Ari_100 c (Q i) ∧ AnalyticOnNhd ℂ (g i) b.U) →
      (∀ᶠ p in 𝓕, p.1 ∈ b.U → ∑ i, g i p.1 * eval_tensor_polynomial e p (MvPolynomial.map b.ι.toRingHom (Q i)) = 0) →
      LinearIndependent W.Ω (fun i (z : Z) => aeval (eval_two_relation_of_algebraic_coefficients z.1) (Q i)) → ∀ i, Set.EqOn (g i) 0 b.U
def IntermediateFieldHeight (H : SurjectiveParabolicLieEndomorphism) : Prop := uniform_local_cover_condition fun {W K R} f => ∀ K₀, H W K₀ → ¬ K₀ ≤ K → ∃ (ω : Fin R → W.Ω) (b : ℕ) (c : ℂ), ω ≠ 0 ∧ 0 < b ∧ (∀ i j, f.D i (ω j) = f.D j (ω i)) ∧
  ∀ i, ∑ j, (W.s ^ b) (ω j) * f.D i ((W.s ^ b) (f.t j)) = c • ω i

structure ModularDivisibilityData where
  W : BoundedLatticePairs
  O : W.V
  K : W.F
  R : ℕ
  s : ℕ
  κ : ℕ
  r : ℕ
  j : ℕ
  X : Box (R + s) s κ
  L : ProjectiveBoxChart W X
  f : DifferentialGeneratingSystem W K R
  μ : entrywise_intertwining_condition W
  S : BoxMeasureSpace X (r + j) fun ψ => EvenHeightInequalities X r j (B _) ψ ∧ FinitelyGeneratedRelAlgClosedBase L O μ ψ
  fr : (∀ i, f.t i = L.t (Fin.castAdd s i)) ∧ (∀ i, (L.t (Fin.natAdd R i)).1 ∈ K ∧ ∀ x ∈ B _, X.q x i = x (Fin.natAdd R i)) ∧
    ∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K
  hyp : point_set_condition O ∧ scale_step_condition K ⊤ ∧ valuation_subring_index_condition K ⊤ ∧ not_saturated_of_projection_lt O ⊤ ∧ auxiliary_matrix_minor O ⊤ (r + j) ∧ ∀ T, EquivariantAnalyticProjection T → auxiliary_matrix_minor O T 0 → total_degree_aeval_le_sq T = 0
def parabolic_height_condition (H : SurjectiveParabolicLieEndomorphism) (h : HeightAxioms) : Prop := ¬ saturated_subfield_valuation_obstruction H h → Nonempty ModularDivisibilityData
def not_weighted_action_of_rational_exponent : Prop := ∀ (D : ModularDivisibilityData) (Z : SubexponentialWeightedAction D.X), D.f.rational_exponent_condition → ¬ weighted_action_condition Z
def no_independent_triple : Prop := ∀ D : ModularDivisibilityData, ¬ IndependentTriple D.S
theorem con_101 {H h} (a : parabolic_height_condition H h) (exists_extension_matrix_data : translated_modular_norm) (e : analytic_differential_condition_56) (germ_rigidity_of_local_constancy : polynomial_descent_of_iterate) (log_height_ratio_le : not_weighted_action_of_rational_exponent) (uniform_valued_extension_condition_holds : no_independent_triple) : saturated_subfield_valuation_obstruction H h := by
  by_contra n
  obtain ⟨D⟩ := a n
  obtain ⟨Z⟩ := exists_extension_matrix_data _ _ _ D.X
  exact (e _ _ _ _ _ _ _ D.S Z fun _ p => p.1).elim (uniform_valued_extension_condition_holds D) (log_height_ratio_le D Z (germ_rigidity_of_local_constancy _ _ _ D.f D.hyp.2.1 D.hyp.2.2.1))

end Ana_100.W
