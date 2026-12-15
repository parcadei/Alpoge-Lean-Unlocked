import P.CompatibleLevelOperators_M30598
import P.IteratedIdealBounds_M43741
import P.ExistsBoundedConjugateCocharacter_M38281

set_option autoImplicit false
noncomputable section
namespace Ana_100.T
open MvPolynomial MeasureTheory Filter Topology Classical DynamicalSetting_1 Ana_100.A IntermediateField
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing trdeg_of_independent_coordinate_polynomials exists_intermediate_field_with_indep_generators)
open Complex (exp I)
open Module (finrank)
open scoped ComplexOrder

def siegel_uniformization_of_galois_compatibility : Prop := ∀ A : ConjugateIntegralOrder, (∀ a : ℂ, a ≠ 0 → (A.h ![1, a] = 0 ↔ IsOfFinOrder a)) ∧ (∀ (J : Type) [Fintype J] (μ : J → Type) [∀ i, Fintype (μ i)] (x : ∀ i, μ i → ℂ),
    (∀ i, x i ≠ 0) → A.h (fun k : ∀ i, μ i => ∏ i, x i (k i)) = ∑ i, A.h (x i)) ∧
  (∀ (κ : Type) [Fintype κ] (x ζ : κ → ℂ), (∀ k, IsOfFinOrder (ζ k)) → A.h (ζ * x) = A.h x) ∧ ∀ d (C : PeriodGrowthBounds d), 2 ≤ d → ∀ x ∈ period_solution_locus C.J, x ≠ 0 →
    Tendsto (fun l => A.h ((ev C.F)^[l] x) / d ^ l) atTop (𝓝 (transfer_derivation_bounds A C x)) ∧ 0 ≤ transfer_derivation_bounds A C x ∧ transfer_derivation_bounds A C (ev C.F x) = d * transfer_derivation_bounds A C x ∧ ∀ c : ℂ, c ≠ 0 → transfer_derivation_bounds A C (c • x) = transfer_derivation_bounds A C x
def intermediate_field_analyticity_1 : Prop := ∀ (A : AutomorphismHeightMeasure) (κ : Type) [Fintype κ] (a : κ → ℂ) (p : ℕ), p.Prime → ∑ k, a k = 0 → ∑ k, a k ^ p ≠ 0 →
  Real.log p ≤ Real.log (Fintype.card κ) + p * A.h a
def differential_span_height_comparison : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)) N (t : Fin N → PadicComplexValuation ι) (Q : ℕ), p.IsPrime → (∀ i, t i ∉ p) → (∀ j, ¬ compatible_level_coordinates (t ^ (1 + Q * j)) (period_solution_locus p)) →
  ∃ i i', i ≠ i' ∧ ∃ c : ℂ, t i ^ Q - C c * t i' ^ Q ∈ p
def intermediate_field_elimination_condition_1 : Prop := ∀ (A : ConjugateIntegralOrder) (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)) N (t : Fin N → PadicComplexValuation ι), p.IsPrime → (∀ i, t i ∉ p) → ¬ compatible_level_coordinates t (period_solution_locus p) →
  (∀ ε > 0, ∃ᶠ x in gen p, A.h (ev t x) < ε) → ∃ i i', i ≠ i' ∧ ∃ n > 0, t i ^ n - t i' ^ n ∈ p
def arithmetic_polynomial_condition_71 : Prop := intermediate_field_continuity → automorphism_height_estimates → siegel_uniformization_of_galois_compatibility → intermediate_field_analyticity_1 → differential_span_height_comparison → intermediate_field_elimination_condition_1
def multiplicative_dependence_of_evaluated_ratios : Prop := ∀ (A : ConjugateIntegralOrder) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → PadicComplexValuation ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (eval_eq_zero_of_mapped_theta_vanishing ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ¬ AlgebraicIndependent ℂ (fun k => aeval y (a k) / aeval y (b k)) → ∃ n : κ → ℤ, n ≠ 0 ∧ ∏ k, (aeval y (a k) / aeval y (b k)) ^ n k = 1
def analytic_extension_condition_17 : Prop := intermediate_field_continuity → automorphism_height_estimates → siegel_uniformization_of_galois_compatibility → intermediate_field_elimination_condition_1 → multiplicative_dependence_of_evaluated_ratios
def analytic_extension_criterion : Prop := multiplicative_dependence_of_evaluated_ratios → differentiability_continuity_condition

def prime_power_residue_ring : Prop := (∀ (ι : Type) [Fintype ι], (∀ p : Ideal (PadicComplexValuation ι), p.IsPrime → (∃ r, RelationTerm p r) ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), eval_eq_zero_of_mapped_theta_vanishing ℂ y = p ∧ adjoin ℂ (Set.range y) = ⊤) ∧
    (∀ (p q : Ideal (PadicComplexValuation ι)) r r', RelationTerm p r → RelationTerm q r' → p ≤ q → r ≤ r' → p = q) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (r : ℕ), RelationTerm (eval_eq_zero_of_mapped_theta_vanishing ℂ y) r ↔ trdeg_of_independent_coordinate_polynomials ℂ (Set.range y) = r) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (S T : Set Ω), (NaturalScalarFamilyCondition S T → trdeg_of_independent_coordinate_polynomials ℂ T ≤ trdeg_of_independent_coordinate_polynomials ℂ S) ∧ trdeg_of_independent_coordinate_polynomials ℂ (S ∪ T) ≤ trdeg_of_independent_coordinate_polynomials ℂ S + trdeg_of_independent_coordinate_polynomials ℂ T ∧ (∀ U, NaturalScalarFamilyCondition S T → NaturalScalarFamilyCondition (S ∪ T) U → NaturalScalarFamilyCondition S U) ∧
    ∀ (ι : Type) [Fintype ι] (y : ι → Ω), (AlgebraicIndependent (adjoin ℂ S) y → trdeg_of_independent_coordinate_polynomials ℂ (S ∪ Set.range y) = trdeg_of_independent_coordinate_polynomials ℂ S + Fintype.card ι) ∧
      ∃ J : Finset ι, AlgebraicIndependent (adjoin ℂ S) (fun j : J => y j) ∧ NaturalScalarFamilyCondition (S ∪ y '' J) (Set.range y)
def ratio_data_of_finite_fiber_images : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → PadicComplexValuation ι) (f g : PadicComplexValuation ι), aeval y g ≠ 0 → ∀ U ∈ gen (eval_eq_zero_of_mapped_theta_vanishing ℂ y),
  (∀ a, ((fun x => eval x f / eval x g) '' {x ∈ U | ev s x = a}).Finite) → NaturalScalarFamilyCondition (Set.range fun k => aeval y (s k)) {aeval y f / aeval y g}
def analytic_differential_condition_3 : Prop := ∀ (A : ConjugateIntegralOrder) (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (PadicComplexValuation ι)) (s : κ → PadicComplexValuation ι) o, s o = 1 → (∀ a, {x ∈ period_solution_locus J | ev s x = a}.Finite) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ period_solution_locus J, A.h (ev (vanishing_of_homogeneous_saturation ι) x) ≤ c * A.h (ev s x) + c
def analytic_differential_condition_of_extension : Prop := intermediate_field_continuity → automorphism_height_estimates → weighted_degree_sequence_condition → intermediate_field_continuity_condition_4 → continuous_field_condition_1 → siegel_uniformization_of_galois_compatibility → prime_power_residue_ring → ratio_data_of_finite_fiber_images → analytic_differential_condition_3
def analytic_field_condition_2 : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] (γ : E → ι → ℂ),
  (∀ D, IsOpen D → IsConnected D → AnalyticOnNhd ℂ γ D → ∃ p : Ideal (PadicComplexValuation ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ z ∈ D, eval (γ z) P = 0) ∧
  ∀ p r z, RelationTerm p r → AnalyticAt ℂ γ z → (∀ᶠ u in 𝓝 z, γ u ∈ period_solution_locus p) → finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap) ≤ r
def padic_tuple_relation {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (p : Ideal (PadicComplexValuation ι)) (α : κ → PadicComplexValuation ι) (β : κ' → PadicComplexValuation ι) : Prop := ∃ c : ℝ, ∀ x ∈ period_solution_locus p, ‖ev α x‖ ≤ c * ‖ev β x‖
def valuation_subring_embedding_over_basis : Prop := ∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (PadicComplexValuation ι)) (α : κ → PadicComplexValuation ι) (β : κ' → PadicComplexValuation ι), p.IsPrime →
  (∀ T ∈ gen p, period_solution_locus p ⊆ closure T) ∧ ∀ τ, padic_tuple_relation p α β ↔ padic_tuple_relation (transport_ideal τ p) (exists_ring_maps_with_nilpotent_images τ α) (exists_ring_maps_with_nilpotent_images τ β)
def analytic_subfield_extension_condition : Prop := ∀ (A : ConjugateIntegralOrder) (ι : Type) [Fintype ι] n (p : Ideal (PadicComplexValuation ι)) 𝓕 μ (α β : ℕ → Fin n → PadicComplexValuation ι) (c : ℝ), 𝓕 ≤ gen p → 𝓕.NeBot → ideal_filter_condition A p 𝓕 μ →
  (∀ l, (∃ k, β l k ∉ p) ∧ ∀ᶠ y in 𝓕, A.h (ev (Sum.elim (α l) (β l)) y) ≤ c) → ∀ᵐ τ ∂A.P, ∀ᵐ z ∂μ τ, (∀ l, ev (exists_ring_maps_with_nilpotent_images τ (β l)) z ≠ 0) ∧
    ∀ᶠ l : ℕ in atTop, ‖ev (exists_ring_maps_with_nilpotent_images τ (α l)) z‖ ≤ Real.exp (l ^ 2) * ‖ev (exists_ring_maps_with_nilpotent_images τ (β l)) z‖
def analytic_subfield_map_condition : Prop := ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (a : κ → Ω) (f : Ω), NaturalScalarFamilyCondition (Set.range a) {f} → ∃ χ : Polynomial (PadicComplexValuation κ), 0 < χ.natDegree ∧
  χ.eval₂ (aeval a : PadicComplexValuation κ →ₐ[ℂ] Ω) f = 0 ∧ ∀ T ∈ gen (eval_eq_zero_of_mapped_theta_vanishing ℂ fun o : Option κ => o.elim f a), ∀ᶠ x in gen (eval_eq_zero_of_mapped_theta_vanishing ℂ a), eval x χ.leadingCoeff ≠ 0 ∧
    ∀ s, χ.eval₂ (eval x) s = 0 → (fun o : Option κ => o.elim s x) ∈ T
def analytic_subfield_generator_condition : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] (w : J → Ω), IsTranscendenceBasis K w →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (σ : N → Ω →ₐ[K] Ω'), AlgebraicIndependent K fun k : N × J => σ k.1 (w k.2)
def analytic_subfield_relation_condition : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] [Fintype N] (w : N × J → Ω) (f : N → Ω), AlgebraicIndependent K w →
  (∀ i, IsAlgebraic (adjoin K (Set.range fun j => w (i, j))) (f i)) → ∏ i, f i = 1 → ∀ i, IsAlgebraic K (f i)

def valuation_subring_cover_condition : Prop := Z.uniform_analytic_principle fun k Y => ∀ O, IsOpen O → (O ∩ Y).Nonempty → ∃ (c : Fin k → ℂ) (e : ℝ) (γ : _), 0 < e ∧ Set.MapsTo γ (Metric.ball c e) O ∧
  ∀ D ⊆ Metric.ball c e, IsOpen D → IsConnected D → Z.ScaledLaurentMonomialData Y D γ
def quadratic_scaling_and_torsion_invariance : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), admissible_support_index q → (∀ v ≠ 0, 0 < mem_weight_subgroup_of_block_diagonal q v) → K.coordinate_neighborhood Set.univ q ∧ ∃ h : Matrix (Fin g) (Fin g) ℂ, h.PosDef ∧ ∀ z, K.norm_kronecker_eq_mul q z = h
def analytic_field_condition : Prop := K.box_parametrization_principle fun κ _ _ => ∀ M N : Matrix κ κ ℂ, M.PosDef → 0 < K.exists_iterate_close_to_constant (fun _ => M) ∧ ∃ c : ℝ, ∀ b : ℕ, K.exists_iterate_close_to_constant (fun _ => M + (b : ℂ) • N) ≤ c * (b + 1) ^ N.rank
def analytic_subfield_closure_condition : Prop := ∀ (η δ ε : ℂ → ℂ) (c : ℝ), Differentiable ℂ η → Differentiable ℂ δ → Differentiable ℂ ε → ε ≠ 0 → (∀ s, ε s ≠ 0 → ‖η s‖ ≤ c * ‖δ s‖) → ∃ a : ℂ, η = a • δ
def minor_function_space : Prop := ∀ g (L : Submodule ℂ (Fin g → ℂ)) z₀ (δ : (Fin g → ℂ) → ℂ) N (η : ℕ → (Fin g → ℂ) → ℂ) k (c : ℝ), 0 < N → Differentiable ℂ δ → (∀ i, Differentiable ℂ (η i)) →
  admissible_support_index k → (∀ z, k (I • z) = k z) → let R := fun v (F : ℂ) => ∑ i ∈ Finset.range (N + 1), η i (z₀ + v) * F ^ i = 0
  (∀ v ∈ L, δ (z₀ + v) ≠ 0 → η N (z₀ + v) ≠ 0 ∧ ∀ F, R v F → F ≠ 0 ∧ |Real.log ‖F‖ - k (z₀ + v)| ≤ c) →
    ∃ (h : (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ v ∈ L, δ (z₀ + v) ≠ 0 → ∀ F, R v F → F * exp (-h v) ∈ G
def minor_function_space_of_analytic_hypotheses : Prop := analytic_subfield_closure_condition → minor_function_space
def analytic_subfield_bound_1 : Prop := ∀ (E F ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℝ E) (b' : Module.Basis κ ℝ F) (φ : E →ₗ[ℝ] E) (φ' : F →ₗ[ℝ] F) (R : Set (E × F)), let Λ := Submodule.span ℤ (Set.range b); let Λ' := Submodule.span ℤ (Set.range b')
  IsClosed R → (∀ p, ∃ w, ∀ w', (p, w') ∈ R ↔ w' - w ∈ Λ') → (∀ l ∈ Λ, φ l ∈ Λ ∧ ∀ x ∈ R, (x.1 + l, x.2) ∈ R) → (∀ x ∈ R, (φ x.1, φ' x.2) ∈ R) →
  (∀ v, Bornology.IsBounded (Set.range (φ'^[·] v)) → v = 0) → ∃ (T : E →ₗ[ℝ] F) (o : F), ∀ p, (p, T p + o) ∈ R
def integrability_condition : Prop := ∀ g (Λ : Submodule ℤ (Fin g → ℂ)) (L : Submodule ℂ (Fin g → ℂ)) (ω : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ), (∀ v w, ω (I • v) (I • w) = ω v w) →
  (∀ v ≠ 0, ω v (I • v) ≠ 0) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, ω l l' = n) → L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ Λ) →
    ∃ (e : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) (N : ℕ), 0 < N ∧ (∀ l ∈ Λ, e l ∈ Λ) ∧ (∀ v ∈ L, e v = 0) ∧ ∀ z, e z - (N : ℂ) • z ∈ L
def analytic_subfield_criterion : Prop := ∀ g t (L : Submodule ℂ (Fin g → ℂ)) (J : Finset (Fin t)) (n : Fin t → Fin t → ℤ) (h : Fin t → (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite →
  (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) → ∃ (T : ((Fin g → ℂ) × (Fin t → ℂ)) →ₗ[ℂ] Fin t → ℂ) (Γ : Set (Fin t → ℂ)) (L' : Submodule ℂ ((Fin g → ℂ) × (Fin t → ℂ))),
    Γ.Countable ∧ finrank ℂ L' = finrank ℂ L + J.card ∧ (∀ p, p ∈ L' ↔ p.1 ∈ L ∧ ∃ u, p.2 = T (p.1, u)) ∧ (∀ p, ∀ j ∈ J, T p j = p.2 j) ∧
    ∀ v (u u' : Fin t → ℂ), (∀ j ∈ J, u' j = u j) → (∀ k ∉ J, exp (∑ j, n k j * u' j - h k v) ∈ G) → u' - T (v, u) ∈ Γ

section
variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
def differential_lie_comparison_reindex (x : ι → Ω) : Ideal (PadicComplexValuation ι) := ⨅ a : Ω, eval_eq_zero_of_mapped_theta_vanishing ℂ (a • x)
def joint_relation_ideal (x : ι → Ω) (c : κ → Ω) : Ideal (PadicComplexValuation (ι ⊕ κ)) := ⨅ (a : Ω) (b : Ω), eval_eq_zero_of_mapped_theta_vanishing ℂ (Sum.elim (a • x) (b • c))
def analytic_transition_condition (x : ι → Ω) : Set (ι → ℂ) := {y ∈ period_solution_locus (differential_lie_comparison_reindex x) | y ≠ 0}
def ArithmeticCompatibility (x : ι → Ω) (c : κ → Ω) : Set (ι ⊕ κ → ℂ) := {y ∈ period_solution_locus (joint_relation_ideal x c) | y ∘ Sum.inl ≠ 0 ∧ y ∘ Sum.inr ≠ 0}
def valuation_le_aeval_pow (F : ι → PadicComplexValuation ι) (n : ℕ) (x : ι → Ω) : ι → Ω := (fun w i => aeval w (F i))^[n] x
def co (T : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ x ∈ T, ∃ c : ℂ, c ≠ 0 ∧ y = c • x}
end
def holds_in_bounded_towers (P : ∀ {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω], (ι → Ω) → (κ → Ω) → Prop) : Prop :=
  ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (c : κ → Ω), x ≠ 0 → c ≠ 0 → P x c
def joint_relation_scaling_criterion : Prop := holds_in_bounded_towers fun {_ _ Ω _ _ _ _} x c => (∀ P, P ∈ joint_relation_ideal x c ↔ ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → aeval (Sum.elim (a • x) (b • c)) P = 0) ∧
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra ℂ Ω') (e : Ω →ₐ[ℂ] Ω') (a b : Ω'), a ≠ 0 ∧ b ≠ 0 ∧ eval_eq_zero_of_mapped_theta_vanishing ℂ (Sum.elim (a • e ∘ x) (b • e ∘ c)) = joint_relation_ideal x c ∧ eval_eq_zero_of_mapped_theta_vanishing ℂ (a • e ∘ x) = differential_lie_comparison_reindex x ∧ eval_eq_zero_of_mapped_theta_vanishing ℂ (b • e ∘ c) = differential_lie_comparison_reindex c ∧
    trdeg_of_independent_coordinate_polynomials ℂ (Set.range (Sum.elim (a • e ∘ x) (b • e ∘ c))) = trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x ∪ exists_intermediate_field_with_indep_generators c) + 2 ∧ trdeg_of_independent_coordinate_polynomials ℂ (Set.range (a • e ∘ x)) = trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x) + 1 ∧ trdeg_of_independent_coordinate_polynomials ℂ (Set.range (b • e ∘ c)) = trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators c) + 1
def joint_relation_specialization_inequalities : Prop := holds_in_bounded_towers fun {ι κ _ _ _ _ _} x c => ∃ g ∉ joint_relation_ideal x c, ∀ (k : Type) [Field k] [Algebra ℂ k] (x' : ι → k) (c' : κ → k), x' ≠ 0 → c' ≠ 0 → joint_relation_ideal x c ≤ joint_relation_ideal x' c' → g ∉ joint_relation_ideal x' c' →
  trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x' ∪ exists_intermediate_field_with_indep_generators c') + trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators c) ≤ trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x ∪ exists_intermediate_field_with_indep_generators c) + trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators c') ∧ trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x' ∪ exists_intermediate_field_with_indep_generators c') + trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x) ≤ trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x ∪ exists_intermediate_field_with_indep_generators c) + trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x')
def analytic_extension_hypothesis : Prop := prime_power_residue_ring → joint_relation_scaling_criterion → joint_relation_specialization_inequalities
def polynomial_extension_criterion : Prop := ∀ d (C : PeriodGrowthBounds d) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : C.κ → Ω), 2 ≤ d → y ≠ 0 → C.J ≤ eval_eq_zero_of_mapped_theta_vanishing ℂ y → C.J ≤ differential_lie_comparison_reindex y ∧
  ∀ n, (∀ (σ : Ω ≃ₐ[ℂ] Ω) a (c : Ω), σ ∘ y = c • valuation_le_aeval_pow C.F a y → ∃ c' : Ω, c' ≠ 0 ∧ ⇑(σ ^ n) ∘ y = c' • valuation_le_aeval_pow C.F (a * n) y) ∧ valuation_le_aeval_pow C.F n y ≠ 0 ∧ C.J ≤ eval_eq_zero_of_mapped_theta_vanishing ℂ (valuation_le_aeval_pow C.F n y) ∧ NaturalScalarFamilyCondition (exists_intermediate_field_with_indep_generators (valuation_le_aeval_pow C.F n y)) (exists_intermediate_field_with_indep_generators y) ∧ NaturalScalarFamilyCondition (exists_intermediate_field_with_indep_generators y) (exists_intermediate_field_with_indep_generators (valuation_le_aeval_pow C.F n y)) ∧ ∀ a : Ω, valuation_le_aeval_pow C.F n (a • y) = a ^ d ^ n • valuation_le_aeval_pow C.F n y
def analytic_extension_condition_65 : Prop := ∀ N, (∀ S : Set (Fin (N + 1) → ℂ), ProperIntegralVariety S → ∀ o, (∃ y ∈ S, y o ≠ 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω),
    x o = 1 ∧ analytic_transition_condition x = S ∧ adjoin ℂ (Set.range x) = ⊤) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω), x ≠ 0 → ProperIntegralVariety (analytic_transition_condition x) ∧ trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x) + 1 = dim (analytic_transition_condition x) ∧
  RelationTerm (differential_lie_comparison_reindex x) (dim (analytic_transition_condition x)) ∧ (∀ P, P ∈ differential_lie_comparison_reindex x ↔ ∀ y ∈ analytic_transition_condition x, eval y P = 0) ∧ (∀ S, ProperIntegralVariety S → (∀ e (P : PadicComplexValuation _), P.IsHomogeneous e → (aeval x P = 0 ↔ ∀ y ∈ S, eval y P = 0)) → analytic_transition_condition x = S) ∧
  (∀ d (f : ProjectiveEndomorphismData ℂ N d) n, 2 ≤ d → f.cont_diff_at_complex_linear_apply^[n] '' analytic_transition_condition x = analytic_transition_condition (valuation_le_aeval_pow f.F n x)) ∧ ∀ o, x o = 1 → period_solution_locus (eval_eq_zero_of_mapped_theta_vanishing ℂ x) = {y ∈ analytic_transition_condition x | y o = 1} ∧ ∀ T,
    (T ∈ gen (eval_eq_zero_of_mapped_theta_vanishing ℂ x) → analytic_transition_condition x ⊆ closure (co T)) ∧ (point_set_relation (co T) (analytic_transition_condition x) ↔ ∃ᶠ y in gen (eval_eq_zero_of_mapped_theta_vanishing ℂ x), y ∈ co T)
def tagged_matrix_uniform_bound : Prop := ∀ N M, (∀ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ), irreducible_bicone_condition Z → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω),
    x ≠ 0 ∧ c ≠ 0 ∧ ArithmeticCompatibility x c = Z) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω), x ≠ 0 → c ≠ 0 → irreducible_bicone_condition (ArithmeticCompatibility x c) ∧
  trdeg_of_independent_coordinate_polynomials ℂ (exists_intermediate_field_with_indep_generators x ∪ exists_intermediate_field_with_indep_generators c) + 2 = dim (ArithmeticCompatibility x c) ∧ RelationTerm (joint_relation_ideal x c) (dim (ArithmeticCompatibility x c)) ∧ (∀ P, P ∈ joint_relation_ideal x c ↔ ∀ y ∈ ArithmeticCompatibility x c, eval y P = 0) ∧ (· ∘ Sum.inl) '' ArithmeticCompatibility x c = analytic_transition_condition x ∧ (· ∘ Sum.inr) '' ArithmeticCompatibility x c = analytic_transition_condition c
end Ana_100.T
