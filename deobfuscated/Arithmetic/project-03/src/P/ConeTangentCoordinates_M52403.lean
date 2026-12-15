module
public import P.DifferentialExactness_M81153

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype Matrix

def coordinate_family_relation {ι K : Type} [Field K] (w : ι → K) (a : K) : Prop := a ≠ 0 ∧ a⁻¹ ∈ Subring.closure (Set.range w)

structure ConeTangentCoordinates {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) {ι K : Type} [Field K]
    (w : ι → K) (τ : Type) [DecidableEq τ] where
  point : 𝒞.θ ⊕ 𝒞.η → ι
  free : τ → 𝒞.θ
  tangent : τ → 𝒞.θ ⊕ 𝒞.η → ι
  frame : Fin g → 𝓗.E
  ν : Fin r → Fin g → ι
  u : (Fin k → 𝓗.E) → ι
  target : (Fin g → 𝓗.E) × 𝒞.Φ → ι
  relations : ∀ G ∈ 𝒞.I, aeval (w ∘ point) G = 0
  units : ∃ α f, coordinate_family_relation w (aeval (w ∘ point) (𝓗.U α * 𝒞.W f * 𝓗.D frame))
  isTangent : ∀ t, ConePolynomialSystem.HomogeneousOppositeMap 𝒞 (w ∘ point) (w ∘ tangent t)
  simple : ∀ c, ∃ P : MvPolynomial (Option τ) ℤ, let z := fun o : Option τ => w (point (.inl (o.elim c free)))
    aeval z P = 0 ∧ coordinate_family_relation w (aeval z (pderiv none P)) ∧
      ∀ t, aeval z (pderiv none P) * w (tangent t (.inl c)) + aeval z (pderiv (some t) P) = 0
  kernel : ∃ a, w (point (.inl a)) = 1 ∧
    ∀ i t e, ∑ j, w (ν i j) * 𝓗.conjugate_dual_list_criterion (w ∘ point) a (w ∘ tangent t) (frame j) e = 0
  split : ∀ i i', w (ν i (σ (.inl i'))) = if i = i' then 1 else 0
  u_eq : ∀ I, aeval (w ∘ point) (𝓗.D frame) ^ k * w (u I) = aeval (w ∘ point) (𝓗.D frame) * (Matrix.of fun i j =>
    Sum.elim (fun i => w ∘ ν i) (fun i => 𝓗.exists_torsion_scalar_translate (w ∘ point) frame (I i)) i (σ j)).det
  target_eq : ∀ q, w (target q) = aeval (w ∘ point) (𝓗.D q.1 * 𝒞.W q.2 ^ r)

def cone_coordinate_polynomial_condition : Prop := ∀ (𝒞 : Cone) (g r k b s : ℕ) (𝓗 : ConePolynomialSystem 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g) (ι K τ : Type)
  [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : ConeTangentCoordinates 𝓗 σ w τ), 𝓗.EquivariantRadialContraction →
    𝓗.IndexedCoordinateData b s → weighted_index_condition s (r * (𝒞.k₁ + 1)) (r * b) w (Λ.point ∘ .inl) Λ.u Λ.target

variable (G : ℕ → ℕ)

def number_field_evaluation_condition_4 : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [CharZero F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  independent_columns N col → 0 < k ∧ ∃ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 ∧
    Ψ.IsHomogeneous ((2 * card τ - 2) * k) ∧ ∀ I I' m, ∃ Q : MvPolynomial (τ → E × E) ℤ, Q.IsHomogeneous k ∧
      Bounded_1 (G s) Q ∧ factorial_smul_alternating_expansion N col I * factorial_smul_alternating_expansion N col I' * (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × E) F).coeff m = aeval (hilbert_growth_and_card_bound B H) Q

def tangent_coordinate_measure_condition : Prop := ∀ (s g N k : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialSystem 𝒞 g) (τ L L' : Type) [Fintype τ] [DecidableEq τ]
  [Nonempty τ] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (y : 𝒞.θ → L)
  (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀ (T : τ → 𝒞.θ) (v : τ → 𝒞.θ ⊕ 𝒞.η → L') (col : Fin k → τ × 𝓗.E), 𝓗.Sized_1 s → 𝓗.EquivariantRadialContraction →
  𝓗.Num_100 N s y x a₀ E₀ → (∀ t, ConePolynomialSystem.HomogeneousOppositeMap 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧
    ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0) →
  let A := fun e (q : τ × 𝓗.E) => 𝓗.conjugate_dual_list_criterion x a₀ (v q.1) e q.2
  independent_columns A col → k ≤ g ∧ 2 * logHeight (factorial_smul_alternating_expansion A col) + (k * (card τ - 1) - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    k * logHeight (pow_dvd_of_mem_sup_span (x ∘ .inl) fun t => v t ∘ .inl) + G s * finrank ℚ L'

def weighted_index_of_valuation_comparison : Prop := frobenius_derivation_aeval_formula → cone_coordinate_polynomial_condition
def evaluation_condition_of_lift : Prop := symmetric_span_nonsingularity → ∀ G G', Lift G G' → number_field_evaluation_condition_4 G'
def number_field_solution_bound : Prop := ∀ G G', Lift G G' → number_field_evaluation_condition_4 G → valuation_extension_condition_70 G'
def siegel_generator_of_lift : Prop := ∀ G G', Lift G G' → valuation_normalization_condition_11 G → valuation_extension_condition_70 G → tangent_coordinate_measure_condition G'
def cone_polynomial_condition_2 : Prop := cone_coordinate_polynomial_condition → ∀ G G', Lift G G' → GrowthDualityHypotheses G → scalar_tower_polynomial_relation_condition G → eventual_prime_scale_difference_bound G'
def cone_tangent_specialization_condition : Prop := ∀ G G', Lift G G' → GrowthDualityHypotheses G → tangent_coordinate_measure_condition G → eventual_prime_scale_difference_bound G → finite_place_condition_18 G → valuation_comparison_condition_46 G →
  SiegelGeneratorStep G'

end w_arith.AbelianHeights_1.GradedOperatorExpansion
