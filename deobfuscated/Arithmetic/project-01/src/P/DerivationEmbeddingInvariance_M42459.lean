import P.NumberFieldCoordinateConditions_M62711
import P.ExistsBihomogeneousCoordinates_M23913
import P.ExistsComputableThetaLevel_M91928
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1
open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module
open scoped ComplexOrder
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G]
structure DerivationEmbeddingInvariance (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
    (y : G → I → Q) : Prop where
  ex : ∃ ϑ, ThetaTransformationLaw Λ H ϑ ∧ (∀ z, ϑ z ≠ 0) ∧ ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
structure Base (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) : Prop where
  exists_kernel_vector_or_bounded_multiplier : PeriodPairCorrespondence Λ
  proj_comp_smul_add : ∃ (n : ℕ) (Λ' : _) (f : _ → Fin n → ℂ), Λ ≤ Λ' ∧ ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ' f
  exists_theta_mem_mul_with_smul_identity : ∀ a, ∃ z, (z, a) ∈ u
  ker : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0
  tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u
def EquivariantDomainMap {I' : Type} (y : G → I → Q) (y' : G → I' → Q) : Prop := ∀ η ≠ 0, ∀ η' ≠ 0,
  (∀ P : MvPolynomial (I ⊕ I') Q, (∀ a (n : ℕ) (c c' : Q), n ≠ 0 → n • a = 0 → P.eval (Sum.elim (c • y a) (c' • y' a)) = 0) →
    P.eval (Sum.elim η η') = 0) ↔ ∃ a, HomogeneousEliminationData η (y a) ∧ HomogeneousEliminationData η' (y' a)
end
def derivation_tower_condition (P : ∀ {g : ℕ} {G : Type} [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) → AddSubgroup ((Fin g → ℂ) × G) → Prop) :
    Prop := ∀ (g : ℕ) (G : Type) [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)), Base Λ u → P e Λ u

def differential_span_condition_2 : Prop := ∀ g, 0 < g → 9 * (1 + exists_ring_maps_with_nilpotent_images 1 g) * (exists_ring_maps_with_nilpotent_images 5 (ack 5 g) + ack 7 (8 * g)) ≤ ack 8 g ∧ 9 * ack 6 (g + 9) ^ 2 ≤ ack 7 g ∧
  ∀ d, 17 * ack 8 (ack 5 g + exists_ring_maps_with_nilpotent_images 1 g * d) ≤ ack 11 (g + d)
def general_type_finite_sup_condition : Prop := ∀ (E I I' J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [Fintype I']
  [Fintype J] (e : Q →+* ℂ) (α : E → I → ℂ) (β : E → I' → ℂ) (f : E → J → ℂ) (C : Set E), Differentiable ℂ α → Differentiable ℂ β →
  (∀ z, α z ≠ 0 ∧ β z ≠ 0) → Cone Set.univ f → IsCompact C →
  (∀ z, ∃ w ∈ C, ∃ c c' : ℂ, α z = c • α w ∧ β z = c • β w ∧ f z = c' • f w) →
    ∃ B : ℝ, ∀ z a b (s t : ℂ), α z = s • (e ∘ a) → β z = t • (e ∘ b) → |ht a - ht b| ≤ B
def height_symmetrization_error_bound : Prop := derivation_tower_condition fun {_ G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q), DerivationEmbeddingInvariance e Λ u H y →
  admissible_support_index (ht ∘ y) ∧ ∃ C, ∀ a, |ht (y a) + ht (y (-a)) - 2 * exists_ring_realization_of_stabilizer (ht ∘ y) a| ≤ C
def even_theta_height_comparison : Prop := derivation_tower_condition fun {_ G} _ e Λ u => ∀ (I₁ I₂ I : Type) [Fintype I₁] [Fintype I₂] [Fintype I] H₁ H₂ H (y₁ : G → I₁ → Q)
  (y₂ : G → I₂ → Q) (y : G → I → Q) (j k : ℕ), DerivationEmbeddingInvariance e Λ u H₁ y₁ → DerivationEmbeddingInvariance e Λ u H₂ y₂ → DerivationEmbeddingInvariance e Λ u H y → j • H₁ + H₂ = k • H →
    ∀ a, j * exists_ring_realization_of_stabilizer (ht ∘ y₁) a ≤ k * exists_ring_realization_of_stabilizer (ht ∘ y) a
def even_theta_number_field_differential_condition : Prop := derivation_tower_condition fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' ϑ (y : G → I → Q) (y' : G → I' → Q),
  ThetaTransformationLaw Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u) → DerivationEmbeddingInvariance e Λ u H' y' → EquivariantDomainMap y y'
def arithmetic_differential_hypothesis : Prop := ∀ (G I I' : Type) [AddCommGroup G] [Fintype I] [Fintype I'] (y : G → I → Q) (z : G → I' → Q) (s : Q ≃+* Q)
  (ρ : G ≃+ G), (∀ a, y a ≠ 0 ∧ z a ≠ 0) → (∀ a b, HomogeneousEliminationData (y a) (y b) → a = b) → EquivariantDomainMap y z → (∀ a, HomogeneousEliminationData (y (ρ a)) (s ∘ y a)) →
    (∀ S, is_algebraic_of_mem_adjoin_1 y S ⊆ is_algebraic_of_mem_adjoin_1 z S ∧ is_algebraic_of_mem_adjoin_1 y S ⊆ is_algebraic_of_mem_adjoin_1 (fun a => exists_ring_model_of_product_independence (z (ρ a)) (s ∘ z a)) S) ∧
      ((∀ a, IsOfFinAddOrder a → HomogeneousEliminationData (z (ρ a)) (s ∘ z a)) → ∀ a, HomogeneousEliminationData (z (ρ a)) (s ∘ z a))
structure TorusCoordinateRealization {h : ℕ} {T : Type} [AddCommGroup T] (e : Q →+* ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (x : T → FiniteRelationWitnesses (Fin h) 4 → Q)
    (τ : auxiliary_index_type (Fin h) →+ T) (ρ : T →+ V (Fin h) ⧸ BranchedFiberData h) : Prop where
  inj : Function.Injective ρ
  tor : ∀ a, ρ (τ a) = chain_of_injective_reindexing a
  val : ∀ t (v : V (Fin h)), ρ t = v → ∃ c : ℂ, exi_110 4 W v = c • (e ∘ x t)
  all : ∀ (v : V (Fin h)) (c : ℂ) η, exi_110 4 W v = c • (e ∘ η) → ∃ t, ρ t = v
def DifferentialWeierstrassCoordinates (P : ∀ {h : ℕ}, (Q →+* ℂ) → Matrix (Fin h) (Fin h) ℂ → (ℚ → Q) → (auxiliary_index_type (Fin h) → Q) → Prop) : Prop :=
  ∀ h e (W : Matrix (Fin h) (Fin h) ℂ) c ε θ, PadicComplexRealization e W c ε θ → P e W ε θ
def derivation_bound_principle (P : ∀ {h : ℕ} {T : Type} [AddCommGroup T], (T → FiniteRelationWitnesses (Fin h) 4 → Q) → (auxiliary_index_type (Fin h) → FiniteRelationWitnesses (Fin h) 4 → Q) →
    (auxiliary_index_type (Fin h) →+ T) → Prop) : Prop := DifferentialWeierstrassCoordinates fun e W ε θ => ∀ (T : Type) [AddCommGroup T] x τ ρ, TorusCoordinateRealization (T := T) e W x τ ρ → P x (exists_homogeneous_polynomial_over_algebra 4 ε θ) τ
def etale_solution_specialization_lift : Prop := DifferentialWeierstrassCoordinates fun e W ε θ => (∃ L, BlockNormalForm (exists_homogeneous_polynomial_over_algebra 4 ε θ) L) ∧ ∃ (T : Type) (_ : AddCommGroup T) (x τ ρ : _), TorusCoordinateRealization (T := T) e W x τ ρ
def homogeneous_elimination_and_addition_laws : Prop := derivation_bound_principle fun x ξ τ => (∀ a b, HomogeneousEliminationData (x a) (x b) → a = b) ∧ (∀ a, HomogeneousEliminationData (ξ a) (x (τ a))) ∧ (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (Set.range τ)) ∧
  ∀ L, BlockNormalForm ξ L → HomogeneousAdditionLaw x L
def generated_degree_bound_of_derivation : Prop := derivation_bound_principle fun x _ _ => GeneratedDegreeBound x
def Ari_100 {h : ℕ} (k : LevelFieldConditions) (ε : ℚ → Q) (θ : auxiliary_index_type (Fin h) → Q) (R : (Q ≃ₐ[k] Q) → ℕ → (auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h)) → Prop) : Prop :=
  ∀ (s : Q ≃ₐ[k] Q) (N : ℕ), N ≠ 0 → ∃ U, DualLieFrames.ContinuousAutomorphismLift ε θ s (32 * N) U ∧ (∀ a, 32 • a ∈ NondegenerateAdjointRepresentation _ → U a - a ∈ NondegenerateAdjointRepresentation _) ∧ R s N U
def automorphism_lift_equivariance : Prop := DifferentialWeierstrassCoordinates fun {h} _ _ ε θ => ∀ k, (Ari_100 k ε θ fun _ _ _ => True) → Gal_100 k (16 ^ h) (exists_homogeneous_polynomial_over_algebra 4 ε θ) ∧
  ∀ (s : Q ≃ₐ[k] Q) N U a, N ≠ 0 → DualLieFrames.ContinuousAutomorphismLift ε θ s (32 * N) U → (∀ a, 32 • a ∈ NondegenerateAdjointRepresentation _ → U a - a ∈ NondegenerateAdjointRepresentation _) → N • a ∈ NondegenerateAdjointRepresentation _ →
    s ∘ exists_homogeneous_polynomial_over_algebra 4 ε θ a = exists_homogeneous_polynomial_over_algebra 4 ε θ (U a)
def RelativelyClosedPullbackField {g h : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (C : ℕ) (y : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h)) : Prop :=
  ∃ N : Matrix _ _ ℂ, (∀ a, eve_101 W (chain_of_injective_reindexing (y a)) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing a)) ∧ ∀ a a' b b', eve_101 Ω a' = Complex.I • eve_101 Ω a →
    eve_101 W b = N *ᵥ eve_101 Ω a → eve_101 W b' = N *ᵥ eve_101 Ω a' → sym b' b ≤ C * sym a' a
def theta_number_field_differential_condition : Prop := DifferentialWeierstrassCoordinates fun {h} _ W ε θ => ∀ k : LevelFieldConditions, FiniteDimensional ℚ k → (Ari_100 k ε θ fun _ _ _ => True) →
  ∀ y : auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h), period_matrix_compatibility W W y → (∀ l ∈ NondegenerateAdjointRepresentation _, y l ∈ NondegenerateAdjointRepresentation _) →
    y ∈ AddSubgroup.closure {y' | RelativelyClosedPullbackField W W ((2 * finrank ℚ k) ^ ack 7 h) y' ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, y' l ∈ NondegenerateAdjointRepresentation _}

def even_theta_relations_condition_2 : Prop := ∀ g (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), PeriodPairCorrespondence Λ → H.PosDef →
  (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (weighted_product_bound H l l').im = n) → ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ), Adj_101 Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧
    (∀ a, N *ᵥ eve_101 Ω a ∈ Λ → a ∈ BranchedFiberData g) ∧ (∀ a ∈ BranchedFiberData g, N *ᵥ eve_101 Ω (n • a) ∈ Λ) ∧
    ∀ a b, sym a b = (weighted_product_bound H (N *ᵥ eve_101 Ω a) (N *ᵥ eve_101 Ω b)).im
def differential_height_condition_3 : Prop := ∀ (K : LevelFieldConditions) [NumberField K] (A : Abe_100 K) (e : Q →+* ℂ) (ε : ℚ → Q) g Ω (j : V (Fin g) →+ BoundedCoefficientFamily A e), (∀ t : ℚ, e (ε t) = ex t) → PeriodUniformization A Ω j →
  ∃ (M : Equ_100) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), X.Ω = Ω ∧ TorsionUniformization_1 A X π ∧ ∀ a, PairedCoreHypotheses.WittCoordinateLift.map A e rfl (π a) = j (chain_of_injective_reindexing a)
def infinite_place_condition : Prop := ∀ g h (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin h) (Fin h) ℂ) (N : Matrix (Fin h) (Fin g) ℂ), Adj_101 W →
  (∀ l ∈ Λ, ∃ b ∈ BranchedFiberData h, eve_101 W b = N *ᵥ l) → ∃ H ϑ, ThetaTransformationLaw Λ H ϑ ∧ (∀ z w b b', eve_101 W b = N *ᵥ z → eve_101 W b' = N *ᵥ w →
    (weighted_product_bound H z w).im = 16 * sym b b') ∧ ∀ z b, eve_101 W b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • exi_110 4 W b
def alg_of_size_of_invariant_siegel_quot : Prop := derivation_tower_condition fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (ϑ : _ → I → ℂ) (h_loc_19482 : _ → I' → ℂ) (y : G → I → Q),
  ThetaTransformationLaw Λ H ϑ → ThetaTransformationLaw Λ H' h_loc_19482 → (∀ z, ϑ z ≠ 0 ∧ h_loc_19482 z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) → (∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (η : _), h_loc_19482 z = c • (e ∘ η)) →
    ∀ z a, (z, a) ∈ u → ∃ (c : ℂ) (η : _), h_loc_19482 z = c • (e ∘ η)
def house_bound_condition : Prop := derivation_tower_condition fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q) (Γ : AddSubgroup G), DerivationEmbeddingInvariance e Λ u H y →
  ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧
    ∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ is_algebraic_of_mem_adjoin_1 y Γ) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U)
def parabolic_automorphism_condition : Prop := derivation_tower_condition fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H ϑ (y : G → I → Q) (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ),
  ThetaTransformationLaw Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) → (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) →
  n ≠ 0 → (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) → (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 y {a | ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U}) → U = ⊤

end CanonicalHeights_1
