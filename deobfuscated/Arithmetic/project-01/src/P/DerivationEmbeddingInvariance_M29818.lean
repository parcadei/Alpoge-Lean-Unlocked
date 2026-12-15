import P.EtaleSolutionProductRatio_M43977

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set
open Fintype (card)
open DynamicalSetting_1 (base_field)
section differential_membership_iff
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
def ConvexEquivariantParametrization (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop :=
  ∀ O, DualDerivationBasis k O → ∀ π, siegel_uniformization_1 O π → EtaleSolution D O m (g * π ^ (m - m ⌈/⌉ μ O)) (w O)
def derivation_order_condition (D : σ → Derivation k K K) (m : ℕ) (g : K) : Prop := ConvexEquivariantParametrization D (fun _ => m) m (fun _ => 1) g
def TorsionUniformization_1 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) : Prop := ∀ n (x : Fin n → K), ∃ m > 0, ∃ g ≠ 0, ∀ a ∈ insert 1 (range x), ConvexEquivariantParametrization D μ m (fun _ => 1) (g * a) ∧ derivation_order_condition D m (g * a)
def theta_coordinate_data_condition (y : σ → K) (D : σ → K → K) {M n : ℕ} (x : Fin M → K) (m : ℕ) (s : Fin n → K) {b l : ℕ} (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → σ → K) (N : ℕ) : Prop :=
  insert 1 (range y) ⊆ range x ∧ (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (∀ j, X i * e i j ∈ range x) ∧ ∃ o, s o ≠ 0 ∧ (∀ j, X i * s j / s o ∈ range x) ∧
    s o = (∏ j, e i j) * ((Matrix.of fun a c => D a (h i c)).det / ∏ c, h i c) ^ m) ∧ map_aeval_eq_zero_of_ker_le k x ^ (l + 2 + N) ≤ map_aeval_eq_zero_of_ker_le k (X ^ (l + 2)) * map_aeval_eq_zero_of_ker_le k x ^ N
end differential_membership_iff
abbrev filtered_power_submodule (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] := ∀ (I L : Type) [Field L] [Algebra Ω L], (I → R →ₐ[Ω] L) → ValuationSubring L → ℕ
section
variable (k : Type) {Ω R L κ τ I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (μ : filtered_power_submodule Ω R) (t : τ → Ω) (y : κ → R)
def filtered_power_submodule.tendsto_of_flat_valuation_transfer : ValuationSubring R → ℕ := μ Unit R fun _ => .id Ω R
def embedding_representation_bound [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, OrthogonalTripotentDecomposition (k := k) (Z t y ι) D → ConvexEquivariantParametrization D (μ I L ι) m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
structure DerivationEmbeddingInvariance [Algebra k Ω] (D : κ → Derivation Ω R R) : Prop where
  inv : ∀ (I I' L L' : Type) [Field L] [Algebra Ω L] [Field L'] [Algebra Ω L'] [Fintype I] (ι : I → R →ₐ[Ω] L) (e : I' ≃ I) (α : L ≃ₐ[Ω] L') O, DerivationEmbeddingFamily ι →
    μ I' L' (fun i => (α : L →ₐ[Ω] L').comp (ι (e i))) O = μ I L ι (O.comap (α : L →+* L'))
  fin : ∃ (n : ℕ) (x : Fin n → R), ∀ O, DualDerivationBasis Ω O → (∀ i, x i ∈ O) → μ.tendsto_of_flat_valuation_transfer O = 1
  exi_138 : TorsionUniformization_1 D μ.tendsto_of_flat_valuation_transfer
  leading_exponent : ∀ m > 0, ∀ n (g : Fin n → R), (∀ i, ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer m (fun _ => 1) (g i) ∧ derivation_order_condition D m (g i)) → ∃ (l : ℕ) (b : Fin l → Ω),
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, embedding_family_condition k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, embedding_representation_bound k μ t y ι m c b (∏ i, ι i (g (J i)))
end
def field_tower_derivation_property (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → filtered_power_submodule Ω R → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D μ, extension_valuation_condition k Ω → IsTranscendenceBasis k t → OrthogonalTripotentDecomposition y D → GeometricReductionHypotheses Ω R → DerivationEmbeddingInvariance k μ t y D → p Ω R τ κ t y D μ
def intermediate_valuation_condition_7 : Prop := uniform_local_cover_condition fun k K _ _ _ _ _ _ _ D => ∀ μ m w, (∃ U : Submodule k K, ∀ g, g ∈ U ↔ ConvexEquivariantParametrization D μ m w g) ∧ (∀ g, PairedRepresentationBounds D m w g → ConvexEquivariantParametrization D μ m w g) ∧
  ∀ g, ConvexEquivariantParametrization D μ m w g → (∀ m' w' g', ConvexEquivariantParametrization D μ m' w' g' → ConvexEquivariantParametrization D μ (m + m') (fun O => w O * w' O) (g * g')) ∧ (∀ w' μ', (∀ O, w O ≤ w' O ∧ (μ' O = 0 ∨ 0 < μ O ∧ μ O ≤ μ' O)) → ConvexEquivariantParametrization D μ' m w' g) ∧
    ∀ n (x : Fin n → K), (∀ O, DualDerivationBasis k O → (∀ i, x i ∈ O) → μ O = 1) → PairedRepresentationBounds D m (fun O => w O * ht x O ^ m) g
def local_monomial_factorization_condition : Prop := uniform_local_cover_condition fun F K κ _ _ _ _ _ _ D => ∀ m > 0, ∀ s ≠ 0, derivation_order_condition D m s → ∀ O : ValuationSubring K, Over F O → ∃ (l : ℕ) (e : Fin l → K) (h : κ → K),
  (∀ j, e j ∈ O) ∧ (∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) ∧ s = (∏ j, e j) * (eval_complexity_bound D h / ∏ c, h c) ^ m
def embedding_product_combination_bound : Prop := uniform_local_cover_condition fun F K κ _ _ _ _ _ y D => ∀ m > 0, ∀ n (s : Fin n → K), s ≠ 0 → (∀ i, derivation_order_condition D m (s i)) → ideal_set_condition F (range s) →
  ∃ (M b l N c : ℕ) (x : Fin M → K) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (θ : K), theta_coordinate_data_condition (k := F) y (D ·) x m s X e h N ∧ adjoin F (range x) = ⊤ ∧
    θ ≠ 0 ∧ 0 < c ∧ (∀ i, θ * x i ∈ map_aeval_eq_zero_of_ker_le F s ^ c) ∧ ∀ i, ∀ d ≠ (0 : K), ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X i ^ A * (∏ j, e i j) ^ B * (MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ map_aeval_eq_zero_of_ker_le F x ^ A
def intermediate_valuation_condition_2 : Prop := lie_valuation_induction fun Ω R _ _ _ => ∀ M (x : Fin M → R), ∀ θ ≠ (0 : R), 1 ∈ range x → adjoin Ω (range x) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → ∃ c : ℕ, ∃ d ≠ (0 : R), ∀ l : ℕ, ∃ K : ℕ → Submodule Ω R, ProjectiveKobayashiChain (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ span Ω {θ ^ l} * map_aeval_eq_zero_of_ker_le Ω x ^ c) ∧ θ ^ l * d ∈ K 0
def scaled_expansion_embedding_bound : Prop := field_tower_derivation_property base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), embedding_family_condition_1 Ω ψ ∧ (∀ i, ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer m (fun _ => 1) (ψ i)) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), embedding_family_condition base_field Ω R (Λ × Fin r) fun _ _ _ _ _ ι => embedding_representation_bound base_field μ t y ι m c b (g • exists_integral_commutator_expansion ψ ι)
def nonvanishing_product_sum_embedding_bound : Prop := field_tower_derivation_property base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, ConvexEquivariantParametrization D μ.tendsto_of_flat_valuation_transfer m (fun _ => 1) (ψ i)) ∧
  ∀ n, embedding_family_condition base_field Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, embedding_representation_bound base_field μ t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
end UniformBounds_1
