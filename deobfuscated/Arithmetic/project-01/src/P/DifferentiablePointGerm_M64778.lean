import P.TrivialPolynomialReduction_M69148
import P.NumberFieldCoordinateConditions_M69038

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

structure DifferentialGenericPoint {N n : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] (G : J → is_polynomial_map N E) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R) : Prop where
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : DifferentialCoordinateSystem G x
  one : x l = 1
  top : IntermediateField.adjoin E (Set.range x) = ⊤
  frame : UniformBounds_1.OrthogonalTripotentDecomposition (x ∘ S) D

def Irred_1 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : matrix_coordinate_polynomial s N K), cone_transform_condition n d a b F →
  IntegralProjectiveFamily n d a b (eval_eq_zero_of_mapped_theta_vanishing d F)

def specialized_root_with_unit_values : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → is_polynomial_map N E),
  (∀ j, (G j).IsHomogeneous d) → IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (gen G)) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R), DifferentialGenericPoint G l S x D

def uniform_derivation_condition (Q : ∀ (N n _d : ℕ) (E R J : Type) [Field E] [Field R] [Algebra E R] (_ : J → is_polynomial_map N E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin N → R) (_ : Fin n → Derivation E R R), Prop) : Prop :=
  ∀ (N n d : ℕ) (E R J : Type) [Field E] [CharZero E] [Field R] [Algebra E R] [Fintype J] (G : J → is_polynomial_map N E) l S
    (x : Fin N → R) D, (∀ j, (G j).IsHomogeneous d) → DifferentialGenericPoint G l S x D → Q N n d E R J G l S x D

def geometric_reduction_of_integral_family : Prop := uniform_derivation_condition fun _ n d E R _ _ _ _ G _ _ _ _ => ∀ a b, IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (gen G)) → UniformBounds_1.GeometricReductionHypotheses E R

def etale_solutions_and_general_type : Prop := uniform_derivation_condition fun N n _ E R _ _ _ _ G l S x D => ∀ a b e γ, ExponentialIntegrabilityBounds n a b e (gen G) γ →
  (∀ (k : ℕ) (f : is_polynomial_map N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
    UniformBounds_1.EtaleSolution D O (a * k) (aeval x f / aeval x (recursive_weight_bound γ l S) ^ k) 1) ∧ (0 < a → 0 < b → GT.GeneralType_1 E R)

def subalgebra_transfer_condition (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Subalgebra k L), Prop) : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L], B.FG → Q k L B

def valuation_extension_condition_214 : Prop := subalgebra_transfer_condition fun _ L _ _ _ B => Module.Finite B (integralClosure B L)

def valuation_extension_condition_34 : Prop := subalgebra_transfer_condition fun k L _ _ _ B => ∀ D : Derivation k L L, (∀ x ∈ B, D x ∈ B) →
  ∀ x, IsIntegral B x → IsIntegral B (D x)

def DifferentiablePointGerm : Prop := subalgebra_transfer_condition fun k L _ _ _ B => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : σ → Derivation k L L) (m : ℕ)
  (g : L), (∀ i, ∀ x ∈ B, D i x ∈ B) → UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) g → IsIntegral B g

def Integral : Prop := ∀ (N n d a b e q m : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L]
  [Algebra k L] [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → is_polynomial_map N A)
  (γ : map_111 N n a A) (l : Fin N) (S : Fin n → Fin N) (t : T → L) (y : Fin q → L) (x : I → Fin N → L)
  (D : T ⊕ I × Fin n → Derivation k L L) (g : L), (∀ j, (G j).IsHomogeneous d) → ExponentialIntegrabilityBounds n a b e (gen G) γ →
  (∀ i, power_series_evaluation_condition (gen G) φ (x i) ∧ x i l = 1) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ Set.range fun u : I × Fin N => x u.1 u.2) = ⊤ →
  UniformBounds_1.OrthogonalTripotentDecomposition (Sum.elim t fun u => x u.1 (S u.2)) D → UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) g →
    ∀ (O : ValuationSubring L) (l' : I → Fin N), Over k O → (∀ i, y i ∈ O) →
      (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) →
        g ^ a * (∏ i, eval₂ φ (x i) (recursive_weight_bound γ l S) / x i (l' i) ^ b) ^ m ∈ O

def homogeneous_representation_of_paired_bounds : Prop := uniform_derivation_condition fun N n _ E _ _ _ _ _ G l S x D => ∀ a b e γ, 0 < a → 0 < b →
  polynomial_map_family_bound (N - (n + 1)) G → ExponentialIntegrabilityBounds n a b e (gen G) γ → ∃ k₀, ∀ k ≥ k₀, ∀ g, UniformBounds_1.PairedRepresentationBounds D (a * k) (fun _ => 1) g →
    ∃ f : is_polynomial_map N E, f.IsHomogeneous (b * k) ∧ aeval x f = g * aeval x (recursive_weight_bound γ l S) ^ k

def rational_exponent_condition : Prop := ∀ (s N n d a b : ℕ) (k E R : Type) [Field k] [CharZero k] [Field E] [Field R] [Algebra k E]
  [Algebra E R] (F F' : matrix_coordinate_polynomial s N E) (l l' : Fin N) (S S' : Fin n → Fin N) (x x' : Fin N → R) D D' (δ : Derivation k E E),
  0 < a → 0 < b → cone_transform_condition n d a b F → cone_transform_condition n d a b F' → DifferentialGenericPoint (exists_ratio_generators d F) l S x D → DifferentialGenericPoint (exists_ratio_generators d F') l' S' x' D' →
    derive_matrix_polynomial δ F = 0 → ∃ Y, derive_matrix_polynomial δ F' = transform_matrix_polynomial Y F'

def compatible_field_maps {E R Ω R' : Type} [Field E] [Field R] [Field Ω] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (j : R →+* R') : Prop := (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ c)) ∧
  IntermediateField.adjoin Ω (Set.range j) = ⊤ ∧ Algebra.trdeg Ω R' = Algebra.trdeg E R

def SemilinearNormComparison : Prop := ∀ (E R : Type) [Field E] [CharZero E] [Field R] [Algebra E R] (r : ℕ) (ψ : Fin r → R),
  UniformBounds_1.GeometricReductionHypotheses E R → UniformBounds_1.embedding_family_condition_1 E ψ → ∃ s₀, ∀ (L Ω I : Type) [Field L] [Algebra E L] [Field Ω] [Fintype I]
    (ι : I → R →ₐ[E] L) (i j : L →+* Ω) (g : Matrix (Fin r) (Fin r) Ω), s₀ ≤ Fintype.card I → UniformBounds_1.DerivationEmbeddingFamily ι → g.det ≠ 0 →
    (∀ z, ∃ c : Ω, (fun u => j (ι z (ψ u))) = c • g.mulVec fun u => i (ι z (ψ u))) →
      ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' j' : R →+* R'),
        compatible_field_maps (i.comp (algebraMap E L)) i' ∧ compatible_field_maps (j.comp (algebraMap E L)) j'

def intermediate_field_valuation_condition_3 : Prop := uniform_derivation_condition fun _ _ _ E R _ _ _ _ G l S x _ => ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R']
  (φ : E →+* Ω) (j : R →+* R'), UniformBounds_1.GeometricReductionHypotheses E R → compatible_field_maps φ j → ∃ D', DifferentialGenericPoint (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) l S (j ∘ x) D'

def tower_embedding_algebraicity_condition (E R : Type) [Field E] [Field R] [Algebra Alg_100 E] [Algebra E R] : Prop := ∀ (r : ℕ) (ψ : Fin r → R),
  UniformBounds_1.embedding_family_condition_1 E ψ → ∃ s₀, UniformBounds_1.embedding_family_condition Alg_100 E R (Fin s₀ × Fin r) fun L _ _ _ _ ι =>
    ∀ w : E, IsAlgebraic (UniformBounds_1.Φ Alg_100 ψ ι) (algebraMap E L w)

def valuation_transfer_condition_1 : Prop := valued_matrix_condition_3 fun _ N n d _ _ _ E _ _ _ _ F => ∀ (R : Type) [Field R] [Algebra E R] (l : Fin N)
  (S : Fin n → Fin N) (x : Fin N → R) D, DifferentialGenericPoint (exists_ratio_generators d F) l S x D → UniformBounds_1.GeometricReductionHypotheses E R → tower_embedding_algebraicity_condition E R

def valuative_descent_condition_1 : Prop := ∀ (k K ι κ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] (z : ι → K) (w : κ → K),
  (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) → ∃ (P : MvPolynomial ι k) (l : ℕ), 0 < l ∧
    aeval z P ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O → O.valuation (aeval z P) * UniformBounds_1.ht w O ≤ UniformBounds_1.ht z O ^ l

def intermediate_field_valuation_comparison_1 : Prop := UniformBounds_1.derivation_tower_condition Alg_100 fun E R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => tower_embedding_algebraicity_condition E R → ∀ (q κ : ℕ) (w : Fin q → E),
  ∃ (r M : ℕ) (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra Alg_100 L) (_ : IsScalarTower Alg_100 E L)
    (ι : Fin r → R →ₐ[E] L) (s : L), 0 < M ∧ UniformBounds_1.DerivationEmbeddingFamily ι ∧ s ≠ 0 ∧ ∀ D, UniformBounds_1.OrthogonalTripotentDecomposition (k := Alg_100) (UniformBounds_1.Z t y ι) D →
      ∀ i, UniformBounds_1.PairedRepresentationBounds D M (fun _ => 1) (s * (algebraMap E L (tendsto_of_flat_valuation_transfer w i) ^ κ) ^ M)

def LocalPeriodChart : Prop := UniformBounds_1.uniform_local_cover_condition fun k L σ _ _ _ _ _ _ D => ∀ (M : ℕ) (s : L), 0 < M → ∃ (L' : Type) (_ : Field L')
  (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (D' : σ → Derivation k L' L') (ω : L'),
    FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s ∧ (∀ i x, D' i (algebraMap L L' x) = algebraMap L L' (D i x)) ∧
      ∀ h : L, UniformBounds_1.PairedRepresentationBounds D M (fun _ => 1) (s * h ^ M) → Regular_1 D' (ω * algebraMap L L' h)

end ProjectiveVarieties_1
