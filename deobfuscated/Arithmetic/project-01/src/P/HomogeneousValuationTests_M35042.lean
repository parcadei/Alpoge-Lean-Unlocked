import P.IsForm_M79279

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 Matrix IntermediateField

namespace ProjectiveVarieties_1.B

section Defs
variable {N p : ℕ} {A L J : Type} [CommRing A] [Field L]

def coefficient_eval (G : J → is_polynomial_map N A) : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ →+* A :=
  eval₂Hom (Int.castRingHom A) fun u => (G u.1).coeff u.2

def polynomial_family_valuation_bound_1 (c : ℕ) (O : ValuationSubring L) (G : J → is_polynomial_map N L) : Prop := ∃ G₀ : J → is_polynomial_map N O, eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G₀ = G ∧ polynomial_map_family_condition c G₀

def field_tuple_condition_2 (n : ℕ) {Ω : Type} (R : Type) [Field Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω) : Prop :=
  ∃ (m : ℕ) (w : Fin m → R) (η : Fin n → R), adjoin Ω (Set.range w) = ⊤ ∧
    ∀ i, IsAlgebraic (Subring.closure (Set.range (algebraMap Ω R ∘ τ) ∪ Set.range η)) (w i)

def field_extension_parameter_condition (n p : ℕ) (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ (q : ℕ) (τ : Fin q → Ω), field_tuple_condition_2 n R τ → p ≤ q

end Defs

structure HomogeneousValuationTests (N c d : ℕ) (J : Type) where
  t : ℕ
  φ : Fin t → MvPolynomial (J × (Fin N →₀ ℕ)) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (G : J → is_polynomial_map N L), (∀ j, (G j).IsHomogeneous d) →
    (polynomial_family_valuation_bound_1 c O G ↔ (∀ j α, (G j).coeff α ∈ O) ∧ ∃ l, O.valuation (coefficient_eval G (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (G : J → GeneratedDegreeBound N) (R : ℝ), (∀ j, (G j).IsHomogeneous d) → 1 ≤ R →
    (∀ j α, ‖(G j).coeff α‖ ≤ R) → ∀ x ∈ con_100 G, ‖x‖ = 1 → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
      ‖coefficient_eval G (φ l)‖ ≤ B * R ^ e * ‖eval x (row_100 G ι κ)‖

def homogeneous_valuation_tests_nonempty : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J], Nonempty (HomogeneousValuationTests N c d J)

def homogeneous_test_iterate_bound : Prop := ∀ (N n d u u' : ℕ) (J : Type) [Fintype J] (e : HomogeneousValuationTests N (N - (n + 1)) d J), ∃ u₁ : ℕ,
  forall_compatible_differential_affine_models fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (G : J → is_polynomial_map N A) G'
    (P : CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e', l, S⟩ A), WeightedCoordinateComparison (J' := J') k u u' θ ϑ ν G G' P → ∃ B : ℝ,
    ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ →
      (∀ m α, ‖φ ((G m).coeff α)‖ ≤ R ∧ ∀ i, ‖∑ a, v i a * φ (δ a ((G m).coeff α))‖ ≤ ρ) →
      ‖coordinate_condition_iterate ϑ δ G' P φ v‖ * ‖φ (coefficient_eval G (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖coordinate_condition_iterate ϑ δ G' P φ ![]‖

def valuation_space_condition_1 : Prop := forall_compatible_differential_affine_models fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (e : HomogeneousValuationTests σ.N (σ.N - (σ.n + 1)) σ.d J) (G G₂ : J → is_polynomial_map σ.N A) (G' : J' → is_polynomial_map σ.N' A) (P P₂ : CompatibleCoordinateModel σ A)
  (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), WeightedCoordinateComparison k u u' θ ϑ ν G G' P → WeightedCoordinateComparison k u u' θ ϑ ν G₂ G' P₂ →
  indexed_valuation_condition J ϑ → compatible_model_relation G' P P₂ → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ j α, (G₂ j).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((G₂ j).coeff α) ∈ C) → ∀ β, a β ∈ C) ∧
      directional_valuation_estimate ϑ ν δ G' P M a (coefficient_eval G₂ (e.φ t) ^ u')

def weighted_coordinate_iterate_norm_bound : Prop := differential_system_condition_3 fun N n d p E J H _ _ _ τ δ G => ∀ [Algebra Alg_100 ℂ], ∃ (N' d' r q e q' u u' : ℕ) (l : _) (S : _)
  (c : ℝ) (θ : reindexed_weighted_element N' (Fin q')) (ϑ : indexed_valuation_space ⟨N, n, d, N', d', r, q, e, l, S⟩ (Fin q')) (ν : _) (G' : Fin q' → is_polynomial_map N' E),
  IntertwinerKernelBounds (r * n) d' 0 0 c θ ∧ polynomial_family_bounds (r * n) d' 0 0 G' ∧ indexed_valuation_condition J ϑ ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ)
    (A : Subalgebra Alg_100 E) (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation Alg_100 A A)
    (G₀ : Option H → J → is_polynomial_map N A) (G₁ : Fin q' → is_polynomial_map N' A) (P : Option H → CompatibleCoordinateModel ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ),
    (fun i => (τ₁ i : E)) = τ ∧ DifferentialAffineModel τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧
    eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) G₁ = G' ∧ (∀ h, eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E) (G₀ h) = G h ∧ WeightedCoordinateComparison Alg_100 u u' θ ϑ ν (G₀ h) G₁ (P h) ∧
      compatible_model_relation G₁ (P none) (P h)) ∧ ∀ φ : A →ₐ[Alg_100] ℂ, ‖coordinate_condition_iterate ϑ δ₁ G₁ (P none) φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def derivation_test_integral_columns : Prop := differential_system_condition_3 fun N n _ p E J _ _ _ _ τ δ G => 0 < p →
  (∀ h (D : Derivation Alg_100 E E), (∀ j α, D ((G h j).coeff α) = 0) → D = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over Alg_100 O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O) ∧
    ∀ h, polynomial_family_valuation_bound_1 (N - (n + 1)) O (G h) → ∃ (α : Fin p → J × (Fin N →₀ ℕ)) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((G h (α b).1).coeff (α b).2)) = 1 ∧
        ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O

def field_extension_transfer (Q : ∀ (E Ω R R' : Type) [Field E] [Field Ω] [Field R] [Field R'] [Algebra E Ω] [Algebra E R] [Algebra Ω R'],
    Prop) : Prop := ∀ (E Ω R R' : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R'), UniformBounds_1.extension_valuation_condition E R → compatible_field_maps (algebraMap E Ω) j → Q E Ω R R'

def Spec : Prop := field_extension_transfer fun E Ω R R' _ _ _ _ _ _ _ => ∀ (ι κ : Type) [Finite ι] [Finite κ] (x : ι → R')
  (U : κ → Set ι), (∀ u, adjoin Ω (x '' U u) = ⊤) → ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (σ : B →ₐ[E] E),
    T ⊆ B → ∃ x' : ι → R, (∀ u, adjoin E (x' '' U u) = ⊤) ∧ ∀ P : MvPolynomial ι B,
      eval₂ ((algebraMap Ω R').comp (B.val : B →+* Ω)) x P = 0 → eval₂ ((algebraMap E R).comp (σ : B →+* E)) x' P = 0

def field_extension_and_tuple_algebraicity : Prop := field_extension_transfer fun E Ω R R' _ _ _ _ _ _ _ => ∀ (n p : ℕ), (field_extension_parameter_condition n p E R ↔ field_extension_parameter_condition n p Ω R') ∧
  ∀ τ : Fin p → Ω, field_extension_parameter_condition n p E R → field_tuple_condition_2 n R' τ → ∀ a, IsAlgebraic E (τ a)

def homogeneous_test_restricted_valuation_condition : Prop := ∀ (n p : ℕ) (E Ω R' : Type) [Field E] [CharZero E] [Field Ω] [Field R'] [Algebra E Ω] [Algebra Ω R']
  (τ : Fin p → E), Algebra.trdeg Ω R' = n → field_tuple_condition_2 n R' (algebraMap E Ω ∘ τ) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
    (j : R →+* R'), UniformBounds_1.extension_valuation_condition E R ∧ compatible_field_maps (algebraMap E Ω) j ∧ field_tuple_condition_2 n R τ ∧ (GT.GeneralType_1 Ω R' → GT.GeneralType_1 E R)

def polynomial_coordinate_height_comparison : Prop := ∀ (n : ℕ) (K R R' : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] (j : R →+* R'), UniformBounds_1.extension_valuation_condition K R → UniformBounds_1.GeometricReductionHypotheses K R → Algebra.trdeg K R = n →
  compatible_field_maps (algebraMap K (AlgebraicClosure K)) j → ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent ℚ τ ∧
    field_tuple_condition_2 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ field_extension_parameter_condition n p (AlgebraicClosure K) R'

def field_tower_of_compatible_maps : Prop := ∀ (n p : ℕ) (E Ω R R' : Type) [Field E] [Algebra Alg_100 E] [Field Ω] [IsAlgClosed Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R') (τ : Fin p → E), UniformBounds_1.extension_valuation_condition Alg_100 E →
  IsTranscendenceBasis Alg_100 τ → UniformBounds_1.GeometricReductionHypotheses E R → Algebra.trdeg E R = n → compatible_field_maps (algebraMap E Ω) j → field_extension_parameter_condition n p Ω R' →
    tower_embedding_algebraicity_condition E R

def derivation_sum_mem_valuation_subring : Prop := ∀ (N n d p : ℕ) (E L R J H : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field L] [CharZero L]
  [Algebra E L] [Field R] [Algebra E R] [Fintype J] [Fintype H] [Nonempty H] (τ : Fin p → E) (G : H → J → is_polynomial_map N E)
  (x : H → Fin N → R), 0 < p → IsTranscendenceBasis ℚ τ → Algebra.trdeg E R = n → GT.GeneralType_1 E R → field_extension_parameter_condition n p E R →
  (∀ h, polynomial_family_bounds n d 0 0 (G h) ∧ polynomial_family_condition_at (G h) (x h)) → ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧
    ∀ O : ValuationSubring L, Over ℚ O → (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (algebraMap E L (τ a)) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), algebraMap E L (tendsto_of_flat_valuation_transfer τ i) * sum_bilinear_columns_mul_transpose π (fun t => M' (I t)) ∈ O) ∧
      ∀ h (D : Fin m → Derivation ℚ L L), polynomial_family_valuation_bound_1 (N - (n + 1)) O (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap E L) (G h)) →
        (∀ t j α, D t (algebraMap E L ((G h j).coeff α)) ∈ O) →
          ∀ i, algebraMap E L (tendsto_of_flat_valuation_transfer τ i) * sum_bilinear_columns_mul_transpose π (fun t a => D t (algebraMap E L (τ a))) ∈ O

def intermediate_field_transfer (Q : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (_ : IntermediateField ℚ Ω),
    Prop) : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] (p : ℕ)
  (τ : Fin p → K) (E : IntermediateField ℚ Ω), UniformBounds_1.extension_valuation_condition ℚ K → AlgebraicIndependent ℚ τ →
  (∀ z, z ∈ E ↔ IsAlgebraic (adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) z) → Q K Ω E

def derivation_maps_subring_into_valuation_ring : Prop := intermediate_field_transfer fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ), UniformBounds_1.is_valuation_minimal ℚ (O.comap (algebraMap K Ω)) u i → (E : Set Ω) ⊆ O ∨ ∃ (q : ℕ) (w : Fin q → Ω) (θ : Ω)
    (V : Subring E) (χ : Polynomial (MvPolynomial (Fin q) V)) (ev : MvPolynomial (Fin q) V →+* Ω),
    ev = eval₂Hom ((E.val : E →+* Ω).comp V.subtype) w ∧ IsTranscendenceBasis E w ∧ (∀ a : V, ((a : E) : Ω) ∈ O) ∧
    (∀ P, O.valuation (ev P) < 1 ↔ ∀ α, O.valuation ((P.coeff α : E) : Ω) < 1) ∧ (∀ j, w j ∈ O) ∧ χ.Monic ∧
    Irreducible (χ.map (map V.subtype)) ∧ χ.eval₂ ev θ = 0 ∧ O.valuation (χ.derivative.eval₂ ev θ) = 1 ∧
    (∀ s : K, algebraMap K Ω s ∈ O → ∃ a b : Polynomial (MvPolynomial (Fin q) V), O.valuation (b.eval₂ ev θ) = 1 ∧
      algebraMap K Ω s * b.eval₂ ev θ = a.eval₂ ev θ) ∧ ∀ D : Derivation ℚ Ω Ω,
      UniformBounds_1.weighted_witt_matrix_condition D O (Set.range (algebraMap K Ω)) → ∀ a : V, D ((a : E) : Ω) ∈ O

def valuation_level_condition : Prop := intermediate_field_transfer fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ) (B : Subalgebra E Ω) (ι : Type) [Finite ι] (s : ι → B), B.FG →
  UniformBounds_1.is_valuation_minimal ℚ (O.comap (algebraMap K Ω)) u i → (∀ a, (s a : Ω) ∈ O ∧ (s a : Ω) ∈ Set.range (algebraMap K Ω)) →
    ∃ φ : B →ₐ[E] E, ∀ a, (φ (s a) : Ω) ∈ O ∧
      ∀ D : Derivation ℚ Ω Ω, UniformBounds_1.weighted_witt_matrix_condition D O (Set.range (algebraMap K Ω)) → D (φ (s a) : Ω) ∈ O

def valuation_descent : Prop := intermediate_field_transfer fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (A : Subalgebra ℚ K)
  [IsFractionRing A K] (z : σ → K) (D : σ → Derivation ℚ K K) (D' : σ → Derivation ℚ Ω Ω) (B : Subalgebra E Ω) (ι : Type)
  [Finite ι] (s : ι → B), A.FG → B.FG → UniformBounds_1.OrthogonalTripotentDecomposition z D → (∀ b, ∀ a ∈ A, D b a ∈ A) →
  (∀ b a, D' b (algebraMap K Ω a) = algebraMap K Ω (D b a)) → (∀ a, (s a : Ω) ∈ algebraMap K Ω '' A) →
    ∃ (q : ℕ) (φ : Fin q → B →ₐ[E] E), ∀ c : Ω, (∀ (O : ValuationSubring Ω) h, algebraMap K Ω '' A ⊆ O →
      (∀ a, (φ h (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ h (s a) : Ω) ∈ O) → c ∈ O) →
        ∀ O : ValuationSubring Ω, algebraMap K Ω '' A ⊆ O → c ∈ O

def valuation_cover_by_derivation_stable_algebras : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (T : Set K), T.Finite →
  adjoin k T = ⊤ → ∃ (q P : ℕ) (A : Fin q → Subalgebra k K) (z : Fin q → Fin P → K)
    (D : Fin q → Fin P → Derivation k K K), (∀ ν, (A ν).FG ∧ T ⊆ A ν ∧ UniformBounds_1.OrthogonalTripotentDecomposition (z ν) (D ν) ∧
      ∀ i, z ν i ∈ A ν ∧ (z ν i)⁻¹ ∈ A ν ∧ ∀ a ∈ A ν, D ν i a ∈ A ν) ∧
    ∀ O : ValuationSubring K, Over k O → T ⊆ O → ∃ ν, (A ν : Set K) ⊆ O

def valuation_representation_condition : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (p m P : ℕ)
  (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) (π : (Fin m → Fin p) → L) (z : Fin P → K)
  (D : Fin P → Derivation ℚ K K), AlgebraicIndependent ℚ τ → UniformBounds_1.OrthogonalTripotentDecomposition z D → (∀ i, z i ∈ Z ∧ algebraMap K L (z i) ∈ O) →
  (∀ i (I : Fin m → Fin P), algebraMap K L (tendsto_of_flat_valuation_transfer τ i) * sum_bilinear_columns_mul_transpose π (fun t a => algebraMap K L (D (I t) (τ a))) ∈ O) →
    log_derivation_matrix_integrality ℚ O Z τ π

def valuation_unit_test_condition : Prop := ∀ (N n d : ℕ) (K R R' J ι : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] [Fintype J] [Finite ι] (y : ι → K) (G : J → is_polynomial_map N K) (x : Fin N → R) (j : R →+* R'),
  adjoin ℚ (Set.range y) = ⊤ → polynomial_family_bounds n d 0 0 G → polynomial_family_condition_at G x → Algebra.trdeg K R = n → UniformBounds_1.GeometricReductionHypotheses K R →
  GT.GeneralType_1 K R → compatible_field_maps (algebraMap K (AlgebraicClosure K)) j → ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K),
    AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧ field_tuple_condition_2 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ ∀ O : ValuationSubring K,
      Over ℚ O → valuation_subring_expansion_condition ℚ O {z | (∀ i, y i ∈ O) ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) O G → O.valuation z = 1} τ π

end ProjectiveVarieties_1.B
