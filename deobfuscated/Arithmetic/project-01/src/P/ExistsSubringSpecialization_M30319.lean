import P.NumberFieldCoordinateConditions_M32467
import P.PointTransferHypotheses_M27466

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces_1 IntermediateField ProjectiveVarieties_1.B ProjectiveVarieties_1.ShafarevichVarieties_2

namespace ProjectiveVarieties_1.D

def exi_118 {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal (is_polynomial_map N A)) : Ideal (is_polynomial_map N A) :=
  (exists_nsmul_mem_lattice_span (J.map (map (residue A)))).comap (map (residue A))

def polynomial_ideal_transfer_condition (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (is_polynomial_map N K))
    (_ : Ideal (is_polynomial_map N O)), Prop) : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K)
  (I : Ideal (is_polynomial_map N K)), IntegralProjectiveFamily n d a b I → FiberwisePrimePresentation n (I.comap (map O.subtype)) → Q N n d a b K O I (I.comap (map O.subtype))

def specialization_valuation_extension_condition : Prop := ∀ (N m : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (I : Ideal (is_polynomial_map N K)),
  (∃ G : Fin (bounded_family_indices N m).card → is_polynomial_map N O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : is_polynomial_map N K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : is_polynomial_map N O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : is_polynomial_map N O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀

def homogeneous_representatives_mod_ideal : Prop := polynomial_ideal_transfer_condition fun N _ _ _ _ K _ O I J => I.IsPrime ∧ (exi_118 J).IsPrime ∧ (∀ l, X l ∉ exi_118 J) ∧ ∃ e,
  ∀ (f : is_polynomial_map N K) (m : ℕ), e ≤ m → f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : is_polynomial_map N O), f₀.IsHomogeneous m ∧
    f₀ ∉ exi_118 J ∧ f - C c * map O.subtype f₀ ∈ I

def system_label_condition : Prop := ∀ (N : ℕ) (A k : Type) [CommRing A] [IsLocalRing A] [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 →
  ∃ (k' : Type) (_ : Field k') (φ' : ResidueField A →+* k') (x' : Fin N → k'), x' ≠ 0 ∧ ∀ (f : is_polynomial_map N A) (m : ℕ),
    f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0

def valuation_elimination_condition : Prop := W.indexed_ideal_predicate_condition fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → is_polynomial_map N O),
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) → polynomial_map_family_condition (N - (n + 1)) G ∧
    ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) x, power_series_evaluation_condition (gen G) (φ.comp (residue O)) x → power_series_evaluation_condition J (φ.comp (residue O)) x

def polynomial_family_bound_of_fiberwise_presentation : Prop := ∀ (N n : ℕ) (k J : Type) [Field k] [Fintype J] (I : Ideal (is_polynomial_map N k)) (G : J → is_polynomial_map N k), FiberwisePrimePresentation n I →
  (∀ j, G j ∈ I) → polynomial_map_family_condition (N - (n + 1)) G → (∀ (k' : Type) [Field k'] (φ : k →+* k') x, power_series_evaluation_condition (gen G) φ x → power_series_evaluation_condition I φ x) →
    polynomial_map_family_bound (N - (n + 1)) G ∧ exists_nsmul_mem_lattice_span (gen G) = exists_nsmul_mem_lattice_span I

def ideal_equality_of_residue_equality : Prop := polynomial_ideal_transfer_condition fun N _ _ _ _ _ _ O _ J => ∀ (q D : ℕ) (G : Fin q → is_polynomial_map N O),
  (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) → exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (residue O) G)) = exists_nsmul_mem_lattice_span (J.map (map (residue O))) → exists_nsmul_mem_lattice_span (gen G) = J

def exists_exponential_integrability_bounds : Prop := polynomial_ideal_transfer_condition fun N n d a b _ _ O _ J => ∀ (q : ℕ) (G : Fin q → is_polynomial_map N O),
  (∀ j, (G j).IsHomogeneous d) → polynomial_map_family_condition (N - (n + 1)) G → exists_nsmul_mem_lattice_span (gen G) = J → ∃ e γ, ExponentialIntegrabilityBounds n a b e J γ

def uniform_projective_family_and_good_reduction : Prop := ∀ N d : ℕ, ∃ D, ∀ (n a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (is_polynomial_map N K)),
  IntegralProjectiveFamily n d a b I → IntegralProjectiveFamily n D a b I ∧ ∀ O : ValuationSubring K, exists_move_with_fiberwise_prime_comap n O I → GoodReduction_1 n D a b O I

def polynomial_encoding_of_scaled_matrix_action : Prop := ∀ s N c d : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (relation_monomials s N d) ℚ)
  (a : relation_monomials s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ relation_monomials s N d) ℚ), DensePolynomialAction a ψ (rational_block_set N 1) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : relation_monomials s N d → K), (∀ O, Num_100 ψ O y ↔ iterated_derivative_bound c d O (sum_relation_monomials y)) ∧ ∀ γ,
      sum_relation_monomials (eventually_analytic_orbit_relation a γ y) = C (γ (.inr (0, 0))) * matrix_action_on_polynomial (Matrix.of fun i j => γ (.inl (i, j))) (sum_relation_monomials y)

def matrix_orbit_membership_specialization : Prop := ∀ (s N d p : ℕ) (E : Type) [Field E] [CharZero E] (x : relation_monomials s N d → E) (τ : Fin p → E)
  (g : GL (Fin N) (AlgebraicClosure E)) (u₀ : MvPolynomial (relation_monomials s N d) ℚ) (w : Fin p → MvPolynomial (relation_monomials s N d) ℚ),
  adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, wit_100 (algebraMap E (AlgebraicClosure E) ∘ τ) ((matrix_action_on_polynomial g.val (map (algebraMap E _) (sum_relation_monomials x))).coeff α)) →
    ∃ u : MvPolynomial (relation_monomials s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
      ∃ c : Finset (matrix_coordinate_polynomial s N Ω), ∀ y, WeightFiltrationSplitting x y → aeval y (u * u₀) ≠ 0 → (∀ a, v a = aeval y (w a) / aeval y u₀) →
        ∃ h : GL (Fin N) Ω, matrix_action_on_polynomial h.val (sum_relation_monomials y) ∈ c

def valuation_index_relation (a b : ℕ) : Prop := ∀ (s N n d t : ℕ) (E : Type) [Field E] [CharZero E] (x : relation_monomials s N d → E)
  (ψ : Fin t → MvPolynomial (relation_monomials s N d) ℚ), adjoin ℚ (Set.range x) = ⊤ → cone_transform_condition n d a b (sum_relation_monomials x) →
  (∀ O, Num_100 ψ O x → iterated_derivative_bound (N - (n + 1)) d O (sum_relation_monomials x)) → ∃ (p : ℕ) (τ : Fin p → E) (g : GL (Fin N) (AlgebraicClosure E)),
    polynomial_value_compatibility x ψ τ ∧
      ∀ α, wit_100 (algebraMap E (AlgebraicClosure E) ∘ τ) ((matrix_action_on_polynomial g.val (map (algebraMap E _) (sum_relation_monomials x))).coeff α)

def matrix_polynomial_grid_condition {s N : ℕ} {K : Type} [Field K] (n d a b : ℕ) (T : Finset K) (F : matrix_coordinate_polynomial s N K) : Prop := cone_transform_condition n d a b F ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ (u : Kˣ) (g : GL (Fin N) K), valuation_polynomial_bounds n d a b O (C (u : K) * matrix_action_on_polynomial g.val F)

def finite_geometric_orbit_representatives : Prop := ∀ a b, 0 < a → valuation_index_relation a b → ∀ (s N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ c : Finset (matrix_coordinate_polynomial s N (AlgebraicClosure K)), ∀ F : matrix_coordinate_polynomial s N K, matrix_polynomial_grid_condition n d a b T F →
    ∃ h : GL (Fin N) (AlgebraicClosure K), matrix_action_on_polynomial h.val (map (algebraMap K _) F) ∈ c

def finite_polynomial_stabilizer_of_cone_transform : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : matrix_coordinate_polynomial s N L), cone_transform_condition n d a b F →
  {g : GL (Fin N) L | matrix_action_on_polynomial g.val F = F}.Finite

def scalar_of_scalar_pow_and_congruent_one : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L),
  O.valuation (e : L) = 1 → O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ L) →
  (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : L, A = ζ • (1 : Matrix _ _ L)

def mapped_matrix_eq_smul_of_quotient_pow_eq_one : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F F' : matrix_coordinate_polynomial s N K) (g : GL (Fin N) Ω) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (e : ℕ), 0 < a →
  matrix_polynomial_grid_condition n d a b T F → matrix_polynomial_grid_condition n d a b T F' → map (algebraMap K Ω) F' = matrix_action_on_polynomial g.val (map (algebraMap K Ω) F) →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → preserves_valuation_subring O σ → O.valuation (e : Ω) = 1 → (g.val.map σ * (g⁻¹).val) ^ e = 1 →
    ∃ ζ : Ω, g.val.map σ = ζ • g.val

def finite_projective_orbit_descent : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F₀ : matrix_coordinate_polynomial s N K), 0 < a → ArithmeticChartSizeBound K → matrix_polynomial_grid_condition n d a b T F₀ → ∃ c : Finset (matrix_coordinate_polynomial s N K), ∀ F,
    matrix_polynomial_grid_condition n d a b T F → (∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = matrix_action_on_polynomial g.val (map (algebraMap K Ω) F₀)) →
      ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * matrix_action_on_polynomial γ.val F ∈ c

def universal_polynomial_component (N d q : ℕ) (j : Fin q) : is_polynomial_map N (MvPolynomial (Fin q × bounded_family_indices N d) ℚ) := weighted_eval_linear fun α => X (j, α)

def universal_polynomial_family_action : Prop := ∀ N c d q : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × bounded_family_indices N d) ℚ)
  (a : Fin q × bounded_family_indices N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_family_indices N d) ℚ),
  DensePolynomialAction a ψ (rational_block_set N q) ∧ (∀ j, (universal_polynomial_component N d q j).IsHomogeneous d) ∧ ∀ (K : Type) [Field K] [CharZero K],
    (∀ G : Fin q → is_polynomial_map N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, exi_113 (universal_polynomial_component N d q) y = G) ∧ ∀ y : _ → K,
      (∀ O, Num_100 ψ O y ↔ polynomial_family_valuation_bound_1 c O (exi_113 (universal_polynomial_component N d q) y)) ∧ ∀ γ j, exi_113 (universal_polynomial_component N d q) (eventually_analytic_orbit_relation a γ y) j =
        ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (exi_113 (universal_polynomial_component N d q) y j')

def polynomial_ideal_family_condition {N : ℕ} {K J : Type} [Field K] (D : ℕ) (I : Ideal (is_polynomial_map N K)) (G : J → is_polynomial_map N K) : Prop :=
  ∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous D

def uniform_moved_ideal_presentation : Prop := ∀ N n d : ℕ, ∃ D q : ℕ, ∀ (K : Type) [Field K] [CharZero K] (T : Finset K) (I : Ideal (is_polynomial_map N K)),
  IntermediateFieldValuations_4.PointTransferHypotheses n d T I → (∀ (g : GL (Fin N) K) (G : Fin q → is_polynomial_map N K), polynomial_ideal_family_condition D (move g I) G →
    exists_nsmul_mem_lattice_span (gen G) = move g I ∧ bounded_family_with_general_type_model n D G) ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ∃ (g : GL (Fin N) K) (G : Fin q → is_polynomial_map N K), polynomial_ideal_family_condition D (move g I) G ∧ polynomial_family_valuation_bound_1 (N - (n + 1)) O G

def ideal_polynomial_relation {N n : ℕ} {K : Type} [Field K] (I : Ideal (is_polynomial_map N K)) (χ : is_polynomial_map (n + 1) K) : Prop := χ ≠ 0 ∧ ∃ (R : Type)
  (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    BirationalCase_1.IsFunctionField_1 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ Algebra.trdeg (AlgebraicClosure K) R = n ∧
      adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧ aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0

def ideal_polynomial_relation_specialization : Prop := polynomial_map_predicate fun N n d E _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → E) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure E) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → polynomial_system_point_condition (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap E (AlgebraicClosure E)) (exi_113 G y)) x →
  Algebra.trdeg (AlgebraicClosure E) R' = n → field_tuple_condition_2 n R' (algebraMap E (AlgebraicClosure E) ∘ τ) →
  ∃ (u : MvPolynomial ι ℚ) (χ : is_polynomial_map (n + 1) (MvPolynomial (Fin p) ℚ)), aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
    (y' : ι → K), WeightFiltrationSplitting y y' → aeval y' (u * u₀) ≠ 0 → bounded_family_with_general_type_model n d (exi_113 G y') → ideal_polynomial_relation (exists_nsmul_mem_lattice_span (gen (exi_113 G y')))
      (map (aeval fun a => aeval y' (w a) / aeval y' u₀ : _ →ₐ[ℚ] K).toRingHom χ)

def finite_ideal_relation_cover : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ c : Finset (is_polynomial_map (n + 1) K), ∀ I : Ideal (is_polynomial_map N K), IntermediateFieldValuations_4.PointTransferHypotheses n d T I → ∃ χ ∈ c, ideal_polynomial_relation I χ

def polynomial_size_arithmetic_bound_1 : Prop := ∀ (N n : ℕ) (K : Type) [Field K] (χ : is_polynomial_map (n + 1) K) (𝓘 : Set (Ideal (is_polynomial_map N K))),
  (∀ I ∈ 𝓘, ideal_polynomial_relation I χ) → ∃ s : Finset (Ideal (is_polynomial_map N K)), ∀ I ∈ 𝓘, ∃ J ∈ s, J ∈ 𝓘 ∧ BirationalCase_1.Birational_1 (AlgebraicClosure K) I J

def valuation_ideal_point_condition {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (J : Ideal (is_polynomial_map N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := V.comap (algebraMap K R) = O ∧
  (∀ (f : is_polynomial_map N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ exi_118 J)) ∧
  ∀ w : R, ∃ (c : K) (f g : is_polynomial_map N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ exi_118 J ∧ g ∉ exi_118 J ∧
    w = algebraMap K R c * (aeval x (map O.subtype f) / aeval x (map O.subtype g))

def function_field_valuation_existence : Prop := polynomial_ideal_transfer_condition fun N _ _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R),
  BirationalCase_1.IsFunctionField_1 I x → ∃ V, valuation_ideal_point_condition J x V

def valuation_derivation_transfer : Prop := polynomial_ideal_transfer_condition fun N n _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R) V
  (y : Fin n → R) (D : Fin n → Derivation K R R), BirationalCase_1.IsFunctionField_1 I x → valuation_ideal_point_condition J x V → UniformBounds_1.OrthogonalTripotentDecomposition y D → valuation_subring_derivation_family_condition O V D

def valuation_extension_uniqueness : Prop := ∀ (n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring K)
  (V : Bool → ValuationSubring R) (y : Fin n → R) (D : Fin n → Derivation K R R), UniformBounds_1.OrthogonalTripotentDecomposition y D → GT.GeneralType_1 K R →
  (∀ i, (V i).comap (algebraMap K R) = O ∧ valuation_subring_derivation_family_condition O (V i) D ∧
    ∀ w, ∃ c, (V i).valuation w = (V i).valuation (algebraMap K R c)) → V true = V false

def tame_valuation_automorphism_rigidity : Prop := ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ),
  (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) → preserves_valuation_subring V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def automorphism_uniqueness_of_fixed_ratios : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (T : Finset K) (I I' : Ideal (is_polynomial_map N K)) (x x' : Fin N → R)
  (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), IntermediateFieldValuations_4.PointTransferHypotheses n d T I → IntermediateFieldValuations_4.PointTransferHypotheses n d T I' →
  BirationalCase_1.IsFunctionField_1 (I.map (map (algebraMap K Ω))) x → BirationalCase_1.IsFunctionField_1 (I'.map (map (algebraMap K Ω))) x' →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → O.valuation (Nat.card (R ≃ₐ[Ω] R) : Ω) = 1 → preserves_valuation_subring O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

end ProjectiveVarieties_1.D
