import P.AnalyticLocalSection_M94713
import P.ExistsBoundedDegreeMap_M97223
import P.PolynomialSizeBounds_M82975
import P.ExistsBoundedReductionOfLocalBounds_M42699

noncomputable section

open MvPolynomial NumberField Topology SmoothHypersurfaces_1
open Filter hiding map

namespace ProjectiveVarieties_1

abbrev RelationTerm (s N : ℕ) : Type := Fin (s + 1) × Fin N

abbrev matrix_coordinate_polynomial (s N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (RelationTerm s N) A

abbrev PairedCoordinateIndices (s N d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin s × Fin N)) (s * d))

def relation_monomials (s N d : ℕ) : Finset (RelationTerm s N →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ ((s + 1) * d)).filter fun α => ∀ l, ∑ i, α (l, i) = d

section Defs
variable {s N p : ℕ} {A : Type} [CommRing A]

def matrix_action_on_polynomial (g : Matrix (Fin N) (Fin N) A) (F : matrix_coordinate_polynomial s N A) : matrix_coordinate_polynomial s N A := aeval (fun q => ∑ j, C (g q.2 j) * X (q.1, j)) F

def transform_matrix_polynomial (Y : Matrix (Fin N) (Fin N) A) (F : matrix_coordinate_polynomial s N A) : matrix_coordinate_polynomial s N A :=
  ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F)

def derive_matrix_polynomial {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : matrix_coordinate_polynomial s N A) : matrix_coordinate_polynomial s N A :=
  ∑ α ∈ F.support, monomial α (D (F.coeff α))

def coefficient_eval_hom (F : matrix_coordinate_polynomial s N A) : MvPolynomial (RelationTerm s N →₀ ℕ) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def weighted_partial_coeff_matrix (I : Fin N × Fin N → RelationTerm s N →₀ ℕ) (F : matrix_coordinate_polynomial s N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun q r => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)

def matrix_polynomial_degree_bound (d : ℕ) (F : matrix_coordinate_polynomial s N A) : Prop := F.support ⊆ relation_monomials s N d

def exists_ratio_generators (d : ℕ) (F : matrix_coordinate_polynomial s N A) : PairedCoordinateIndices s N d → is_polynomial_map N A := fun β =>
  (eval₂ (C.comp C) (fun q : RelationTerm s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F :
    MvPolynomial (Fin s × Fin N) (is_polynomial_map N A)).coeff β.1

def analytic_germ_comparison_1 (G : Fin (s + 1) → is_polynomial_map N A) : matrix_coordinate_polynomial s N A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det

def eval_eq_zero_of_mapped_theta_vanishing (d : ℕ) (F : matrix_coordinate_polynomial s N A) : Ideal (is_polynomial_map N A) := exists_nsmul_mem_lattice_span (gen (exists_ratio_generators d F))

def sum_relation_monomials {d : ℕ} (x : relation_monomials s N d → A) : matrix_coordinate_polynomial s N A := ∑ α : relation_monomials s N d, monomial α.1 (x α)

variable {K L : Type} [Field K] [Field L]

structure cone_transform_condition (n d a b : ℕ) (F : matrix_coordinate_polynomial s N L) : Prop where
  pos : 0 < d
  ne : F ≠ 0
  multiadditive_extension : matrix_polynomial_degree_bound d F
  alt : ∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) F = Equiv.Perm.sign π • F
  rank : Module.finrank L (Submodule.span L (Set.range (exists_ratio_generators d F))) ≤ s + 1
  nice : polynomial_map_family_bounds n d a b (exists_ratio_generators d F)
  trans : ∃ I, (weighted_partial_coeff_matrix I F).det ≠ 0

def iterated_derivative_bound (c d : ℕ) (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L) : Prop :=
  ∃ F₀ : matrix_coordinate_polynomial s N O, map O.subtype F₀ = F ∧ polynomial_map_family_condition c (exists_ratio_generators d F₀) ∧ ∃ I, IsUnit (weighted_partial_coeff_matrix I F₀).det

def extension_height_condition (c d : ℕ) (O : ValuationSubring K) (F : matrix_coordinate_polynomial s N K) : Prop :=
  ∃ (F' : matrix_coordinate_polynomial s N K) (g : GL (Fin N) (AlgebraicClosure K)), iterated_derivative_bound c d O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = matrix_action_on_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)

def integral_substitution_with_unit_det (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L) (g : GL (Fin N) L)
    (I : Fin N × Fin N → RelationTerm s N →₀ ℕ) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (matrix_action_on_polynomial g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (weighted_partial_coeff_matrix I (matrix_action_on_polynomial g.val F)).det = 1

def derivation_weight_bound {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) :
    Prop := (∀ φ, 0 < W φ) ∧ ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ)
  (V : (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ), IsOpen U → (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) →
  (∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (Pi.single j 1) = ∑ i, V y j i * Φ y (δ i a)) →
    ContinuousOn (fun y => W (Φ y)) U ∧ ∀ y ∈ U, ∃ c > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ v,
      local_growth_condition (fun t => W (Φ (y' + t • v))) 0 (c * ‖v‖ ^ 2)

def derivation_parameter {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d)) (F : matrix_coordinate_polynomial s N A)
    (φ : A →ₐ[k] ℂ) (D : Derivation k A A) : analytic_parameter_space_3 :=
  θ (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) (exists_ratio_generators d F)) (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) (exists_ratio_generators d (derive_matrix_polynomial D F)))

def exists_bounded_degree_map {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : reindexed_weighted_element N (PairedCoordinateIndices s N d))
    (δ : Fin p → Derivation k A A) (F : matrix_coordinate_polynomial s N A) (φ : A →ₐ[k] ℂ) : ℝ := vector_family_size fun i => derivation_parameter d θ F φ (δ i)

def bounded_number_field_polynomial (c M : ℕ) [NumberField K] (F : matrix_coordinate_polynomial s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, Pol_100 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((matrix_action_on_polynomial g.val (map (algebraMap K L) F)).coeff α)

end Defs

structure IntegralPolynomialTests (s N c d : ℕ) where
  t : ℕ
  φ : Fin t → MvPolynomial (RelationTerm s N →₀ ℕ) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L), matrix_polynomial_degree_bound d F →
    (iterated_derivative_bound c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (coefficient_eval_hom F (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (F : matrix_coordinate_polynomial s N ℂ) (R : ℝ), matrix_polynomial_degree_bound d F → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    ∀ x ∈ con_100 (exists_ratio_generators d F), ‖x‖ = 1 → ∃ (ι : Fin c → PairedCoordinateIndices s N d) (κ : Fin c → Fin N),
      ‖coefficient_eval_hom F (φ l)‖ ≤ B * R ^ e * ‖eval x (row_100 (exists_ratio_generators d F) ι κ)‖

def arithmetic_action_intermediate_valuation : Prop := ∀ s N c d, Nonempty (IntegralPolynomialTests s N c d)

def adjoint_quadratic_local_valuation_hypothesis : Prop := ∀ (s N : ℕ) (A : Type) [CommRing A] (F : matrix_coordinate_polynomial s N A), matrix_action_on_polynomial 1 F = F ∧
  (∀ g h, matrix_action_on_polynomial h (matrix_action_on_polynomial g F) = matrix_action_on_polynomial (g * h) F) ∧ (∀ (a : A) g, matrix_action_on_polynomial g (C a * F) = C a * matrix_action_on_polynomial g F) ∧
  (∀ d, matrix_polynomial_degree_bound d F → (∀ g, matrix_polynomial_degree_bound d (matrix_action_on_polynomial g F)) ∧ (∀ (a : A) g, matrix_action_on_polynomial (a • g) F = C (a ^ ((s + 1) * d)) * matrix_action_on_polynomial g F) ∧
    transform_matrix_polynomial 1 F = C (((s + 1) * d : ℕ) : A) * F ∧ sum_relation_monomials (fun α : relation_monomials s N d => F.coeff α.1) = F) ∧
  (∀ d (x : relation_monomials s N d → A), matrix_polynomial_degree_bound d (sum_relation_monomials x) ∧ ∀ α, (sum_relation_monomials x).coeff α.1 = x α) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (matrix_action_on_polynomial g F) = matrix_action_on_polynomial (g.map f) (map f F)) ∧
    (∀ Y, map f (transform_matrix_polynomial Y F) = transform_matrix_polynomial (Y.map f) (map f F)) ∧ (∀ I, weighted_partial_coeff_matrix I (map f F) = (weighted_partial_coeff_matrix I F).map f) ∧
    (∀ φ, coefficient_eval_hom (map f F) φ = f (coefficient_eval_hom F φ)) ∧ ∀ d, matrix_polynomial_degree_bound d F → matrix_polynomial_degree_bound d (map f F)) ∧
  (∀ Y I q, (transform_matrix_polynomial Y F).coeff (I q) = ∑ r, weighted_partial_coeff_matrix I F q r * Y r.1 r.2) ∧
  (∀ (g : GL (Fin N) A) Y, transform_matrix_polynomial Y (matrix_action_on_polynomial g.val F) = matrix_action_on_polynomial g.val (transform_matrix_polynomial (g.val * Y * (g⁻¹).val) F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin N) (Fin N) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (matrix_action_on_polynomial g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (derive_matrix_polynomial D F).coeff α = D (F.coeff α)) ∧
    (∀ d, matrix_polynomial_degree_bound d F → matrix_polynomial_degree_bound d (derive_matrix_polynomial D F)) ∧ (∀ g : Matrix (Fin N) (Fin N) A, derive_matrix_polynomial D (matrix_action_on_polynomial g F) =
      matrix_action_on_polynomial g (derive_matrix_polynomial D F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * matrix_action_on_polynomial g (pderiv (l, i) F))) ∧
    ∀ g : GL (Fin N) A, derive_matrix_polynomial D (matrix_action_on_polynomial g.val F) = matrix_action_on_polynomial g.val (derive_matrix_polynomial D F) + transform_matrix_polynomial ((g⁻¹).val * g.val.map D) (matrix_action_on_polynomial g.val F)

def arithmetic_valuation_hypothesis : Prop := ∀ (s N d : ℕ), (∃ e : PairedCoordinateIndices s N d → (Fin N →₀ ℕ) → RelationTerm s N →₀ ℕ,
    (∀ γ ∈ relation_monomials s N d, ∃ β α, e β α = γ) ∧
    ∀ (A : Type) [CommRing A] (F : matrix_coordinate_polynomial s N A) β α, (exists_ratio_generators d F β).coeff α = F.coeff (e β α)) ∧
  ∀ (A : Type) [CommRing A] (F : matrix_coordinate_polynomial s N A), matrix_polynomial_degree_bound d F → (∀ β, (exists_ratio_generators d F β).IsHomogeneous d) ∧
    (∀ g : GL (Fin N) A, Submodule.span A (Set.range (exists_ratio_generators d (matrix_action_on_polynomial g.val F))) =
      Submodule.span A (Set.range fun β => subst g.val (exists_ratio_generators d F β))) ∧
    ∀ Y β, exists_ratio_generators d (transform_matrix_polynomial Y F) β - arithmeticAction_1 Y (exists_ratio_generators d F β) ∈ Submodule.span A (Set.range (exists_ratio_generators d F))

def matrix_polynomial_derivation_sum_rule : Prop := ∀ (s N d : ℕ) (A : Type) [CommRing A] (G : Fin (s + 1) → is_polynomial_map N A), (∀ j, (G j).IsHomogeneous d) →
  matrix_polynomial_degree_bound d (analytic_germ_comparison_1 G) ∧ (∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) (analytic_germ_comparison_1 G) = Equiv.Perm.sign π • analytic_germ_comparison_1 G) ∧
  (∀ β, exists_ratio_generators d (analytic_germ_comparison_1 G) β ∈ Submodule.span A (Set.range G)) ∧
  (∀ α j, (analytic_germ_comparison_1 G).coeff α • G j ∈ Submodule.span A (Set.range (exists_ratio_generators d (analytic_germ_comparison_1 G)))) ∧
  (∀ α : Fin (s + 1) → Fin N →₀ ℕ, ∃ γ, (analytic_germ_comparison_1 G).coeff γ = (Matrix.of fun j l => (G j).coeff (α l)).det) ∧
  (∀ M : Matrix (Fin (s + 1)) (Fin (s + 1)) A, analytic_germ_comparison_1 (fun j => ∑ i, M j i • G i) = C M.det * analytic_germ_comparison_1 G) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), map f (analytic_germ_comparison_1 G) = analytic_germ_comparison_1 (eval_eq_zero_of_aeval_eq_zero_of_indep f G)) ∧
  (∀ Y, transform_matrix_polynomial Y (analytic_germ_comparison_1 G) = ∑ j, analytic_germ_comparison_1 (Function.update G j (arithmeticAction_1 Y (G j)))) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A),
    derive_matrix_polynomial D (analytic_germ_comparison_1 G) = ∑ j, analytic_germ_comparison_1 (Function.update G j (derive_coefficients D (G j)))

def chart_polynomial_condition_1 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : matrix_coordinate_polynomial s N L), cone_transform_condition n d a b F →
  ∃ G : Fin (s + 1) → is_polynomial_map N L, F = analytic_germ_comparison_1 G ∧ ∀ f, f ∈ Submodule.span L (Set.range G) ↔ f ∈ eval_eq_zero_of_mapped_theta_vanishing d F ∧ f.IsHomogeneous d

def number_field_valuation_bound_1 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : matrix_coordinate_polynomial s N K),
  (cone_transform_condition n d a b F → (∀ g : GL (Fin N) K, cone_transform_condition n d a b (matrix_action_on_polynomial g.val F) ∧ eval_eq_zero_of_mapped_theta_vanishing d (matrix_action_on_polynomial g.val F) = move g (eval_eq_zero_of_mapped_theta_vanishing d F)) ∧
    (∀ u : Kˣ, cone_transform_condition n d a b (C (u : K) * F) ∧ eval_eq_zero_of_mapped_theta_vanishing d (C (u : K) * F) = eval_eq_zero_of_mapped_theta_vanishing d F) ∧ iterated_derivative_bound (N - (n + 1)) d ⊤ F) ∧
  ∀ (L : Type) [Field L] (φ : K →+* L), cone_transform_condition n d a b (map φ F) ↔ cone_transform_condition n d a b F

def cone_transform_of_field_points : Prop := ∀ (s N n d a b : ℕ) (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] (F : matrix_coordinate_polynomial s N A), matrix_polynomial_degree_bound d F →
    field_point_condition_3 A fun _ _ φ => cone_transform_condition n d a b (map φ F) → cone_transform_condition n d a b (map (algebraMap A E) F)

def iterated_derivative_bound_matrix_action : Prop := ∀ (s N c d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L) (g : GL (Fin N) L),
  matrix_polynomial_degree_bound d F → (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → iterated_derivative_bound c d O F → iterated_derivative_bound c d O (matrix_action_on_polynomial g.val F)

def Tangent_1 : Prop := ∀ (s N n d a b : ℕ) (k E : Type) [Field k] [Field E] [CharZero E] [Algebra k E] (F : matrix_coordinate_polynomial s N E)
  (D : Derivation k E E), cone_transform_condition n d a b F → ResidueBasisLifts (exists_ratio_generators d F) (exists_ratio_generators d (derive_matrix_polynomial D F)) → ∃ Y, derive_matrix_polynomial D F = transform_matrix_polynomial Y F

def intermediate_valuation_condition_1 : Prop := ∀ (s N c d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L), Over k O → iterated_derivative_bound c d O F → ∃ g I, integral_substitution_with_unit_det k O F g I

def valued_field_extension_condition_3 : Prop := ∀ (s N : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : matrix_coordinate_polynomial s N L) (g : GL (Fin N) L) (I : Fin N × Fin N → RelationTerm s N →₀ ℕ), integral_substitution_with_unit_det k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : (RelationTerm s N →₀ ℕ) → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((matrix_action_on_polynomial g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, derive_matrix_polynomial D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) Y, derive_matrix_polynomial D (matrix_action_on_polynomial g.val F) = transform_matrix_polynomial Y (matrix_action_on_polynomial g.val F) → derive_matrix_polynomial D (matrix_action_on_polynomial g.val F) = 0

def Base : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : matrix_coordinate_polynomial s N K),
  iterated_derivative_bound c d ⊤ (map (algebraMap K (AlgebraicClosure K)) F) →
  ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin N) (AlgebraicClosure K)) (I : Fin N × Fin N → RelationTerm s N →₀ ℕ),
    AlgebraicIndependent k τ ∧ integral_substitution_with_unit_det k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        derive_matrix_polynomial D (matrix_action_on_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def number_field_valuation_bound_3 : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : matrix_coordinate_polynomial s N K)
  (𝒯 : Set (Set K)), matrix_polynomial_degree_bound d F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → extension_height_condition c d O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin N) (AlgebraicClosure K)),
      (∀ j, ∃ I, integral_substitution_with_unit_det k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        iterated_derivative_bound c d O (matrix_action_on_polynomial (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((matrix_action_on_polynomial (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end ProjectiveVarieties_1
