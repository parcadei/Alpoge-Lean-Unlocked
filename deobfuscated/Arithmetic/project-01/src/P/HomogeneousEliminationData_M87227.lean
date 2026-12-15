import P.AffineRelationSystem_M41489
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.M
end ValuedPolynomialAlgebra.M
namespace AlgebraicCoordinates.M
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.M
variable [lie_coordinate_transform]
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1
open ArithmeticPolynomials_5.C (exists_homogeneous_of_bounded_polynomial expression_bound_condition field_predicate)
open Fintype (card)
noncomputable section
abbrev determinant_product_equations (N d : ℕ) := Fin (N + 1) → Fin (d + 1)
section
variable {M κ δ : ℕ} {K : Type} [Field K]
def is_homogeneous_det_1 : OrthogonalTripotentDecomposition (κ + 1) K →ₐ[K] OrthogonalTripotentDecomposition κ K := bind₁ (Fin.cons 1 X)
def weighted_derivative_sequence (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) : OrthogonalTripotentDecomposition (κ + 1) K →ₐ[K] OrthogonalTripotentDecomposition M K :=
  bind₁ (Fin.cons (X (e 0)) (Fin.cons (∑ i, C (n i) * X i) fun j => X (e j.succ)))
structure HomogeneousEliminationData (I : Ideal (OrthogonalTripotentDecomposition M K)) (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) (H : OrthogonalTripotentDecomposition (κ + 1) K)
    (A : Fin (M + 1) → OrthogonalTripotentDecomposition (κ + 1) K) : Prop where
  ind : ∀ P : OrthogonalTripotentDecomposition κ K, rename e P ∈ I → P = 0
  minimal_relation_of_independent_eval : Irreducible (is_homogeneous_det_1 H)
  key : ∀ R m, R.IsHomogeneous m → (weighted_derivative_sequence e n R ∈ I ↔ is_homogeneous_det_1 H ∣ is_homogeneous_det_1 R)
  eq : ∀ i, weighted_derivative_sequence e n (A i) * X (e 0) - weighted_derivative_sequence e n (A (e 0)) * X i ∈ I
  off : weighted_derivative_sequence e n (A (e 0)) ∉ I
end
structure HomogeneousMonomialCircuit (M κ δ : ℕ) where
  (s d t : ℕ)
  e : Fin (κ + 1) ↪ Fin (M + 1)
  n : Fin (M + 1) → Fin s
  h : determinant_product_equations (κ + 1) d → Fin s
  a : Fin (M + 1) → determinant_product_equations (κ + 1) d → Fin s
  f : Fin (M + 1) → determinant_product_equations M δ → Fin s
  c : Fin (M + 1) → Fin (M + 1) → determinant_product_equations M t → Fin s
  μ : determinant_product_equations (κ + 1) d
  deg : ∑ i, (μ i : ℕ) = d
  pos : (μ 1 : ℕ) ≠ 0
namespace HomogeneousMonomialCircuit
variable {M κ δ : ℕ} (σ : HomogeneousMonomialCircuit M κ δ) {K : Type} [Field K] (b : Fin σ.s → K)
def Le (g : ℕ) : Prop := M + δ + σ.s + σ.d + σ.t ≤ g
abbrev H : OrthogonalTripotentDecomposition (κ + 1) K := exists_homogeneous_of_bounded_polynomial (b ∘ σ.h)
abbrev A (i : Fin (M + 1)) : OrthogonalTripotentDecomposition (κ + 1) K := exists_homogeneous_of_bounded_polynomial (b ∘ σ.a i)
abbrev F (i : Fin (M + 1)) : OrthogonalTripotentDecomposition M K := exists_homogeneous_of_bounded_polynomial (b ∘ σ.f i)
abbrev π : OrthogonalTripotentDecomposition (κ + 1) K →ₐ[K] OrthogonalTripotentDecomposition M K := weighted_derivative_sequence σ.e (b ∘ σ.n)
abbrev ind_102 (i : Fin (M + 1)) : OrthogonalTripotentDecomposition M K := X i ^ (σ.t + δ) - ∑ l, exists_homogeneous_of_bounded_polynomial (b ∘ σ.c i l) * σ.F b l
def point_lies_in_open (P : OrthogonalTripotentDecomposition M K) : Prop := is_homogeneous_det_1 (σ.H b) ∣ bind₁ (fun i => is_homogeneous_det_1 (σ.A b i)) P
structure IrreducibleChartCriterion : Prop where
  one : b (σ.h σ.μ) = 1
  minimal_relation_of_independent_eval : Irreducible (is_homogeneous_det_1 (σ.H b))
  del : ¬ σ.point_lies_in_open b (X (σ.e 0))
  scalar_tower_polynomial_comparison : ∀ j : Fin κ, is_homogeneous_det_1 (σ.H b) ∣ is_homogeneous_det_1 (σ.A b (σ.e j.succ)) - is_homogeneous_det_1 (σ.A b (σ.e 0)) * X j.succ
  on : σ.point_lies_in_open b (bind₁ (σ.F b) (σ.π b (σ.H b)))
  eq : ∀ i, σ.point_lies_in_open b (bind₁ (σ.F b) (σ.π b (σ.A b i) * X (σ.e 0) - σ.π b (σ.A b (σ.e 0)) * X i))
  off : ¬ σ.point_lies_in_open b (bind₁ (σ.F b) (X (σ.e 0) * σ.π b (σ.A b (σ.e 0))))
  polynomial_condition_of_trace : ∀ i, σ.point_lies_in_open b (σ.ind_102 b i)
def Ab : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L], σ.IrreducibleChartCriterion (algebraMap K L ∘ b)
def OrthogonalIdempotentDecomposition (I : Ideal (OrthogonalTripotentDecomposition M K)) : Prop := Hom I ∧ ∀ P m, P.IsHomogeneous m → (P ∈ I ↔ σ.point_lies_in_open b P)
def EtaleSolution (z : Fin (M + 1) → K) : Prop := ∃ w, eval w (is_homogeneous_det_1 (σ.H b)) = 0 ∧ eval w (is_homogeneous_det_1 (σ.A b (σ.e 0))) ≠ 0 ∧
  ∀ i, eval w (is_homogeneous_det_1 (σ.A b i)) = eval w (is_homogeneous_det_1 (σ.A b (σ.e 0))) * z i
end HomogeneousMonomialCircuit

def dehomogenization_coeff_spec_1 : Prop := ∀ (K : Type) [Field K] N d, (∀ u : determinant_product_equations N d → K, (exists_homogeneous_of_bounded_polynomial u).IsHomogeneous d ∧ (∀ (L : Type) [Field L] (φ : K →+* L),
  MvPolynomial.map φ (exists_homogeneous_of_bounded_polynomial u) = exists_homogeneous_of_bounded_polynomial (φ ∘ u))) ∧ (∀ P : OrthogonalTripotentDecomposition N K, P.IsHomogeneous d → ∃ u : determinant_product_equations N d → K, exists_homogeneous_of_bounded_polynomial u = P) ∧
  (∀ P : OrthogonalTripotentDecomposition N K, P.totalDegree ≤ d → ∃ u : determinant_product_equations (N + 1) d → K, is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u) = P) ∧ ∀ u : determinant_product_equations (N + 1) d → K, (is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u)).totalDegree ≤ d ∧
    (∀ μ : determinant_product_equations (N + 1) d, ∑ i, (μ i : ℕ) = d → (is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u)).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i.succ) = u μ) ∧
    ∀ α ∈ (is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u)).support, ∃ μ : determinant_product_equations (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ
def product_locus_dimension_bound_1 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] κ (χ : OrthogonalTripotentDecomposition κ K) (w : Fin (κ + 1) → L), Irreducible χ →
  (AlgebraicIndependent K fun j : Fin κ => w j.succ) → aeval w χ = 0 → ∀ P, aeval w P = 0 → χ ∣ P
def field_specialization_condition_2 : Prop := ∀ (R K : Type) [CommRing R] [CommRing K] (φ : R →+* K) κ (χ P : OrthogonalTripotentDecomposition κ R) α, Function.Injective φ → χ.coeff α = 1 →
  MvPolynomial.map φ χ ∣ MvPolynomial.map φ P → χ ∣ P

def prime_power_residue_ring : Prop := universal_height_condition fun {M κ _} D k _ => ∃ (L : Type) (_ : Field L) (_ : Algebra base_field L) (x : Fin (M + 1) → L) (e : Fin (κ + 1) ↪ Fin (M + 1)),
  (∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I)) ∧ (∀ P : OrthogonalTripotentDecomposition κ base_field, rename e P ∈ D.I → P = 0) ∧ x (e 0) = 1 ∧
    valuation_tuple_relation base_field (T 9 k) (fun j : Fin κ => x (e j.succ)) x
def polynomial_identity_condition_1 : Prop := universal_height_condition fun {M κ _} D k _ => ∃ d ≤ T 20 k, ∃ (e : _) (n : Fin (M + 1) → ℕ) (u : determinant_product_equations (κ + 1) d → base_field)
  (a : Fin (M + 1) → determinant_product_equations (κ + 1) d → base_field) (μ : determinant_product_equations (κ + 1) d), (∀ i, n i ≤ d) ∧ HomogeneousEliminationData D.I e (fun i => n i) (exists_homogeneous_of_bounded_polynomial u) (fun i => exists_homogeneous_of_bounded_polynomial (a i)) ∧
    ∑ i, (μ i : ℕ) = d ∧ (μ 1 : ℕ) ≠ 0 ∧ u μ ≠ 0
def Moc_103 (U : ℝ) {ι : Type} (q : ι → matrix_index_space) : Prop := ∀ i, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, q i] ≤ U
def restricted_exponent_type : Prop := (∀ (γ : Type) [Fintype γ] g (R : MvPolynomial γ ℤ) (c : γ → matrix_index_space) (U : ℝ), card γ ≤ g → Bounded_1 g R → 1 ≤ U → Moc_103 U c →
  AlgebraicCoordinates_1.lie_hom_of_commutator ![1, aeval c R] ≤ (T 6 g : ℕ) * U) ∧ (∀ a b : matrix_index_space, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, a / b] ≤ AlgebraicCoordinates_1.lie_hom_of_commutator ![1, a] + AlgebraicCoordinates_1.lie_hom_of_commutator ![1, b]) ∧ ∀ n : ℕ, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, (n : matrix_index_space)] ≤ n
def intermediate_field_elimination_condition_1 : Prop := ∀ (α ι V : Type) [Fintype ι] [AddCommGroup V] [Module base_field V] (v : α → ι → matrix_index_space) (φ : (ι → base_field) →ₗ[base_field] V) (u : ι → base_field)
  (U : ℝ), 1 ≤ U → (∀ a, Moc_103 U (v a)) → (∀ a, ∑ l, u l * v a l = 0) → φ u ≠ 0 → ∃ u' : ι → matrix_index_space, Moc_103 ((T 10 (card ι) : ℕ) * U) u' ∧
    (∀ a, ∑ l, u' l * v a l = 0) ∧ φ (fun l => u' l) ≠ 0 ∧ ∀ l, u l = 0 → u' l = 0
def ThetaDivisionTower : Prop := universal_height_condition fun {M _ _} D k G => k ≤ G → ∀ U : ℝ, D.wit_100 1 U → D.polynomial_ideal_point_set_condition G {x | D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x ∧ ∃ (p q : Fin (M + 1) → matrix_index_space) (c : base_field),
  Moc_103 U p ∧ Moc_103 U q ∧ c ≠ 0 ∧ (x = fun i => (p i : base_field)) ∧ c • cont_diff_at_complex_linear_apply D.F x = fun i => (q i : base_field)}
structure ProjectiveBoxChart {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (σ : HomogeneousMonomialCircuit M κ δ) (b : Fin σ.s → base_field) : Prop where
  one : b (σ.h σ.μ) = 1
  par : HomogeneousEliminationData D.I σ.e (b ∘ σ.n) (σ.H b) (σ.A b)
  sp : ∃ a : base_field, a ≠ 0 ∧ ∀ i, σ.F b i - C a * D.F i ∈ D.I ∧ σ.ind_102 b i ∈ D.I
def bounded_rational_parameter_existence : Prop := universal_height_condition fun {M κ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.wit_100 1 U → ∃ (σ : HomogeneousMonomialCircuit M κ δ) (b : Fin σ.s → matrix_index_space),
  σ.Le (T 30 k) ∧ Moc_103 ((T 40 k : ℕ) * U) b ∧ ProjectiveBoxChart D σ fun i => b i
def intermediate_polynomial_condition_54 : Prop := ∀ M κ δ (D : OrthogonalMatrixSplitting M κ δ) σ b, ProjectiveBoxChart D σ b → σ.IrreducibleChartCriterion b ∧ (σ.π b (σ.A b (σ.e 0))).IsHomogeneous σ.d ∧
  ∀ z, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z → z (σ.e 0) = 1 → eval z (σ.π b (σ.A b (σ.e 0))) ≠ 0 → σ.EtaleSolution b z

def coordinate_specialization_condition {ι K F : Type} [Field K] [Field F] (g : ℕ) (β : ι → K) (b : ι → F) : Prop :=
  Specialises_1 β b ∧ ∀ R : MvPolynomial ι ℤ, Bounded_1 g R → aeval b R = 0 → aeval β R = 0
def algebraic_dependence_condition_2 : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → matrix_index_space) (S : Finset ι) k G, 2 * card ι ≤ k → T 2 k ≤ G →
  (∀ i, Alg_102 k (fun t : S => b t) (b i)) → ¬ Exceptional_1 (T 10 G) (fun t : S => b t) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (β : ι → Ω), adjoin ℚ (Set.range β) = ⊤ ∧
      B.Inv_100 (T 2 k) (fun t : S => β t) β ∧ coordinate_specialization_condition G β b
def polynomial_method_condition_1 : Prop := ∀ (ι K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g (β : ι → K) (b : ι → F)
  (P : field_predicate ι), coordinate_specialization_condition (T 8 g) β b → expression_bound_condition g P → (P K β ↔ P F b)
def polynomial_extension_condition_33 : Prop := ∀ M κ δ (σ : HomogeneousMonomialCircuit M κ δ) (K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g
  (β : Fin σ.s → K) (b : Fin σ.s → F), σ.Le g → coordinate_specialization_condition (T 20 g) β b → σ.IrreducibleChartCriterion b → σ.IrreducibleChartCriterion β

def bounded_product_principle (P : ∀ {M κ δ : ℕ} (σ : HomogeneousMonomialCircuit M κ δ) (Ω : Type) [Field Ω] [CharZero Ω], (Fin σ.s → Ω) → Prop) : Prop :=
  ∀ M κ δ (σ : HomogeneousMonomialCircuit M κ δ) (Ω : Type) [Field Ω] [CharZero Ω] β, σ.Ab β → P σ Ω β
def intermediate_field_polynomial_condition_15 : Prop := bounded_product_principle fun {M κ _} σ Ω _ _ β => ∃ I : Ideal (OrthogonalTripotentDecomposition M Ω), σ.OrthogonalIdempotentDecomposition β I ∧
  (∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime) ∧
  Algebra.trdeg Ω (OrthogonalTripotentDecomposition M Ω ⧸ I) = (κ + 1 : ℕ) ∧ (∀ P ∈ I, bind₁ (σ.F β) P ∈ I) ∧ ∀ i, σ.ind_102 β i ∈ I
def etale_solution_specialization_lift : Prop := bounded_product_principle fun {M κ _} σ Ω _ _ β => ∀ I, σ.OrthogonalIdempotentDecomposition β I → ∀ q (S : Fin q → Fin σ.s) j m, σ.Le j → B.Inv_100 j (β ∘ S) β →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), compatible_level_coordinates I κ x ∧
    (∀ i, x i (σ.e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (σ.e p.2.succ)) ∧
    (∀ i l, Alg_102 (T 25 j) (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (σ.e p.succ)) (x i l)) ∧
    ∀ (b : Fin σ.s → base_field) (z : Fin m → number_field_coordinates M), Specialises_1 β b → (∀ i, σ.EtaleSolution b (z i)) →
      Specialises_1 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim b z.uncurry)
def subfield_polynomial_bound_condition : Prop := B.scalar_extension_condition_1 → bounded_rational_parameter_existence → intermediate_polynomial_condition_54 → algebraic_dependence_condition_2 → polynomial_extension_condition_33 → intermediate_field_polynomial_condition_15 → etale_solution_specialization_lift → exists_compatible_level_operators

end
end AlgebraicCoordinates.M
