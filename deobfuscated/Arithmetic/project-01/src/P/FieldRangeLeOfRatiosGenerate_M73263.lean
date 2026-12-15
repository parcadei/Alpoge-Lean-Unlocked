import P.DifferentialLieComparison_M13254
import P.ContDiffAtComplexLinearApply_M39456
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial IntermediateField E291425 Matrix
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition polynomial_system_over_subfield Lift TorusCoordinateRealization intermediate_field_polynomial_condition_5 polynomial_descent_of_iterate polynomial_relation_condition_18 analytic_derivative_condition_10 continuous_differential_condition)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

def EquivariantAnalyticProjection (f : DifferentialLieComparison κ 2) (q : GeneratedDegreeBound κ 2) : Prop := Prime q ∧ CommonFormallyEtaleHypersurfaceChart q ∧ ∃ l, 0 < l ∧ q ∣ (f.pow l).pull q
def respects_degree_bound (f : DifferentialLieComparison κ 2) (A : GeneratedDegreeBound κ 2) : Prop := CommonFormallyEtaleHypersurfaceChart A ∧ ∀ E, Prime E → E ∣ A → ∃ q m, EquivariantAnalyticProjection f q ∧ E ∣ (f.pow m).pull q
def residue_polynomial_condition (f : DifferentialLieComparison κ 2) : Prop := ∀ G : GeneratedDegreeBound κ 2, G ≠ 0 → ∃ E, Prime E ∧ respects_degree_bound f E ∧ ¬ E ∣ G
def cross_ratio_in_subfield (f : DifferentialLieComparison κ 2) : Prop := ∃ (l m : ℕ) (A : Fin 2 → GeneratedDegreeBound κ 2) (ψ : DifferentialLieComparison κ 1), 0 < l ∧ 2 ≤ ψ.d ∧
  (∀ i, (A i).IsHomogeneous m) ∧ LinearIndependent κ A ∧ ∀ i, (f.pow l).pull (A i) = bind₁ A (ψ.F i)
structure RationalBoxApproximation (f : DifferentialLieComparison κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (u : Ω) : Prop where
  lift : Lift f.F x φ
  alg : IsAlgebraic (adjoin κ (exists_intermediate_field_with_indep_generators x)) u
  transcendental_div_of_algebraic_independent : Transcendental κ u
  keep : IsAlgebraic κ⟮u⟯ (φ u)
def up (Ω : Type) [Field Ω] [Algebra κ Ω] (f : DifferentialLieComparison κ 2) : GeneratedDegreeBound Ω 2 →ₐ[Ω] GeneratedDegreeBound Ω 2 := bind₁ fun i => map (algebraMap κ Ω) (f.F i)
def point_lies_in_open (f : DifferentialLieComparison κ 2) (b : ℕ) (q : GeneratedDegreeBound Ω 2) : Prop :=
  Prime q ∧ CommonFormallyEtaleHypersurfaceChart q ∧ ∀ i, ∃ r, CommonFormallyEtaleHypersurfaceChart r ∧ r.totalDegree ≤ b ∧ q ∣ up Ω (f.pow i) r
def eval_two_relation_of_algebraic_coefficients (q : GeneratedDegreeBound Ω 2) : Set Ω := {c | ∃ α β, c = q.coeff α / q.coeff β}
def Base (x : Fin 3 → Ω) (u : Ω) (y : Fin 3 → κ) : Prop := ∀ P : MvPolynomial (Option (Fin 3)) κ,
  aeval (fun o => o.elim u x) P = 0 → aeval (fun o => o.elim u fun i => algebraMap κ Ω (y i)) P = 0
structure IntegralFieldRealization (m : ℕ) (ι : Fin 3 → GeneratedDegreeBound κ 1) (q : GeneratedDegreeBound κ 2) : Prop where
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  nz : ∀ t, (∀ i, eval t (ι i) = 0) → t = 0
  prime : Prime q
  on : bind₁ ι q = 0
def field_range_le_of_ratios_generate (ι : Fin 3 → GeneratedDegreeBound κ 1) (t : Fin 2 → Ω) : Fin 3 → Ω := fun i => aeval t (ι i)
abbrev polynomial_jacobian_condition_1 : Type := Fin 3 ⊕ Fin 2
def bidegree_condition_3 (P : MvPolynomial polynomial_jacobian_condition_1 κ) (e : ℕ × ℕ) : Prop :=
  P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)) e
def IsSymplecticLatticeComparison (R : Finset (MvPolynomial polynomial_jacobian_condition_1 κ)) (y : Fin 3 → Ω) (s : Fin 2 → Ω) : Prop := ∀ P ∈ R, aeval (Sum.elim y s) P = 0
structure InvariantPolynomialCorrespondence (f : DifferentialLieComparison κ 2) (l : ℕ) (ψ : DifferentialLieComparison κ 1) (R : Finset (MvPolynomial polynomial_jacobian_condition_1 κ)) : Prop where
  pos : 0 < l ∧ 2 ≤ ψ.d
  exists_polynomial_witness_2 : ∀ P ∈ R, ∃ e, bidegree_condition_3 P e
  fwd : ∀ (y : Fin 3 → κ) s, IsSymplecticLatticeComparison R y s → IsSymplecticLatticeComparison R ((f.pow l).cont_diff_at_complex_linear_apply y) (ψ.cont_diff_at_complex_linear_apply s)
  base : ∀ y : Fin 3 → κ, (∀ s, IsSymplecticLatticeComparison R ((f.pow l).cont_diff_at_complex_linear_apply y) s) → ∀ s, IsSymplecticLatticeComparison R y s
def differential_locus_condition (f : DifferentialLieComparison κ 2) (Y : Set (polynomial_jacobian_condition_1 → κ)) : Prop := ∀ l ψ R (A : Fin 2 → MvPolynomial polynomial_jacobian_condition_1 κ) e, InvariantPolynomialCorrespondence f l ψ R →
  (∀ i, bidegree_condition_3 (A i) e) → (∀ z ∈ Y, IsSymplecticLatticeComparison R (z ∘ .inl) fun i => eval z (A i)) →
  (∀ z ∈ Y, ∀ s, IsSymplecticLatticeComparison R (z ∘ .inl) s) ∨ ∃ c : Fin 2 → κ, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * eval z (A i) = 0
def LieGeneratingWeights (Y : Set (polynomial_jacobian_condition_1 → κ)) : Prop := ∀ G : GeneratedDegreeBound κ 2, CommonFormallyEtaleHypersurfaceChart G → ∃ z ∈ Y, eval (z ∘ .inl) G ≠ 0
def cross_ratios_in_subfield (f : DifferentialLieComparison κ 2) (kt : Subfield κ) (Y : Set (polynomial_jacobian_condition_1 → κ)) : Prop := ∀ A B, respects_degree_bound f A → respects_degree_bound f B →
  A.totalDegree = B.totalDegree → ∀ z ∈ Y, ∀ z' ∈ Y,
    eval (z ∘ .inl) A * eval (z' ∘ .inl) B / (eval (z ∘ .inl) B * eval (z' ∘ .inl) A) ∈ kt

structure ProjectiveOrbitConditions (f : DifferentialLieComparison κ 2) {P : Type} (p : ℤ → P → Fin 3 → Ω) (φ : ℤ → P → P) (e : ℤ → ℕ) (N : ℤ → Set P → Prop)
    (Z₂ : ℤ → GeneratedDegreeBound κ 2 → Set P) : Prop where
  ne : ∀ j a, p j a ≠ 0
  app : ∀ j a, ∃ c : Ω, p (j + 1) (φ j a) = c • f.cont_diff_at_complex_linear_apply (p j a)
  deg : (∀ j, 0 < e j ∧ e j ≤ f.d ^ 2) ∧ ∀ i : ℕ, f.d ^ i ≤ f.d * ∏ l ∈ Finset.range i, e l
  mono : ∀ j s s', s ⊆ s' → N j s' → N j s
  union : ∀ j s s', N j s → N j s' → N j (s ∪ s')
  pre : ∀ j s, N (j + 1) s ↔ N j (φ j ⁻¹' s)
  prime_degree_bounds_map_cast_int_matrix : ∀ j s, N j s → N (j + 1) (φ j '' s)
  card : ∀ j, N (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ e j}
  inj : ∀ j a a', φ j a = φ j a' → (∃ c : Ω, p j a' = c • p j a) → aeval (p j a) f.exists_section_derivative_matrix ≠ 0 → a = a'
  sub : ∀ j A, ∀ a ∈ Z₂ j A, aeval (p j a) A = 0
  mul : ∀ j A B a, CommonFormallyEtaleHypersurfaceChart A → CommonFormallyEtaleHypersurfaceChart B →
    (a ∈ Z₂ j (A * B) ↔ a ∈ Z₂ j A ∨ a ∈ Z₂ j B ∨ aeval (p j a) A = 0 ∧ aeval (p j a) B = 0)
  pull : ∀ j, ∃ s, N j s ∧ ∀ A, CommonFormallyEtaleHypersurfaceChart A → ∀ a ∉ s, (a ∈ Z₂ j (f.pull A) ↔ φ j a ∈ Z₂ (j + 1) A)
  eventually_distance_bound_of_rationality : ∀ j (A B : GeneratedDegreeBound κ 2), CommonFormallyEtaleHypersurfaceChart A → CommonFormallyEtaleHypersurfaceChart B → IsRelPrime A B → N j {a | aeval (p j a) A = 0 ∧ aeval (p j a) B = 0}
  sq : ∀ j H, CommonFormallyEtaleHypersurfaceChart H → (∀ u, Squarefree ((f.pow u).pull H)) → N j (Z₂ j H)
abbrev DifferentialGeneratingSystem (κ : Type) [Field κ] : Type := FractionRing (GeneratedDegreeBound κ 2)
def exists_fraction_of_adjoin_eq (A B : GeneratedDegreeBound κ 2) : DifferentialGeneratingSystem κ := algebraMap _ _ A / algebraMap _ _ B
def local_pair_relation (κ : Type) [Field κ] : IntermediateField κ (DifferentialGeneratingSystem κ) := adjoin κ (Set.range fun i : Fin 3 × Fin 3 => exists_fraction_of_adjoin_eq (X i.1) (X i.2))
structure RelativelyClosedPullbackField (f : DifferentialLieComparison κ 2) (T : Set (GeneratedDegreeBound κ 2)) (O : IntermediateField κ (DifferentialGeneratingSystem κ)) : Prop where
  lt : O < local_pair_relation κ
  vanishing_of_monomial_relations : ∀ a ∈ local_pair_relation κ, IsAlgebraic O a → a ∈ O
  pull : ∀ A B, exists_fraction_of_adjoin_eq A B ∈ O → exists_fraction_of_adjoin_eq (f.pull A) (f.pull B) ∈ O
  bounded_rename_monomial_mul_var : ∀ (r m : ℕ) (A : Fin (r + 1) → GeneratedDegreeBound κ 2), (∀ i, A i ∈ T ∧ A i ≠ 0 ∧ (A i).IsHomogeneous m) → ∑ i, A i = 0 →
    LinearIndependent κ (fun i : Fin r => A i.succ) → ∀ i, exists_fraction_of_adjoin_eq (A i) (A 0) ∈ O

structure BoundedRealizationChain (f : DifferentialLieComparison κ 2) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → GeneratedDegreeBound Ω 1) (q : ℕ → GeneratedDegreeBound Ω 2) (φ : ℕ → DifferentialLieComparison Ω 1) : Prop where
  pr : ∀ j, m j ≤ b ∧ IntegralFieldRealization (m j) (ι j) (q j)
  step : ∀ j, ∃ c : Ω, ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (map (algebraMap κ Ω) (f.F i))
def One (f : DifferentialLieComparison κ 2) (ι : Fin 3 → GeneratedDegreeBound Ω 1) : Prop := ∀ (l : ℕ) (Z : Finset (GeneratedDegreeBound κ 2)), 0 < l → Z.Nonempty →
  (∀ G ∈ Z, CommonFormallyEtaleHypersurfaceChart G) → (∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).cont_diff_at_complex_linear_apply y) G = 0) →
  ∀ t t' : Fin 2 → Ω, t ≠ 0 → (∀ G ∈ Z, aeval (field_range_le_of_ratios_generate ι t) G = 0 ∧ aeval (field_range_le_of_ratios_generate ι t') G = 0) → ∃ c : Ω, t' = c • t
structure DifferentialComparisonFamily (f : DifferentialLieComparison κ 2) (kt : Subfield κ) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → GeneratedDegreeBound κ 1) (q : ℕ → GeneratedDegreeBound κ 2)
    (φ : ℕ → DifferentialLieComparison κ 1) (Y : ℕ → Set (polynomial_jacobian_condition_1 → κ)) : Prop where
  differential_span_of_derivation_stability : BoundedRealizationChain f b m ι q φ
  exists_small_power_specialization : ∀ j i, GeneratedFunctionAlgebra kt ((φ j).F i)
  ne : ∀ i j, q i ∣ q j → i = j
  one : ∀ j, One f (ι j)
  balancing_of_weighted_automorphy : ∀ j, (∀ z ∈ Y j, z ∘ .inl = field_range_le_of_ratios_generate (ι j) (z ∘ .inr)) ∧ ∀ G : GeneratedDegreeBound κ 1, CommonFormallyEtaleHypersurfaceChart G → ∃ z ∈ Y j, eval (z ∘ .inr) G ≠ 0
  fx : ∀ j, differential_locus_condition f (Y j)
structure PlaneCurveParametrizationData (f : DifferentialLieComparison κ 2) (kt : Subfield κ) (h_arg_6767 : Subfield Ω) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → GeneratedDegreeBound Ω 1)
    (q : ℕ → GeneratedDegreeBound Ω 2) (φ : ℕ → DifferentialLieComparison Ω 1) : Prop where
  differential_span_of_derivation_stability : BoundedRealizationChain f b m ι q φ
  vanishing_of_monomial_relations : filtered_span_condition h_arg_6767
  exists_small_power_specialization : ∀ j i, GeneratedFunctionAlgebra h_arg_6767 ((φ j).F i)
  homogeneous_system_of_integral_extension : TorusCoordinateRealization kt (Subtype.val : h_arg_6767 → Ω)
  gen : ∀ G : GeneratedDegreeBound κ 2, q 0 ∣ map (algebraMap κ Ω) G → G = 0
  one : One f (ι 0)
  fx : ∀ l ψ R (M : Matrix (Fin 2) (Fin 2) Ω), InvariantPolynomialCorrespondence f l ψ R → M.det ≠ 0 → (∀ t, IsSymplecticLatticeComparison R (field_range_le_of_ratios_generate (ι 0) t) (M *ᵥ t)) → ∀ P ∈ R, P = 0
def comp (φ : ℕ → DifferentialLieComparison Ω 1) : ℕ → DifferentialLieComparison Ω 1
  | 0 => DifferentialLieComparison.tendsto_of_flat_valuation_transfer Ω 1
  | n + 1 => (comp φ n).differential_lie_comparison (φ n)
def triple_place_condition (Φ : DifferentialLieComparison Ω 1) : Prop := ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧
  ∀ t ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M *ᵥ t) Φ.exists_section_derivative_matrix = 0

def uniform_lie_comparison (P : ∀ (κ : Type) [Field κ], DifferentialLieComparison κ 2 → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (f : DifferentialLieComparison κ 2), 2 ≤ f.d → P κ f
def binary_lie_comparison_property (P : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], DifferentialLieComparison κ 2 → Prop) : Prop :=
  ∀ (κ Ω : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (f : DifferentialLieComparison κ 2), 2 ≤ f.d → P κ Ω f

def polynomial_field_relation_condition_1 : Prop := (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ) (f : DifferentialLieComparison κ N), (∀ p, Prime p → ∃ q, Prime q ∧
    (CommonFormallyEtaleHypersurfaceChart p → CommonFormallyEtaleHypersurfaceChart q) ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a) ∧ ∀ a b, IsRelPrime a b → IsRelPrime (f.pull a) (f.pull b)) ∧
  binary_lie_comparison_property fun κ Ω _ _ _ f => ∀ x : Fin 3 → Ω, AlgebraicIndependent κ x → (∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a) →
    ∃ φ : Ω →ₐ[κ] Ω, Function.Bijective φ ∧ ∀ l, Lift (f.pow l).F x (φ ^ l)
def ratio_multiplier_intermediate_valuation_condition : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] m (ι : Fin 3 → GeneratedDegreeBound κ 1) q, IntegralFieldRealization m ι q →
  (∀ G, CommonFormallyEtaleHypersurfaceChart G → (bind₁ ι G = 0 ↔ q ∣ G)) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (t : Fin 2 → Ω), Transcendental κ (t 0 / t 1) → t 0 / t 1 ∈ adjoin κ (exists_intermediate_field_with_indep_generators (field_range_le_of_ratios_generate ι t))) ∧
  (∀ ι', IntegralFieldRealization m ι' q → ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧ ∀ t : Fin 2 → κ, field_range_le_of_ratios_generate ι' t = field_range_le_of_ratios_generate ι (M *ᵥ t)) ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω], IntegralFieldRealization m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q)) ∧
  ∀ (f : DifferentialLieComparison κ 2) (φ : DifferentialLieComparison κ 1) (ι' : Fin 3 → GeneratedDegreeBound κ 1) m' (c : κ), (∀ i, (ι' i).IsHomogeneous m') → c ≠ 0 →
    (∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) → ∀ (t t' : Fin 2 → κ) (a a' : κ), φ.cont_diff_at_complex_linear_apply t' = a • φ.cont_diff_at_complex_linear_apply t →
      field_range_le_of_ratios_generate ι t' = a' • field_range_le_of_ratios_generate ι t → eval (field_range_le_of_ratios_generate ι t) f.exists_section_derivative_matrix ≠ 0 → ∃ a'' : κ, t' = a'' • t
def intermediate_field_polynomial_condition_29 : Prop := uniform_lie_comparison fun _ _ f => ∀ q c, Prime q → q.IsHomogeneous 3 → f.pull q ≠ C c * q ^ f.d
def intermediate_field_polynomial_condition_39 : Prop := uniform_lie_comparison fun _ _ f => respects_degree_bound f f.exists_section_derivative_matrix → residue_polynomial_condition f ∨ cross_ratio_in_subfield f
def coordinate_projection_polynomial_condition : Prop := binary_lie_comparison_property fun κ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → RationalBoxApproximation (f.pow l) x φ u → u ∈ adjoin κ (exists_intermediate_field_with_indep_generators x) → cross_ratio_in_subfield f
def polynomial_extension_criterion : Prop := binary_lie_comparison_property fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  ∃ G : GeneratedDegreeBound Ω 2, G ≠ 0 ∧ ∀ q, point_lies_in_open f b q → eval x q = 0 → q ∣ G
def coordinate_field_generation : Prop := binary_lie_comparison_property fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  (∀ q, point_lies_in_open f b q → eval x q = 0 → (∀ c ∈ eval_two_relation_of_algebraic_coefficients q, IsAlgebraic (adjoin κ (exists_intermediate_field_with_indep_generators x)) c) ∧ trdeg_of_independent_coordinate_polynomials κ (eval_two_relation_of_algebraic_coefficients q) = 1) ∧
  ∀ φ : Ω →ₐ[κ] Ω, (∀ i, φ (x i) = f.cont_diff_at_complex_linear_apply x i) → Function.Bijective φ → ∃ l, 0 < l ∧ ∀ q, point_lies_in_open f b q → eval x q = 0 →
    q ∣ up Ω (f.pow l) (map ((φ ^ l : Ω →ₐ[κ] Ω) : Ω →+* Ω) q) ∧ ∀ c ∈ eval_two_relation_of_algebraic_coefficients q, (φ ^ l) c ∈ adjoin κ (eval_two_relation_of_algebraic_coefficients q)
def annihilator_analytic_continuation : Prop := binary_lie_comparison_property fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ (q : GeneratedDegreeBound Ω 2), Lift f.F x φ → Prime q → CommonFormallyEtaleHypersurfaceChart q → eval x q = 0 →
  trdeg_of_independent_coordinate_polynomials κ (eval_two_relation_of_algebraic_coefficients q) = 1 → q ∣ up Ω f (map (φ : Ω →+* Ω) q) → ∀ x', f.cont_diff_at_complex_linear_apply x' = f.cont_diff_at_complex_linear_apply x →
    ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = x' ∧ ∀ c ∈ eval_two_relation_of_algebraic_coefficients q, σ (φ c) = φ c
def absolute_value_hypothesis : Prop := binary_lie_comparison_property fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ u, RationalBoxApproximation f x φ u → ∀ y : Fin 3 → κ, Base x u (f.cont_diff_at_complex_linear_apply y) → Base x u y
def residue_polynomial_of_rational_box_approx : Prop := binary_lie_comparison_property fun _ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → RationalBoxApproximation (f.pow l) x φ u → residue_polynomial_condition f
def field_generation_condition_9 : Prop := uniform_lie_comparison fun κ _ f => ∀ b (E : GeneratedDegreeBound κ 2), point_lies_in_open f b E → respects_degree_bound f E ∨ residue_polynomial_condition f
def intermediate_field_evaluation_condition_2 : Prop := uniform_lie_comparison fun κ _ f => ∀ (T : Set (GeneratedDegreeBound κ 2)) O E, RelativelyClosedPullbackField f T O → Prime E → CommonFormallyEtaleHypersurfaceChart E → ¬ respects_degree_bound f E →
  (∀ A n u, A ∣ (∏ i ∈ Finset.range u, (f.pow i).pull E) ^ n → A ∈ T) → cross_ratio_in_subfield f
def exists_open_point_of_projective_orbit : Prop := binary_lie_comparison_property fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ E j, ProjectiveOrbitConditions f p φ e N Z₂ → Prime E →
  E ∣ f.exists_section_derivative_matrix → ¬ respects_degree_bound f E → ¬ N j {a | aeval (p j a) E = 0} → ∃ b, point_lies_in_open f b E
def field_generators_condition : Prop := uniform_lie_comparison fun _ _ f => ∀ kt Y, filtered_span_condition kt → residue_polynomial_condition f → LieGeneratingWeights Y → cross_ratios_in_subfield f kt Y → polynomial_system_over_subfield kt f.d f.F ∨ cross_ratio_in_subfield f
def no_independent_triple : Prop := binary_lie_comparison_property fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ O kt Y, ProjectiveOrbitConditions f p φ e N Z₂ →
  RelativelyClosedPullbackField f {A | ∀ j, N j {a | aeval (p j a) A = 0}} O → filtered_span_condition kt → LieGeneratingWeights Y → cross_ratios_in_subfield f kt Y → differential_locus_condition f Y → polynomial_system_over_subfield kt f.d f.F
def product_locus_dimension_bound_1 : Prop := uniform_lie_comparison fun κ _ f => ∀ kt b m ι q φ Y, filtered_span_condition kt → DifferentialComparisonFamily f kt b m ι q φ Y → ∃ (Ω : Type) (_ : Field Ω)
  (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (h_arg_6767 : Subfield Ω), ∃ m ι q φ, PlaneCurveParametrizationData f kt h_arg_6767 b m ι q φ
def differential_span_height_comparison : Prop := binary_lie_comparison_property fun _ Ω _ _ _ f => ∀ kt (h_arg_6767 : Subfield Ω) b m ι q φ, PlaneCurveParametrizationData f kt h_arg_6767 b m ι q φ → ∃ n, triple_place_condition (comp φ n)
def not_weighted_action_of_rational_exponent : Prop := binary_lie_comparison_property fun _ Ω _ _ _ f => ∀ kt (h_arg_6767 : Subfield Ω) b m ι q φ n, filtered_span_condition kt → PlaneCurveParametrizationData f kt h_arg_6767 b m ι q φ →
  triple_place_condition (comp φ n) → polynomial_system_over_subfield kt f.d f.F

def intermediate_field_polynomial_condition_11 : Prop := polynomial_field_relation_condition_1 → intermediate_field_polynomial_condition_29 → intermediate_field_polynomial_condition_39
def arithmetic_polynomial_condition_4 : Prop := polynomial_field_relation_condition_1 → coordinate_projection_polynomial_condition
def intermediate_polynomial_bound_8 : Prop := polynomial_field_relation_condition_1 → polynomial_extension_criterion
def interfield_polynomial_condition : Prop := polynomial_field_relation_condition_1 → polynomial_extension_criterion → coordinate_field_generation
def frame_iteration_condition : Prop := polynomial_field_relation_condition_1 → annihilator_analytic_continuation → absolute_value_hypothesis
def intermediate_polynomial_hypothesis_1 : Prop := polynomial_field_relation_condition_1 → intermediate_field_polynomial_condition_5 → absolute_value_hypothesis → residue_polynomial_of_rational_box_approx
def intermediate_polynomial_criterion_1 : Prop := polynomial_field_relation_condition_1 → coordinate_field_generation → residue_polynomial_of_rational_box_approx → field_generation_condition_9
def polynomial_field_dependence_condition : Prop := polynomial_field_relation_condition_1 → coordinate_projection_polynomial_condition → intermediate_field_evaluation_condition_2
def intermediate_field_polynomial_hypothesis_1 : Prop := polynomial_field_relation_condition_1 → exists_open_point_of_projective_orbit
def intermediate_field_polynomial_condition_68 : Prop := polynomial_field_relation_condition_1 → polynomial_relation_condition_18 → coordinate_projection_polynomial_condition → field_generators_condition
def analytic_extension_of_field_generators : Prop := intermediate_field_polynomial_condition_39 → field_generation_condition_9 → intermediate_field_evaluation_condition_2 → exists_open_point_of_projective_orbit → field_generators_condition → no_independent_triple
def product_dimension_of_stabilizer_lift : Prop := ratio_multiplier_intermediate_valuation_condition → product_locus_dimension_bound_1
def valuation_of_analytic_continuation_2 : Prop := polynomial_field_relation_condition_1 → ratio_multiplier_intermediate_valuation_condition → coordinate_field_generation → annihilator_analytic_continuation → differential_span_height_comparison
def polynomial_field_extension_condition_2 : Prop := polynomial_field_relation_condition_1 → ratio_multiplier_intermediate_valuation_condition → coordinate_field_generation → absolute_value_hypothesis → polynomial_descent_of_iterate → continuous_differential_condition → not_weighted_action_of_rational_exponent

end
end AlgebraicCoordinates_1.admissible_local_sections
