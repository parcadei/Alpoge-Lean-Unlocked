import P.RelationPathCondition_M46917
import P.PadicComplexValuation_M96989
import P.NumberFieldPolynomialEstimate_M56420
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.C
open MvPolynomial Module Matrix AlgebraicCoordinates_1.admissible_local_sections
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1)
noncomputable section

abbrev MonomialPhaseOperator (N : ℕ) : Type := E291425.DifferentialLieComparison base_field N
abbrev is_polynomial_map (N : ℕ) : Type := GeneratedDegreeBound base_field N
abbrev number_field_coordinates (N : ℕ) : Type := Fin (N + 1) → base_field
def FermionicVacuumRelations (f : MonomialPhaseOperator 2) (y : number_field_coordinates 2) : Prop := ∃ (m n : ℕ) (c : base_field), m < n ∧ f.cont_diff_at_complex_linear_apply^[n] y = c • f.cont_diff_at_complex_linear_apply^[m] y
def BoundedLieFiltration (f : MonomialPhaseOperator 2) (g : GL (Fin 3) base_field) (U : ℝ) : Prop := ∀ y, FermionicVacuumRelations f y → affineHeight_1 (g.1 *ᵥ y) ≤ U
def corrected_block_apply (A : is_polynomial_map 2) : ℝ := affineHeight_1 fun α : A.support => A.coeff α
def WeightedIrreducibilityBounds (f : MonomialPhaseOperator 2) (H : ℝ) : Prop := 2 ≤ f.d ∧ 1 ≤ H ∧ BoundedLieFiltration f 1 H ∧ ∀ i α, affineHeight_1 ![1, (f.F i).coeff α] ≤ H
def LevelFieldConditions (k : ℕ) (A : is_polynomial_map 2) : Prop := CommonFormallyEtaleHypersurfaceChart A ∧ A.totalDegree ≤ k
def SurjectiveParabolicLieEndomorphism (e : ℕ) (A : Fin 2 → is_polynomial_map 2) : Prop := ∀ i, (A i).IsHomogeneous e
def ModularBranchData (f : MonomialPhaseOperator 2) (e : ℕ) (A : Fin 2 → is_polynomial_map 2) (ψ : MonomialPhaseOperator 1) : Prop := SurjectiveParabolicLieEndomorphism e A ∧ ψ.d = f.d ∧ ∀ i, f.pull (A i) = bind₁ A (ψ.F i)
def linear_transform_condition {κ : Type} [Field κ] (A B : Fin 2 → GeneratedDegreeBound κ 2) : Prop := ¬ AlgebraicIndependent κ ![exists_fraction_of_adjoin_eq (A 0) (A 1), exists_fraction_of_adjoin_eq (B 0) (B 1)]
def ideal_tuple_condition (k : ℕ) (ι : Fin 3 → is_polynomial_map 1) (A : Fin 2 → is_polynomial_map 2) : Prop := ∃ (k' : ℕ) (a : Fin 2 → is_polynomial_map 1), k' ≤ k ∧ a ≠ 0 ∧
  (∀ i, (a i).IsHomogeneous k') ∧ ∑ i, a i * bind₁ ι (A i) = 0
def integral_matrix_candidates (ι : Fin 3 → is_polynomial_map 1) (A : is_polynomial_map 2) : Set scaled_corrections_mem_valuation_subring := {a | eval (field_range_le_of_ratios_generate ι a.rep) A = 0}
def CompactDomainData (ι : Fin 3 → is_polynomial_map 1) (t : number_field_coordinates 1) : Prop := ¬ LinearIndependent base_field fun (s : Fin 2) (i : Fin 3) => eval t (pderiv s (ι i))
def phase_polynomial_compatibility (f : MonomialPhaseOperator 2) (E : is_polynomial_map 2) (L : ℕ) : Prop := Prime E ∧ CommonFormallyEtaleHypersurfaceChart E ∧
  ∀ s t, s < t → t ≤ L → ∀ V, Prime V → E ∣ (f.pow s).pull V → ¬ E ∣ (f.pow t).pull V
def CoprimeSumHypotheses (β : ℕ) (E : Fin 4 → is_polynomial_map 2) : Prop := (∀ i, Prime (E i) ∧ LevelFieldConditions β (E i)) ∧ ∀ i j, E i ∣ E j → i = j
def BoundedLevelPresentation (f : MonomialPhaseOperator 2) (J β : ℕ) (H : ℝ) : Prop := ∃ E V : Fin 4 → is_polynomial_map 2, CoprimeSumHypotheses β E ∧
  ∀ i, LevelFieldConditions β (V i) ∧ corrected_block_apply (V i) ≤ H ∧ E i ∣ (f.pow J).pull (V i)
def recursive_degree_bound_1 {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (f : E291425.DifferentialLieComparison κ 2) (b n : ℕ) (q : GeneratedDegreeBound Ω 2) : Prop :=
  CommonFormallyEtaleHypersurfaceChart q ∧ ∀ i ≤ n, ∃ r, CommonFormallyEtaleHypersurfaceChart r ∧ r.totalDegree ≤ b ∧ q ∣ AlgebraicCoordinates_1.admissible_local_sections.up Ω (f.pow i) r
structure HomogeneousMonomialCircuit (E : Fin 4 → is_polynomial_map 2) (e r : ℕ) (M : Fin (r + 3) → is_polynomial_map 2) : Prop where
  mon : ∀ k, ∃ (c : base_field) (a : Fin 4 → ℕ), c ≠ 0 ∧ M k = C c * ∏ i, E i ^ a i
  hom : ∀ k, (M k).IsHomogeneous e
  sum : ∑ k, M k = 0
  ind : LinearIndependent base_field fun k : Fin (r + 2) => M k.succ
def exists_rescaled_parameter_bounds {r : ℕ} (M : Fin (r + 3) → is_polynomial_map 2) : Fin 2 → is_polynomial_map 2 := ![M 1, M 2]
def hermitian_pairing_eq_twice_norm_sq (A : Fin 2 → is_polynomial_map 2) (G : is_polynomial_map 2) : is_polynomial_map 2 := (of fun i j : Fin 3 => pderiv j (![A 0, A 1, G] i)).det
def transform_polynomial_pair (A H : Fin 2 → is_polynomial_map 2) : Fin 2 → is_polynomial_map 2 := ![hermitian_pairing_eq_twice_norm_sq A (H 0) * H 1, hermitian_pairing_eq_twice_norm_sq A (H 1) * H 0]
def polynomial_map_pair_and_map_condition (A : Fin 2 → is_polynomial_map 2) (E : is_polynomial_map 2) : Prop := ∃ c : Fin 2 → base_field, c ≠ 0 ∧ E ∣ ∑ i, c i • A i
def ideal_sequence_condition (A H : Fin 2 → is_polynomial_map 2) : Prop := (∀ i, Prime (H i) ∧ CommonFormallyEtaleHypersurfaceChart (H i) ∧ ¬ H i ∣ hermitian_pairing_eq_twice_norm_sq A (H i)) ∧ ¬ H 0 ∣ H 1

def ex (δ : ℕ) : ℕ := T (220 * δ) δ
structure IsHypersurfacePresentation (δ n : ℕ) : Type 1 where
  K : Type
  [exists_bounded_conjugate_fields : Field K]
  [exists_extension_matrix_data : NumberField K]
  f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ
  σ : K →+* base_field
  (D J : ℕ)
  C : AlgebraicCoordinates_1.DifferentialEliminationSequence f σ n D (n * (finrank ℚ K * D) ^ ex δ) (3 * J)
  g : GL (Fin 3) base_field
  (U τ : ℝ)
  exi_138 : n * D ^ ex δ ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : AlgebraicCoordinates_1.Flat f σ g U
  low : ∀ j ≤ 3 * J, AlgebraicCoordinates_1.wit_100 τ (C.X j)
  reduction_of_canonical_height_hypotheses : ¬ ∃ g', AlgebraicCoordinates_1.Flat f σ g' (n * (D : ℝ) ^ ex δ * (τ + U / (δ : ℝ) ^ J))
attribute [instance] IsHypersurfacePresentation.exists_bounded_conjugate_fields IsHypersurfacePresentation.exists_extension_matrix_data
structure ScaledLaurentMonomialData (f : MonomialPhaseOperator 2) (R : ℕ) where
  m : ℕ → ℕ
  ι : ℕ → Fin 3 → is_polynomial_map 1
  q : ℕ → is_polynomial_map 2
  φ : ℕ → MonomialPhaseOperator 1
  pr : ∀ j, IntegralFieldRealization (m j) (ι j) (q j)
  step : ∀ j < R, (φ j).d * m (j + 1) = f.d * m j ∧ (φ j).d ≤ f.d ^ 2 ∧
    ∃ c : base_field, c ≠ 0 ∧ ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (f.F i)
  ne : ∀ i ≤ R, ∀ j ≤ R, q i ∣ q j → i = j
structure ChainMatrixConditions (f : MonomialPhaseOperator 2) (n J : ℕ) extends ScaledLaurentMonomialData f (3 * J) where
  D : ℕ
  (U θ : ℝ)
  X : ℕ → Set (number_field_coordinates 1)
  cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds f U
  le : ∀ j ≤ 3 * J, m j ≤ D
  exi_138 : n * D ^ ex f.d ≤ f.d ^ J
  pos : 1 ≤ θ
  gen : ∀ j ≤ 3 * J, AlgebraicCoordinates_1.GeneralPosition_1 (n * D) (X j)
  maps : ∀ j < 3 * J, ∀ t ∈ X j, ∃ c : base_field, c ≠ 0 ∧ c • (φ j).cont_diff_at_complex_linear_apply t ∈ X (j + 1)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, affineHeight_1 t ≤ θ
  t1 : ∀ j ≤ 2 * J, ∀ (k : ℕ) V, LevelFieldConditions k V → corrected_block_apply V ≤ k * U → ¬ q (j + J) ∣ V → ∀ t,
    eval (field_range_le_of_ratios_generate (ι j) t) ((f.pow J).pull V) = 0 → affineHeight_1 t ≤ (k + 2) ^ 3 * θ
  t2 : ∀ i ≤ 2 * J, ∀ j ≤ 2 * J, i ≠ j → ∀ t, eval (field_range_le_of_ratios_generate (ι j) t) (q i) = 0 → affineHeight_1 t ≤ θ
  matrix_submodule_bound_combined : ∀ j ≤ 2 * J, ∀ k ≤ J, ∀ t, CompactDomainData (fun i => bind₁ (ι j) ((f.pow k).F i)) t → affineHeight_1 t ≤ θ
  one : ∀ j ≤ 3 * J, ∀ (l k : ℕ) (G : is_polynomial_map 2) (Z : Set (number_field_coordinates 2)), 0 < l → LevelFieldConditions k G → k * f.d ^ l ≤ n → (∀ y ∈ Z, eval y G = 0) →
    (∀ y ∈ Z, ∀ c : base_field, c • y ∈ Z) → (∀ y, y ∈ Z ↔ (f.pow l).cont_diff_at_complex_linear_apply y ∈ Z) → {a : scaled_corrections_mem_valuation_subring | field_range_le_of_ratios_generate (ι j) a.rep ∈ Z}.Subsingleton
  fx : ∀ l e A ψ, 0 < l → T 40 (f.d + l + e) ≤ n → ModularBranchData (f.pow l) e A ψ → ∀ j ≤ 3 * J, ideal_tuple_condition 0 (ι j) A
  reduction_of_canonical_height_hypotheses : ∀ g, ¬ BoundedLieFiltration f g (n * D * θ)
def ChainMatrixConditions.SelfAdjointLieProjection {f n J} (c : ChainMatrixConditions f n J) (k : ℕ) (A : Fin 2 → is_polynomial_map 2) (j : ℕ) : Prop :=
  AlgebraicCoordinates_1.uniform_polynomial_criterion k (c.X j) fun t => affineHeight_1 (fun i => eval (field_range_le_of_ratios_generate (c.ι j) t) (A i)) ≤ k * c.D * c.θ

def differential_locus_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ n D m l e : ℕ) (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (σ : K →+* base_field) (C : AlgebraicCoordinates_1.HomogeneousEliminationData σ m)
  (X : Set (AlgebraicCoordinates_1.finite_coordinate_space K 1)) (F : MonomialPhaseOperator 2) A ψ, 2 ≤ δ → F.d = δ → (∀ i, F.F i = map σ (f.F i)) → m ≤ D →
  AlgebraicCoordinates_1.GeneralPosition_1 (n * (finrank ℚ K * D) ^ 1100) X → (∀ t ∈ X, f.FermionicVacuumRelations fun i => eval t (C.ι i)) → 0 < l → T 40 (δ + l + e) ≤ n →
  ModularBranchData (F.pow l) e A ψ → ideal_tuple_condition 0 (fun i => map σ (C.ι i)) A
def minor_function_space : Prop := ∀ δ n, 2 ≤ δ → T 30 δ ≤ n → ∀ d : IsHypersurfacePresentation δ (n * n), ∃ f : MonomialPhaseOperator 2, f.d = δ ∧ Nonempty (ChainMatrixConditions f n d.J)
def general_type_finite_sup_condition : Prop := ∀ f R (c : ScaledLaurentMonomialData f R) j k, j + k ≤ R → (comp (fun i => c.φ (j + i)) k).d * c.m (j + k) = f.d ^ k * c.m j ∧
  ∃ a : base_field, a ≠ 0 ∧ ∀ i, (comp (fun i => c.φ (j + i)) k).pull (c.ι (j + k) i) = C a * bind₁ (c.ι j) ((f.pow k).F i)
def number_field_mv_polynomial_condition : Prop := ∀ (F : MonomialPhaseOperator 2) (Φ : MonomialPhaseOperator 1) m ι q (ι' : Fin 3 → is_polynomial_map 1) (a : base_field), IntegralFieldRealization m ι q → a ≠ 0 →
  (∀ i, Φ.pull (ι' i) = C a * bind₁ ι (F.F i)) → (integral_matrix_candidates ι F.exists_section_derivative_matrix).Subsingleton → Φ.d < 2 * m
def has_prime_valuation_power_bound : Prop := ∀ (κ : Type) [Field κ] (e : ℕ) (A B : Fin 3 → GeneratedDegreeBound κ 2) (d : Fin 3 → ℕ), (∀ i, d i ≤ e ∧ B i ≠ 0 ∧
  (A i).IsHomogeneous (d i) ∧ (B i).IsHomogeneous (d i)) → ∃ R : MvPolynomial (Fin 3) κ, R ≠ 0 ∧ R.totalDegree ≤ T 2 e ∧
    aeval (fun i => exists_fraction_of_adjoin_eq (A i) (B i)) R = 0
def analytic_differentiability_condition_3 : Prop := ∀ e d d' A B, d ≤ e → d' ≤ e → SurjectiveParabolicLieEndomorphism d A → SurjectiveParabolicLieEndomorphism d' B → ¬ linear_transform_condition A B → ∃ G, LevelFieldConditions (T 4 e) G ∧
  ∀ m ι q k, IntegralFieldRealization m ι q → ¬ q ∣ G → ideal_tuple_condition k ι A → ideal_tuple_condition k ι B → m ≤ T 4 e * k
def arithmetic_orbit_condition_1 : Prop := ∀ (f : MonomialPhaseOperator 2) e P, 2 ≤ f.d → SurjectiveParabolicLieEndomorphism e P → LinearIndependent base_field P → linear_transform_condition P (fun i => f.pull (P i)) →
  (∃ e' ≤ e, ∃ A ψ, ModularBranchData f e' A ψ ∧ ∃ (ρ : MonomialPhaseOperator 1) (h : is_polynomial_map 2), ∀ i, P i = h * bind₁ A (ρ.F i)) ∧
    (Prime (P 0) → ∃ ψ, ModularBranchData f e P ψ)
def etale_solution_specialization_lift : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k₀ : Subfield k) (f : E291425.DifferentialLieComparison k 2) (e : ℕ)
  (P : Fin 2 → GeneratedDegreeBound k 2) (Y : Set (Fin 3 → k)), AlgebraicCoordinates_1.MarkedFrame.filtered_span_condition k₀ → 2 ≤ f.d → (∀ i, (P i).IsHomogeneous e) →
  ¬ linear_transform_condition P (fun i => f.pull (P i)) → AlgebraicCoordinates_1.GeneralPosition_1 (T 4 (e + f.d)) Y →
  (∀ y ∈ Y, ∀ i ≤ 2, ∃ a ∈ k₀, eval (f.cont_diff_at_complex_linear_apply^[i] y) (P 0) = a * eval (f.cont_diff_at_complex_linear_apply^[i] y) (P 1)) → AlgebraicCoordinates_1.MarkedFrame.polynomial_system_over_subfield k₀ f.d f.F
def arithmetic_polynomial_condition_13 : Prop := ∀ (f : MonomialPhaseOperator 2) (H : ℝ), 2 ≤ f.d → 1 ≤ H → (∀ i α, affineHeight_1 ![1, (f.F i).coeff α] ≤ H) → BoundedLieFiltration f 1 ((T 10 f.d : ℕ) * H)
def arithmetic_vanishing_condition_1 : Prop := ∀ (f : MonomialPhaseOperator 2) e P (Y : Set (number_field_coordinates 2)) (H : ℝ), 2 ≤ f.d → 1 ≤ H → SurjectiveParabolicLieEndomorphism e P → ¬ linear_transform_condition P (fun i => f.pull (P i)) →
  AlgebraicCoordinates_1.GeneralPosition_1 (T 6 (e + f.d)) Y → (∀ y ∈ Y, ∀ i ≤ 2, affineHeight_1 (fun s => eval (f.cont_diff_at_complex_linear_apply^[i] y) (P s)) ≤ H) →
    ∃ g, BoundedLieFiltration f g ((T 50 (e + f.d) : ℕ) * H)
def number_field_polynomial_condition_102 : Prop := ∀ f n J (c : ChainMatrixConditions f n J) l e P, 0 < l → T 40 (f.d + l + e) ≤ n → SurjectiveParabolicLieEndomorphism e P → LinearIndependent base_field P →
  linear_transform_condition P (fun i => (f.pow l).pull (P i)) → ∀ j ≤ 3 * J, ideal_tuple_condition 0 (c.ι j) P
def number_field_polynomial_bound_16 : Prop := ∀ f n J (c : ChainMatrixConditions f n J) l e k P (S : Finset ℕ), 0 < l → T 60 (f.d + l + e + k) ≤ n → SurjectiveParabolicLieEndomorphism e P →
  LinearIndependent base_field P → T 10 (f.d + l + e) < ∑ j ∈ S, c.m j → (∀ j ∈ S, j + 2 * l ≤ 3 * J ∧ ∀ i ≤ 2, c.SelfAdjointLieProjection k P (j + i * l)) →
    ∀ j ≤ 3 * J, ideal_tuple_condition 0 (c.ι j) P
def arithmetic_degree_condition_3 : Prop := ∀ β E, CoprimeSumHypotheses β E → ∃ e r M, e + r ≤ T 4 β ∧ HomogeneousMonomialCircuit E e r M
def arithmetic_field_condition_2 : Prop := ∀ (τ : Type) [Fintype τ] (N : ℕ) (G : τ → is_polynomial_map 1) (H : ℝ), 0 ≤ H → (∀ k, G k ≠ 0 ∧ (G k).IsHomogeneous N ∧
  ∀ t, eval t (G k) = 0 → affineHeight_1 t ≤ H) → ∃ a : τ → base_field, (∀ k, a k ≠ 0 ∧ ∀ α, affineHeight_1 ![1, a k * (G k).coeff α] ≤ N * (H + 1)) ∧
    ∀ t, affineHeight_1 (fun k => a k * eval t (G k)) ≤ Fintype.card τ * N * (H + affineHeight_1 t + 1)
def arithmetic_height_condition_22 : Prop := ∀ E e r M (Y : Set (number_field_coordinates 2)) (a : Fin (r + 3) → base_field) (H : ℝ), HomogeneousMonomialCircuit E e r M → AlgebraicCoordinates_1.GeneralPosition_1 e Y → 1 ≤ H → (∀ k, a k ≠ 0) →
  (∀ y ∈ Y, affineHeight_1 (fun k => a k * eval y (M k)) ≤ H) → ∀ y ∈ Y, affineHeight_1 (fun s => eval y (exists_rescaled_parameter_bounds M s)) ≤ (r + 5) ^ 3 * H
def padic_differential_family : Prop := ∀ b m ι q, IntegralFieldRealization m ι q → exists_ring_maps_with_nilpotent_images (T 20 b) 1 ≤ m → ∀ A, LevelFieldConditions b A →
  (∀ B, LevelFieldConditions b B → IsRelPrime A B → (integral_matrix_candidates ι A ∩ integral_matrix_candidates ι B).encard ≤ (8 * m : ℕ)) ∧
    (Squarefree A → {a : scaled_corrections_mem_valuation_subring | parameter_pair_condition (bind₁ ι A) a.rep}.encard ≤ (8 * m : ℕ))
def ScaledLaurentMonomialData.differential_family_bound {f R} (c : ScaledLaurentMonomialData f R) (L j₀ : ℕ) : Prop :=
  L ≤ j₀ ∧ j₀ + L ≤ R ∧ exists_ring_maps_with_nilpotent_images (T 25 L) 1 ≤ c.m j₀ ∧ ∀ i ≤ L, c.m (j₀ + i) ≤ f.d * c.m j₀
structure MonotoneOrbitBounds {f R} (c : ScaledLaurentMonomialData f R) (j₀ w b u : ℕ) (N : ℕ → ℕ → Set scaled_corrections_mem_valuation_subring → Prop) (φ : ℕ → scaled_corrections_mem_valuation_subring → scaled_corrections_mem_valuation_subring) : Prop where
  app : ∀ j < j₀ + w, ∀ a, ∃ x : base_field, field_range_le_of_ratios_generate (c.ι (j + 1)) (φ j a).rep = x • f.cont_diff_at_complex_linear_apply (field_range_le_of_ratios_generate (c.ι j) a.rep)
  mono : ∀ k k' j s s', k ≤ k' → s ⊆ s' → N k j s' → N k' j s
  union : ∀ k k' j s s', N k j s → N k' j s' → N (k + k') j (s ∪ s')
  pre : ∀ k, ∀ j < j₀ + w, ∀ s, N k (j + 1) s → N (f.d * k) j (φ j ⁻¹' s)
  prime_degree_bounds_map_cast_int_matrix : ∀ k, ∀ j < j₀ + w, ∀ s, N k j s → N (f.d * k) (j + 1) (φ j '' s)
  card : ∀ j < j₀ + w, j₀ ≤ j → N 1 (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ (c.φ j).d}
  inj : ∀ j < j₀ + w, ∀ a a', φ j a = φ j a' → (∃ x : base_field, field_range_le_of_ratios_generate (c.ι j) a'.rep = x • field_range_le_of_ratios_generate (c.ι j) a.rep) → a ∉ integral_matrix_candidates (c.ι j) f.exists_section_derivative_matrix → a = a'
  pull : ∀ j < j₀ + w, j₀ ≤ j → ∃ s, N 1 j s ∧ ∀ A, CommonFormallyEtaleHypersurfaceChart A → ∀ a ∉ s,
    (parameter_pair_condition (bind₁ (c.ι j) (f.pull A)) a.rep ↔ parameter_pair_condition (bind₁ (c.ι (j + 1)) A) (φ j a).rep)
  eventually_distance_bound_of_rationality : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A B, LevelFieldConditions b A → LevelFieldConditions b B → IsRelPrime A B → N 1 j (integral_matrix_candidates (c.ι j) A ∩ integral_matrix_candidates (c.ι j) B)
  sq : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A, LevelFieldConditions b A → Squarefree ((f.pow u).pull A) → N 1 j {a | parameter_pair_condition (bind₁ (c.ι j) A) a.rep}
def eval_zero_set_volume_zero : Prop := ∀ f R (c : ScaledLaurentMonomialData f R) L j₀ w b ω, 2 ≤ f.d → c.differential_family_bound L j₀ → f.d + w + b + ω + 5 ≤ L →
  ∃ φ, MonotoneOrbitBounds c j₀ w b (ω + 5) (fun k j s => ω * s.encard ≤ (k * c.m j : ℕ)) φ
def analytic_slice_decomposition : Prop := ∀ f R (c : ScaledLaurentMonomialData f R) ω L j₀ j E, 2 ≤ f.d → T (200 * f.d) (f.d + ω) ≤ L → c.differential_family_bound L j₀ → j₀ ≤ j → j ≤ j₀ + 4 →
  phase_polynomial_compatibility f E L → E ∣ f.exists_section_derivative_matrix → (c.m j : ℕ∞) < ω * (integral_matrix_candidates (c.ι j) E).encard → ∃ B, T 40 (B + f.d) ≤ L ∧ recursive_degree_bound_1 f B (T 40 (B + f.d)) E
def local_section_differentiability_condition : Prop := ∀ f R (c : ScaledLaurentMonomialData f R) j E, 2 ≤ f.d → j + 4 ≤ R → phase_polynomial_compatibility f E 4 → E ∣ f.exists_section_derivative_matrix → T 30 f.d ≤ c.m j →
  (∀ i ≤ 4, (T 20 f.d : ℕ) * (integral_matrix_candidates (c.ι (j + i)) E).encard ≤ c.m (j + i)) →
    ∃ e ≤ T 10 f.d, ∃ P, SurjectiveParabolicLieEndomorphism e P ∧ LinearIndependent base_field P ∧ linear_transform_condition P fun i => f.pull (P i)
def stabilizer_index_and_conjugate_bounds : Prop := binary_lie_comparison_property fun κ Ω _ _ _ f => ∀ b (q : GeneratedDegreeBound Ω 2), Prime q → recursive_degree_bound_1 f b (T 10 (b + f.d)) q →
  (∃ a ∈ eval_two_relation_of_algebraic_coefficients q, Transcendental κ a) → point_lies_in_open f b q
def number_field_coefficient_bound_1 : Prop := ∀ f (H : ℝ) B E J, WeightedIrreducibilityBounds f H → phase_polynomial_compatibility f E (T 40 (B + f.d)) → recursive_degree_bound_1 f B (T 40 (B + f.d)) E →
  BoundedLevelPresentation f J B ((T 50 (B + f.d) : ℕ) * H)
def number_field_degree_condition_25 : Prop := ∀ f (H : ℝ) L J, WeightedIrreducibilityBounds f H → 4 ≤ J → (∀ E, E ∣ f.exists_section_derivative_matrix → ¬ phase_polynomial_compatibility f E L) →
  BoundedLevelPresentation f J (T 5 (L + f.d)) ((T 32 (L + f.d) : ℕ) * H) ∨ ∃ G, LevelFieldConditions (T 3 f.d) G ∧ f.exists_section_derivative_matrix ∣ G ∧ ∀ y, eval y G = 0 ↔ eval (f.cont_diff_at_complex_linear_apply y) G = 0
def LieComparisonWitness : Prop := ∀ f n J (c : ChainMatrixConditions f n J) β j, f.d ≤ β → T 80 β ≤ n → j + 15 * β ≤ 2 * J → BoundedLevelPresentation f J β (β * c.U) →
  T 20 β ≤ c.m j → False
def arithmetic_polynomial_condition_91 : Prop := ∀ f n J (c : ChainMatrixConditions f n J) j₀, T (300 * f.d) f.d ≤ n → j₀ ≤ J → ¬ c.differential_family_bound (T (220 * f.d) f.d) j₀
def ScaledLaurentMonomialData.SplitLieQuotient {f R} (c : ScaledLaurentMonomialData f R) (G : is_polynomial_map 2) (i j : ℕ) : Prop := i ≠ j ∧ ∃ y, eval y (c.q i) = 0 ∧ eval y (c.q j) = 0 ∧ eval y G ≠ 0
def polynomial_height_condition_44 : Prop := ∀ m (ι : Fin 3 → is_polynomial_map 1) q (y : number_field_coordinates 2), IntegralFieldRealization m ι q → eval y q = 0 → ∃ t, field_range_le_of_ratios_generate ι t = y
def lattice_span_and_multiple_condition : Prop := ∀ f n J (c : ChainMatrixConditions f n J) (a : Fin 4 → ℕ) e r M j (S : Finset ℕ), HomogeneousMonomialCircuit (c.q ∘ a) e r M → e ≤ n → (∀ i, a i ≤ 2 * J) →
  j ≤ 2 * J → e < S.card → (∀ i ∈ S, i ≤ 2 * J ∧ c.SplitLieQuotient (∏ k, c.q (a k)) i j) →
    c.SelfAdjointLieProjection (T 5 (e + r)) (exists_rescaled_parameter_bounds M) j ∧ ¬ ∀ i ≤ 3 * J, ideal_tuple_condition 0 (c.ι i) (exists_rescaled_parameter_bounds M)
def exists_pair_with_linear_pullback : Prop := ∀ f R (c : ScaledLaurentMonomialData f R) Q j₀ w G (S : Finset ℕ), f.d ≤ Q → T 40 Q ≤ w → j₀ + w ≤ R → LevelFieldConditions Q G → w ≤ Q * S.card →
  (∀ j ∈ S, j₀ ≤ j ∧ j < j₀ + w ∧ c.m j ≤ Q ∧ ¬ c.q j ∣ G ∧ {i | i ∈ S ∧ c.SplitLieQuotient G i j}.ncard ≤ Q) →
  ∃ a ∈ S, ∃ a' ∈ S, ∃ l ≤ T 10 Q, 0 < l ∧ a ≠ a' ∧ c.m a = c.m a' ∧
    linear_transform_condition ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def arithmetic_specialization_condition_1 : Prop := ∀ (f : MonomialPhaseOperator 2) e A ψ, ModularBranchData f e A ψ → IsRelPrime (A 0) (A 1) → 0 < e → (∃ H, ideal_sequence_condition A H ∧ ∀ i, H i ∣ (f.pow 2).exists_section_derivative_matrix) ∨
  ∃ H, LevelFieldConditions (3 * f.d) H ∧ (∀ y, eval y H = 0 ↔ eval (f.cont_diff_at_complex_linear_apply y) H = 0) ∧ ∀ k E, Prime E → E ∣ (f.pow k).exists_section_derivative_matrix → E ∣ H ∨ polynomial_map_pair_and_map_condition A E
def iterated_function_operator : Prop := ∀ e A H, SurjectiveParabolicLieEndomorphism e A → ideal_sequence_condition A H → LinearIndependent base_field (transform_polynomial_pair A H) ∧ ¬ linear_transform_condition A (transform_polynomial_pair A H) ∧
  SurjectiveParabolicLieEndomorphism (2 * e + (H 0).totalDegree + (H 1).totalDegree - 3) (transform_polynomial_pair A H)
def arithmetic_relation_condition : Prop := ∀ f n J (c : ChainMatrixConditions f n J) l a a' ψ H β, l ≤ J → a' ≤ 2 * J → a ≤ 2 * J → a ≠ a' → f.d ^ l + c.m a ≤ β →
  ModularBranchData (f.pow l) (c.m a) ![c.q a, c.q a'] ψ → ideal_sequence_condition ![c.q a, c.q a'] H → (∀ i, H i ∣ (f.pow l).exists_section_derivative_matrix) → ∃ G, LevelFieldConditions (T 4 β) G ∧
    ∀ j ≤ 2 * J, ideal_tuple_condition 0 (c.ι j) ![c.q a, c.q a'] → ¬ c.q j ∣ G → c.SelfAdjointLieProjection (T 8 β) (transform_polynomial_pair ![c.q a, c.q a'] H) j
def analytic_continuation_hypothesis_1 : Prop := ∀ f n J (c : ChainMatrixConditions f n J) l a a' β, 0 < l → a ≤ 2 * J → a' ≤ 2 * J → a ≠ a' → c.m a = c.m a' →
  f.d + l + c.m a ≤ β → T 90 β ≤ n → ¬ linear_transform_condition ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def theta_stabilizer_action_norm_bound : Prop := ∀ f n J (c : ChainMatrixConditions f n J) b j₀, f.d ≤ b → T 120 b ≤ n → j₀ + T 60 b ≤ 2 * J → ∃ i ≤ T 60 b, b < c.m (j₀ + i)
def arithmetic_polynomial_estimate_16 : Prop := ∀ δ, 2 ≤ δ → ∃ n ≤ exists_ring_maps_with_nilpotent_images (T (220 * δ + 27) δ) 1, IsEmpty (IsHypersurfacePresentation δ n)
def uniform_arithmetic_polynomial_bound : Prop := minor_function_space → arithmetic_polynomial_condition_91 → theta_stabilizer_action_norm_bound → arithmetic_polynomial_estimate_16

end
end ArithmeticPolynomials_5.C
