import P.BoundedCoefficientFamily_M75164
import P.SeparatingFormFamily_M30595

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Lie
open Matrix Complex
variable {n : ℕ} (L : IntegralLieBracket n)

def exists_integral_commutator_expansion (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, exists_integral_commutator_expansion L R x y ∈ U
def ProductFieldAutomorphism {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def finite_type_of_open_fiber_point (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def exists_ball_differentiable_scaled_chart (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (finite_type_of_open_fiber_point L J * (1 - ad L ℝ b ^ 2)).PosDef}
def projective_residue_value (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def hermitian_pairing_eq_twice_norm_sq (J b : Fin n → ℝ) : Fin n → ℂ := block_mem_lie_algebra_iff b + I • block_mem_lie_algebra_iff (exists_integral_commutator_expansion L ℝ J b)
def analytic_matrix_criterion (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure OrthogonalTripotentDecomposition (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  mul_vec_eq_zero_iff_of_intertwining : ∀ a a', a ≠ a' → exists_integral_commutator_expansion L ℝ (c a) (c a') = 0 ∧ exists_integral_commutator_expansion L ℝ (c a) (exists_integral_commutator_expansion L ℝ (c a') J) = 0
  differential_bound_of_chart_power : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def dehomogenization_coeff_spec_1 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  OrthogonalTripotentDecomposition L J b t c ∧ (b ∈ exists_ball_differentiable_scaled_chart L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, exists_integral_commutator_expansion L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def bounded_convex_lie_chart_laws : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, Set.BijOn (projective_residue_value L J) (exists_ball_differentiable_scaled_chart L J) (prime_quotient_substitution_relations L J) ∧ Convex ℝ (exists_ball_differentiable_scaled_chart L J) ∧
  Bornology.IsBounded (exists_ball_differentiable_scaled_chart L J) ∧ IsClosed (prime_quotient_substitution_relations L J) ∧ Module.finrank ℝ (pp L J) = 2 * mollify_support_and_fderiv L J ∧
  (∀ J' ∈ prime_quotient_substitution_relations L J, ∃ Y ∈ pp L J, ProductFieldAutomorphism L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ exists_ball_differentiable_scaled_chart L J, ProductFieldAutomorphism L (analytic_matrix_criterion L (hermitian_pairing_eq_twice_norm_sq L J b)) ∧ (∀ B, IntegralDifferentialBasis L J J B → IntegralDifferentialBasis L J (projective_residue_value L J b) (analytic_matrix_criterion L (hermitian_pairing_eq_twice_norm_sq L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, exists_integral_commutator_expansion L ℝ J x ∈ U) → (projective_residue_value L J b - J ∈ U ↔ b ∈ U)
def matrix_extension_property : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, prime_quotient_substitution_relations D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ exists_ball_differentiable_scaled_chart D.L y,
  D.co y (projective_residue_value D.L y b) = hermitian_pairing_eq_twice_norm_sq D.L y b ∧ D.PeriodUniformization (hermitian_pairing_eq_twice_norm_sq D.L y b) y (projective_residue_value D.L y b)
def matrix_descent_1 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ b ∈ exists_ball_differentiable_scaled_chart L J, ∀ s (t : Fin s → ℝ) c, OrthogonalTripotentDecomposition L J b t c → ∀ B, IntegralDifferentialBasis L J J B →
  ((analytic_matrix_criterion L (hermitian_pairing_eq_twice_norm_sq L J b) * of B)ᴴ * scaled_mul_mem_filtration L ℂ * (analytic_matrix_criterion L (hermitian_pairing_eq_twice_norm_sq L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B).det
def polynomial_identity_condition_1 : Prop := ∀ n (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K], (homogeneous_system_of_integral_extension L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, ProductFieldAutomorphism L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive WeightReflectionOrbit (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : WeightReflectionOrbit ϖ 0
  | s (m : ι → ℤ) (i : ι) : WeightReflectionOrbit ϖ m → WeightReflectionOrbit ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def LocalPeriodChart (v : ι → ℤ) : Prop := ∃ i m, WeightReflectionOrbit A (A i) m ∧ v = Pi.single i 1 - m
def integer_weight_condition (μ : ι → ℤ) : Prop := ∀ v, LocalPeriodChart A v → |v ⬝ᵥ μ| ≤ 1
def is_admissible_weight (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ integer_weight_condition Aᵀ ϖ
def complex_parameter_condition_1 (μ μ' : ι → ℤ) : Prop := ∃ m, WeightReflectionOrbit Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def LieFactorIsomorphism (ϖ μ : ι → ℤ) : Prop := ∀ m m', WeightReflectionOrbit A ϖ m → WeightReflectionOrbit A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure PairedAnticommutationRelations : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, is_admissible_weight A ϖ ∧ ∀ μ ∈ 𝓜, LieFactorIsomorphism A ϖ μ
end
open CartanMatrix in
def dynkin_type_classification : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), PairedAnticommutationRelations M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def integral_commutator_matrix_condition : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), PairedAnticommutationRelations M → (∀ μ ∈ 𝓜, integer_weight_condition M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def complex_matrix_function_condition (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure ComplexVectorPairData (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  operator_relations_of_anticommutation : PairedAnticommutationRelations A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, exists_integral_commutator_expansion L ℂ (exists_integral_commutator_expansion L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → exists_integral_commutator_expansion L ℂ (e i) (f j) = 0)
  con_105 : ∀ (σ : ℂ ≃+* ℂ) i, exists_integral_commutator_expansion L ℂ (block_mem_lie_algebra_iff J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, exists_integral_commutator_expansion L ℂ (σ ∘ exists_integral_commutator_expansion L ℂ (e i) (f i)) (exists_integral_commutator_expansion L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  eval_eq_zero_of_mapped_theta_vanishing : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    exists_integral_commutator_expansion L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def ComplexVectorPairData.Full_1 {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : ComplexVectorPairData L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, exists_integral_commutator_expansion L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ exists_integral_commutator_expansion L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def Isn_100 : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, exists_integral_commutator_expansion L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def TaggedMatrixPreservation {m : ℕ} (L' : IntegralLieBracket m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def graph_coordinates {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def matrix_extension_condition_4 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, Isn_100 L → ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ E r A, complex_matrix_function_condition E ∧
  ∃ P : ComplexVectorPairData L J' E (r := r) A ⊤, ∀ σ, integer_weight_condition A (P.μ σ)
def intermediate_field_matrix_condition_4 : Prop := ∀ m (L' : IntegralLieBracket m), ∀ J' ∈ homogeneous_system_of_integral_extension L', ∀ E' r A (P' : ComplexVectorPairData L' J' E' (r := r) A ⊤) E, complex_matrix_function_condition E' → complex_matrix_function_condition E → E' ≤ E →
  ∃ (n : ℕ) (L : IntegralLieBracket n) (φ : Matrix (Fin n) (Fin m) ℤ), TaggedMatrixPreservation L L' φ ∧ graph_coordinates φ *ᵥ J' ∈ homogeneous_system_of_integral_extension L ∧
    ∃ P : ComplexVectorPairData L (graph_coordinates φ *ᵥ J') E A ⊤, P.Full_1 ∧ P.μ = P'.μ
def valuation_subring_extension_condition : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ E r A (P : ComplexVectorPairData L J E (r := r) A ⊤), complex_matrix_function_condition E → P.Full_1 →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, complex_parameter_condition_1 A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧ P'.μ = μ
def matrix_growth_condition_1 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ E r A (P : ComplexVectorPairData L J E (r := r) A ⊤), complex_matrix_function_condition E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (Sym_100.SeparatingFormFamily L J g m))
structure IntegralMatrixWitness (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  block_perturbation_estimate : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : ComplexVectorPairData L J E A U), 3 ≤ r ∧ P.Full_1 ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, LocalPeriodChart A v ∧ LocalPeriodChart A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ LocalPeriodChart A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, ProductFieldAutomorphism L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ prime_quotient_substitution_relations L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def matrix_extension_hypothesis : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ E r A (P : ComplexVectorPairData L J E (r := r) A ⊤), complex_matrix_function_condition E → P.Full_1 → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ U₁ U₂, IntegralMatrixWitness L J' E U₁ ∧ IntegralMatrixWitness L J' E U₂ ∧ ∃ y, exists_integral_commutator_expansion L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def intermediate_field_matrix_condition_3 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ E r A U (P : ComplexVectorPairData L J E (r := r) A U), complex_matrix_function_condition E →
  ∃ (m : ℕ) (L' : IntegralLieBracket m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ homogeneous_system_of_integral_extension L', TaggedMatrixPreservation L L' φ ∧ ad L ℝ (J - graph_coordinates φ *ᵥ J') * graph_coordinates φ = 0 ∧
    (∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + graph_coordinates φ *ᵥ (y - J')) '' prime_quotient_substitution_relations L' J' = {x ∈ prime_quotient_substitution_relations L J | x - J ∈ derivation_residue_set U} ∧
    (∃ q : ℚ, 0 < q ∧ (graph_coordinates φ)ᵀ * scaled_mul_mem_filtration L ℝ * graph_coordinates φ = q • scaled_mul_mem_filtration L' ℝ) ∧ ∃ P' : ComplexVectorPairData L' J' E A ⊤, P'.μ = P.μ ∧ (P.Full_1 → P'.Full_1)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def exists_base_coordinates_of_galois_stable_line (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def filtration_data_of_injective_cast (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | integer_weight_condition b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def CompatibleValuationFamily (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | exists_base_coordinates_of_galois_stable_line x = ⊤}
end
def universal_directional_condition (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def derivation_mul_period_eq_sub : Prop := universal_directional_condition fun {𝔤 _ _ H _} b => ∀ 𝔥, CompatibleValuationFamily H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ filtration_data_of_injective_cast b 𝔥, μ ≠ 0) → ¬ Ab b.A (filtration_data_of_injective_cast b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, exists_base_coordinates_of_galois_stable_line x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ exists_base_coordinates_of_galois_stable_line x
def uniform_valuative_condition : Prop := universal_directional_condition fun {𝔤 _ _ _ r} b => ∀ ϖ, is_admissible_weight b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ WeightReflectionOrbit b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def MatrixSplittingConditions : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def intermediate_field_matrix_condition_8 : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (IntegralLieBracket n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, MatrixSplittingConditions L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end finite_scale_index.Lie
