import Mathlib
import P.ExistsSymplecticActionWithShift_M05346
import P.DependentPairGermBound_M24822
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.ExistsIntegralAdjointSeparator_M11158

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace analytic_valuation_criterion

open Filter NumberField IsDedekindDomain EllipticFunctionArithmetic residue_matrix_condition_6
open AnalyticFieldExtensions_1.Z (hyp)
open differentiable_map_condition_3 (total_degree_aeval_le_sq optional_place_transition sequence_adjoin_rank coefficient_bound_of_algebraic_independence perfect_field_interpolant)

noncomputable section

variable (E : ScaledPeriodPair)

def arithmetic_compatibility_of_three_comparisons : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def valuation_scalar_submodule : Submodule (arithmetic_compatibility_of_three_comparisons E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev cross_ratios_in_subfield : Type := ℂ ⧸ valuation_scalar_submodule E

variable {E}

open Classical in
def complex_cross_ratio (P : cross_ratios_in_subfield E) : ℂ := if P = 0 then 0 else period_coordinate_eq_ratio E (Quotient.out P)
open Classical in
def sign_order_of_weights_3 (P : cross_ratios_in_subfield E) : ℂ := if P = 0 then 0 else weierstrass_function_component E (Quotient.out P)
def co {ι : Type} (P : ι → cross_ratios_in_subfield E) : ι ⊕ ι → ℂ := Sum.elim (fun i => complex_cross_ratio (P i)) fun i => sign_order_of_weights_3 (P i)
def dot_singleton_coordinate {ι : Type} [Fintype ι] (a : ι → arithmetic_compatibility_of_three_comparisons E) (P : ι → cross_ratios_in_subfield E) : cross_ratios_in_subfield E := ∑ i, a i • P i
def cross_ratio_family {ι κ : Type} [Fintype ι] (b : κ → ι → arithmetic_compatibility_of_three_comparisons E) (P : ι → cross_ratios_in_subfield E) : κ → cross_ratios_in_subfield E := fun l => dot_singleton_coordinate (b l) P
def graded_family_bound (F : Set ℂ) (Q : cross_ratios_in_subfield E) : Prop := complex_cross_ratio Q ∈ F ∧ sign_order_of_weights_3 Q ∈ F
def NaturalScalarFamilyCondition (Q : cross_ratios_in_subfield E) : Prop := IsAlgebraic ℚ (complex_cross_ratio Q) ∧ IsAlgebraic ℚ (sign_order_of_weights_3 Q)
def CompatibleLieEmbedding {ι : Type} [Fintype ι] (P : ι → cross_ratios_in_subfield E) : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E) :=
  Submodule.span (arithmetic_compatibility_of_three_comparisons E) {a | dot_singleton_coordinate a P = 0}
def coordinate_relation_submodule (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → cross_ratios_in_subfield E) : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E) :=
  Submodule.span (arithmetic_compatibility_of_three_comparisons E) {a | graded_family_bound F (dot_singleton_coordinate a P)}
def cross_ratio_submodule {ι : Type} [Fintype ι] (P : ι → cross_ratios_in_subfield E) : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E) :=
  Submodule.span (arithmetic_compatibility_of_three_comparisons E) {a | NaturalScalarFamilyCondition (dot_singleton_coordinate a P)}
def valuation_subspace_1 {ι : Type} [Fintype ι] (P : ℕ → ι → cross_ratios_in_subfield E) : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E) :=
  Submodule.span (arithmetic_compatibility_of_three_comparisons E) {a | ∀ᶠ m in hyp, dot_singleton_coordinate a (P m) = 0}
def span_eventual_multiplicative_relations {ι : Type} [Fintype ι] (P : ℕ → ι → cross_ratios_in_subfield E) : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E) :=
  Submodule.span (arithmetic_compatibility_of_three_comparisons E) {a | ∀ᶠ m in hyp, NaturalScalarFamilyCondition (dot_singleton_coordinate a (P m))}
abbrev submodule_dimension {ι : Type} (L : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E)) : ℕ := Module.finrank (arithmetic_compatibility_of_three_comparisons E) L
def exists_polynomial_span_expansion (C : IntermediateField Alg_100 ℂ) {ι : Type} (L : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → arithmetic_compatibility_of_three_comparisons E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → arithmetic_compatibility_of_three_comparisons E)))
def PolynomialExpressionBound {ι : Type} (a : ι → arithmetic_compatibility_of_three_comparisons E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def bounded_relation {ι : Type} [Fintype ι] (P : ι → cross_ratios_in_subfield E) (S : ℝ) : Prop :=
  ∀ e : ι → arithmetic_compatibility_of_three_comparisons E, PolynomialExpressionBound e S → (∀ a ∈ CompatibleLieEmbedding P, a ⬝ᵥ e = 0) → e = 0
def ratio_index {ι : Type} (P : ℕ → ι → cross_ratios_in_subfield E) : ℕ := total_degree_aeval_le_sq ℚ (optional_place_transition fun m => co (P m))
def exists_integral_adjoint_separator (δ : ℂ → ℂ) (P : cross_ratios_in_subfield E) : ℂ := δ (complex_cross_ratio P) / sign_order_of_weights_3 P
def isi_100 (P : cross_ratios_in_subfield E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => affineHeight_1 (complex_cross_ratio ((2 ^ k : ℕ) • P)) / 4 ^ k)
def cross_ratio_height {ι : Type} [Fintype ι] (P : ι → cross_ratios_in_subfield E) : ℝ := ∑ i, isi_100 (P i)

def complex_embedding_condition (E : ScaledPeriodPair) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : arithmetic_compatibility_of_three_comparisons E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : arithmetic_compatibility_of_three_comparisons E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : cross_ratios_in_subfield E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (complex_cross_ratio P) = 0) ∧ (ρ • P ≠ 0 → complex_cross_ratio (ρ • P) * B.eval (complex_cross_ratio P) = A.eval (complex_cross_ratio P) ∧
        ρ * sign_order_of_weights_3 (ρ • P) * B.eval (complex_cross_ratio P) ^ 2 =
          sign_order_of_weights_3 P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (complex_cross_ratio P))

abbrev period_function_space {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def arithmeticAction_1 (σ : ℂ → ℂ) (P : cross_ratios_in_subfield E) : cross_ratios_in_subfield E :=
  if h : ∃ Q : cross_ratios_in_subfield E, (Q = 0 ↔ P = 0) ∧ complex_cross_ratio Q = σ (complex_cross_ratio P) ∧ sign_order_of_weights_3 Q = σ (sign_order_of_weights_3 P) then h.choose else 0
def rep_apply_of_differential_action {ι : Type} (σ : ℂ → ℂ) (P : ι → cross_ratios_in_subfield E) : ι → cross_ratios_in_subfield E := fun i => arithmeticAction_1 σ (P i)
def cross_ratio_complexity {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → cross_ratios_in_subfield E) : ℕ := coefficient_bound_of_algebraic_independence (Sum.elim κ (co P))

variable (E)

open Classical in
def entry_condition : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → complex_cross_ratio (Submodule.Quotient.mk z : cross_ratios_in_subfield E) = period_coordinate_eq_ratio E z ∧
    sign_order_of_weights_3 (Submodule.Quotient.mk z : cross_ratios_in_subfield E) = weierstrass_function_component E z) ∧
  (∀ P : cross_ratios_in_subfield E, sign_order_of_weights_3 P ^ 2 = complex_cross_ratio P * (complex_cross_ratio P - 1) * (complex_cross_ratio P - E.l) ∧ (sign_order_of_weights_3 P = 0 ↔ (2 : ℕ) • P = 0) ∧
    complex_cross_ratio (-P) = complex_cross_ratio P ∧ sign_order_of_weights_3 (-P) = -sign_order_of_weights_3 P) ∧
  (∀ P Q : cross_ratios_in_subfield E, P ≠ 0 → Q ≠ 0 → complex_cross_ratio P = complex_cross_ratio Q → sign_order_of_weights_3 P = sign_order_of_weights_3 Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : cross_ratios_in_subfield E, P ≠ 0 ∧ complex_cross_ratio P = x ∧ sign_order_of_weights_3 P = y) ∧
  (∃ e : cross_ratios_in_subfield E ≃+ (MarkedLabel E.l).toAffine.Point, ∀ P, definable_exists_of_reindexing (e P) = complex_cross_ratio P ∧ residue_matrix_condition_6.F.derivation_expansion_with_integral_remainder (e P) = sign_order_of_weights_3 P) ∧
  (∀ r : ℕ, 0 < r → {P : cross_ratios_in_subfield E | r • P = 0}.Finite ∧ {P : cross_ratios_in_subfield E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : cross_ratios_in_subfield E, r • P = 0 → NaturalScalarFamilyCondition P)

def has_maximal_galois_displacement : Prop :=
  Module.Finite ℤ (arithmetic_compatibility_of_three_comparisons E) ∧ IsNoetherianRing (arithmetic_compatibility_of_three_comparisons E) ∧
  (∀ α : arithmetic_compatibility_of_three_comparisons E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : arithmetic_compatibility_of_three_comparisons E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : arithmetic_compatibility_of_three_comparisons E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → arithmetic_compatibility_of_three_comparisons E) (eventually_eq_of_equal_invariants : Fin n), 1 ≤ Q → a eventually_eq_of_equal_invariants ≠ 0 → PolynomialExpressionBound a ‖(a eventually_eq_of_equal_invariants : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → arithmetic_compatibility_of_three_comparisons E), b eventually_eq_of_equal_invariants ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ PolynomialExpressionBound b (c * (Q : ℝ) ^ (2 * n)) ∧
      PolynomialExpressionBound (a eventually_eq_of_equal_invariants • b - (u : arithmetic_compatibility_of_three_comparisons E) • a) (c * ‖(a eventually_eq_of_equal_invariants : ℂ)‖ / Q)

def dedekind_ideal_condition_44 : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), complex_embedding_condition E κ

def zilber_pink_height_bound_13 : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (AnalyticFieldExtensions_1.Z.complex_constant_hom c) = c

def complex_tuple_arithmetic_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : cross_ratios_in_subfield E) (α : arithmetic_compatibility_of_three_comparisons E), (arithmeticAction_1 σ P = 0 ↔ P = 0) ∧
    complex_cross_ratio (arithmeticAction_1 σ P) = σ (complex_cross_ratio P) ∧ sign_order_of_weights_3 (arithmeticAction_1 σ P) = σ (sign_order_of_weights_3 P) ∧ arithmeticAction_1 σ (P + Q) = arithmeticAction_1 σ P + arithmeticAction_1 σ Q ∧
    arithmeticAction_1 σ (α • P) = α • arithmeticAction_1 σ P) ∧
  (∀ (σ τ : period_function_space κ) (P : cross_ratios_in_subfield E), arithmeticAction_1 (σ * τ : period_function_space κ) P = arithmeticAction_1 σ (arithmeticAction_1 τ P) ∧ arithmeticAction_1 (1 : period_function_space κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : cross_ratios_in_subfield E) (α : arithmetic_compatibility_of_three_comparisons E), graded_family_bound F (0 : cross_ratios_in_subfield E) ∧ (graded_family_bound F P →
    graded_family_bound F (α • P) ∧ (graded_family_bound F Q → graded_family_bound F (P + Q))) ∧ (α ≠ 0 → graded_family_bound F (α • P) →
      IsAlgebraic F (complex_cross_ratio P) ∧ IsAlgebraic F (sign_order_of_weights_3 P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → cross_ratios_in_subfield E) (a : ι → arithmetic_compatibility_of_three_comparisons E), (a ∈ CompatibleLieEmbedding P ↔ dot_singleton_coordinate a P = 0) ∧
      (a ∈ cross_ratio_submodule P ↔ NaturalScalarFamilyCondition (dot_singleton_coordinate a P)) ∧ ∀ C : IntermediateField Alg_100 ℂ, a ∈ coordinate_relation_submodule C P ↔ graded_family_bound C (dot_singleton_coordinate a P)) ∧
    ∀ P : ℕ → ι → cross_ratios_in_subfield E, (∀ a, a ∈ valuation_subspace_1 P ↔ ∀ᶠ m in hyp, dot_singleton_coordinate a (P m) = 0) ∧
      (∀ a, a ∈ span_eventual_multiplicative_relations P ↔ ∀ᶠ m in hyp, NaturalScalarFamilyCondition (dot_singleton_coordinate a (P m))) ∧ (∀ᶠ m in hyp, valuation_subspace_1 P ≤ CompatibleLieEmbedding (P m)) ∧
      ∀ᶠ m in hyp, span_eventual_multiplicative_relations P ≤ cross_ratio_submodule (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → cross_ratios_in_subfield E), (∀ i, NaturalScalarFamilyCondition (P i)) →
    (Set.range fun σ : period_function_space κ => rep_apply_of_differential_action σ P).Finite ∧ 1 ≤ cross_ratio_complexity κ P ∧
    (Set.range fun σ : period_function_space κ => rep_apply_of_differential_action σ P).ncard * coefficient_bound_of_algebraic_independence κ = cross_ratio_complexity κ P ∧
    ∀ σ : period_function_space κ, CompatibleLieEmbedding (rep_apply_of_differential_action σ P) = CompatibleLieEmbedding P ∧ cross_ratio_complexity κ (rep_apply_of_differential_action σ P) = cross_ratio_complexity κ P ∧ ∀ i, NaturalScalarFamilyCondition (rep_apply_of_differential_action σ P i)

def period_tuple_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → arithmetic_compatibility_of_three_comparisons E) (P P' : ι → cross_ratios_in_subfield E), 2 ≤ S → PolynomialExpressionBound a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, residue_matrix_condition_6.G.BoundedCoefficientFamily G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (dot_singleton_coordinate a P = 0 ↔ dot_singleton_coordinate a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      residue_matrix_condition_6.G.BoundedCoefficientFamily X (S ^ c) ∧ residue_matrix_condition_6.G.BoundedCoefficientFamily Y (S ^ c) ∧ residue_matrix_condition_6.G.BoundedCoefficientFamily Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → cross_ratios_in_subfield E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        complex_cross_ratio (dot_singleton_coordinate a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        sign_order_of_weights_3 (dot_singleton_coordinate a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def exists_cross_ratio_germ_transfer : Prop :=
  ∃ (θ : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ ≃+* ℂ) (hat : (ℕ → cross_ratios_in_subfield E) →ₗ[arithmetic_compatibility_of_three_comparisons E] cross_ratios_in_subfield E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (AnalyticFieldExtensions_1.Z.complex_constant_hom c) = c) ∧ ∀ Q : ℕ → cross_ratios_in_subfield E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ complex_cross_ratio (hat Q) = θ (Germ.ofFun fun m => complex_cross_ratio (Q m)) ∧
        sign_order_of_weights_3 (hat Q) = θ (Germ.ofFun fun m => sign_order_of_weights_3 (Q m))

def uniform_realization_condition : Prop :=
  ∀ (C : IntermediateField Alg_100 ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : cross_ratios_in_subfield E) (α : arithmetic_compatibility_of_three_comparisons E),
    exists_integral_adjoint_separator δ (P + Q) = exists_integral_adjoint_separator δ P + exists_integral_adjoint_separator δ Q ∧ exists_integral_adjoint_separator δ (α • P) = α * exists_integral_adjoint_separator δ P ∧ δ (complex_cross_ratio P) = exists_integral_adjoint_separator δ P * sign_order_of_weights_3 P ∧
      exists_integral_adjoint_separator (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (exists_integral_adjoint_separator δ' P) - δ' (exists_integral_adjoint_separator δ P)

def derivation_separator_scalar_eq_zero : Prop :=
  ∀ (C : IntermediateField Alg_100 ℂ) (δ : Derivation C ℂ ℂ) (P : cross_ratios_in_subfield E), δ (complex_cross_ratio P) ≠ 0 →
    (∀ Q : cross_ratios_in_subfield E, graded_family_bound (IntermediateField.adjoin C {complex_cross_ratio P, sign_order_of_weights_3 P}) Q → ∃ α : arithmetic_compatibility_of_three_comparisons E, exists_integral_adjoint_separator δ Q = α * exists_integral_adjoint_separator δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {complex_cross_ratio P, sign_order_of_weights_3 P}, ∀ c ∈ C, δ w = c * exists_integral_adjoint_separator δ P → c = 0

def weighted_degree_sequence_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : cross_ratios_in_subfield E, NaturalScalarFamilyCondition P → NaturalScalarFamilyCondition Q → isi_100 (P + Q) ≤ isi_100 P + isi_100 Q ∧
    (∀ k : ℤ, isi_100 (k • P) = |(k : ℝ)| * isi_100 P) ∧ (∀ α : arithmetic_compatibility_of_three_comparisons E, isi_100 (α • P) ≤ c * ‖(α : ℂ)‖ * isi_100 P) ∧
    |isi_100 P ^ 2 - affineHeight_1 (complex_cross_ratio P)| ≤ c ∧ affineHeight_1 (sign_order_of_weights_3 P) ≤ 2 * affineHeight_1 (complex_cross_ratio P) + c ∧ ∀ σ : period_function_space κ, isi_100 (arithmeticAction_1 σ P) = isi_100 P) ∧
    ∀ (n Q : ℕ) (y : Fin n → cross_ratios_in_subfield E) (a : Fin n → arithmetic_compatibility_of_three_comparisons E), (∀ i, NaturalScalarFamilyCondition (y i)) → 1 ≤ Q → a ≠ 0 → dot_singleton_coordinate a y = 0 →
      ∃ b : Fin n → arithmetic_compatibility_of_three_comparisons E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ PolynomialExpressionBound b (c * (Q : ℝ) ^ (2 * n)) ∧
        isi_100 (dot_singleton_coordinate b y) ≤ c * cross_ratio_height y / Q

def complex_tuple_condition_1 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : cross_ratios_in_subfield E) (d : ℕ), NaturalScalarFamilyCondition P → cross_ratio_complexity κ ![P] ≤ d → isi_100 P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def valuation_reduction_principle : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : cross_ratios_in_subfield E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = complex_cross_ratio Q → φ y = sign_order_of_weights_3 Q → φ x' = complex_cross_ratio Q' → φ y' = sign_order_of_weights_3 Q' → φ t = complex_cross_ratio (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def differential_field_condition_11 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (arithmetic_compatibility_of_three_comparisons E) (ι → arithmetic_compatibility_of_three_comparisons E)),
    submodule_dimension (B ⊔ L) + submodule_dimension (B ⊓ L) = submodule_dimension B + submodule_dimension L ∧
    (∃ b : Fin (submodule_dimension B) → ι → arithmetic_compatibility_of_three_comparisons E, LinearIndependent (arithmetic_compatibility_of_three_comparisons E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (arithmetic_compatibility_of_three_comparisons E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + submodule_dimension B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ submodule_dimension B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → arithmetic_compatibility_of_three_comparisons E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : arithmetic_compatibility_of_three_comparisons E, q ≠ 0 ∧ q • a ∈ B) → submodule_dimension L ≤ submodule_dimension B) ∧
    (∀ C : IntermediateField Alg_100 ℂ, Module.finrank C (exists_polynomial_span_expansion C B) = submodule_dimension B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → arithmetic_compatibility_of_three_comparisons E),
      (∀ v ∈ L, ∃ q : arithmetic_compatibility_of_three_comparisons E, q ≠ 0 ∧ q • v ∈ Submodule.span (arithmetic_compatibility_of_three_comparisons E) (Set.range a)) →
      ∃ T : Finset τ, submodule_dimension (B ⊔ L) ≤ T.card + submodule_dimension B ∧ ∀ (C : IntermediateField Alg_100 ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ exists_polynomial_span_expansion C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (arithmetic_compatibility_of_three_comparisons E) (Fin k × Fin n → arithmetic_compatibility_of_three_comparisons E)), ∃ block_diagonal_adjoint : Fin k → Submodule (arithmetic_compatibility_of_three_comparisons E) (Fin n → arithmetic_compatibility_of_three_comparisons E),
    submodule_dimension L = ∑ i, submodule_dimension (block_diagonal_adjoint i) ∧ ∀ i a, a ∈ block_diagonal_adjoint i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (arithmetic_compatibility_of_three_comparisons E) (Fin n → arithmetic_compatibility_of_three_comparisons E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ PolynomialExpressionBound b S) →
    (∃ b : Fin n → Fin n → arithmetic_compatibility_of_three_comparisons E, (∀ l, b l ∈ L ∧ PolynomialExpressionBound (b l) S) ∧
      ∀ v ∈ L, ∃ q : arithmetic_compatibility_of_three_comparisons E, q ≠ 0 ∧ q • v ∈ Submodule.span (arithmetic_compatibility_of_three_comparisons E) (Set.range b)) ∧
    (submodule_dimension L < n → ∃ e : Fin n → arithmetic_compatibility_of_three_comparisons E, e ≠ 0 ∧ PolynomialExpressionBound e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  exists_integral_lift_of_integer : complex_embedding_condition E κ
  q0 : entry_condition E
  bracket_quadratic_form_le : has_maximal_galois_displacement E
  aut : zilber_pink_height_bound_13
  act : complex_tuple_arithmetic_condition E κ
  con : period_tuple_condition E κ
  hat : exists_cross_ratio_germ_transfer E
  om : uniform_realization_condition E
  ht : weighted_degree_sequence_condition E κ
  blm_100 : differential_field_condition_11 E

def local_test_dedekind_field_condition : Prop :=
  ∀ (C : IntermediateField Alg_100 ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → cross_ratios_in_subfield E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * exists_integral_adjoint_separator δ (P i)) → (fun i => (γ i : ℂ)) ∈ exists_polynomial_span_expansion C (coordinate_relation_submodule C P)

def cross_ratio_derivation_card_bound : Prop :=
  ∀ (C : IntermediateField Alg_100 ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → cross_ratios_in_subfield E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (reindex_sigma_of_admissible : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ exists_polynomial_span_expansion C (coordinate_relation_submodule C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * exists_integral_adjoint_separator δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (complex_cross_ratio (P (reindex_sigma_of_admissible k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ total_degree_aeval_le_sq C (Sum.elim (co P) w)

def local_test_dedekind_height_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → cross_ratios_in_subfield E),
    ∀ᶠ m in hyp, submodule_dimension (cross_ratio_submodule (P m)) + total_degree_aeval_le_sq Alg_100 (co (P m)) ≤ submodule_dimension (span_eventual_multiplicative_relations P) + sequence_adjoin_rank Alg_100 fun m => co (P m)

def PolynomialValueReconstruction (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → cross_ratios_in_subfield E, (∀ m i, NaturalScalarFamilyCondition (P m i)) → valuation_subspace_1 P = ⊥ → ∀ᶠ m in hyp, submodule_dimension (CompatibleLieEmbedding (P m)) ≤ ratio_index P

variable {E}

def CoprimeTripleSequence {n : ℕ} (P : ℕ → Fin n → cross_ratios_in_subfield E) : Prop :=
  0 < n ∧ (∀ m i, NaturalScalarFamilyCondition (P m i)) ∧ valuation_subspace_1 P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → arithmetic_compatibility_of_three_comparisons E), k < n →
    LinearIndependent (arithmetic_compatibility_of_three_comparisons E) b → ∀ᶠ m in hyp, ratio_index P + k <
      ratio_index (fun m => cross_ratio_family b (P m)) + submodule_dimension (Submodule.span (arithmetic_compatibility_of_three_comparisons E) (Set.range b) ⊔ CompatibleLieEmbedding (P m))

def sequence_index_bound {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (m : ℕ) : ℕ := cross_ratio_complexity κ (P m) + 2

def algebraic_complex_pair_condition {n : ℕ} (P η : Fin n → cross_ratios_in_subfield E) : Prop :=
  submodule_dimension (cross_ratio_submodule η) < n ∧ submodule_dimension (cross_ratio_submodule η ⊔ CompatibleLieEmbedding P) ≤ submodule_dimension (cross_ratio_submodule η) + total_degree_aeval_le_sq Alg_100 (co η) ∧ ∀ b ∈ cross_ratio_submodule η, dot_singleton_coordinate b η = dot_singleton_coordinate b P

def germ_derivation_compatibility {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → cross_ratios_in_subfield E) : Prop :=
  ∃ (σ : ℕ → period_function_space κ) (η : ℕ → Fin n → cross_ratios_in_subfield E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, algebraic_complex_pair_condition (rep_apply_of_differential_action (σ m) (P m)) (η m)

def affine_locus_parameter_condition {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def complex_locus_condition {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def affine_locus_parameter_of_large_finset : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), complex_locus_condition Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (Adj_101 : Finset (Fin k → ℂ)),
      (∀ ζ ∈ Adj_101, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (Adj_101.card : ℝ) → ∃ p ∈ Adj_101, affine_locus_parameter_condition Z β a p

variable (E)

def complex_solution_set {n : ℕ} (IndependentResidueFamily : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ IndependentResidueFamily,
    MvPolynomial.aeval (Sum.elim (fun i => period_coordinate_eq_ratio E (ζ i)) fun i => weierstrass_function_component E (ζ i)) G = 0}

def FreeGradedGenerators : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E), (∀ k < n, PolynomialValueReconstruction E k) → (∀ m i, NaturalScalarFamilyCondition (P m i)) → valuation_subspace_1 P = ⊥ →
    (∀ᶠ m in hyp, ratio_index P < submodule_dimension (CompatibleLieEmbedding (P m))) → CoprimeTripleSequence P

def lie_word_functionals {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E), CoprimeTripleSequence P → (∀ σ : ℕ → period_function_space κ, CoprimeTripleSequence fun m => rep_apply_of_differential_action (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, bounded_relation (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → cross_ratios_in_subfield E) (b : τ → ι → arithmetic_compatibility_of_three_comparisons E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      ratio_index (fun m => cross_ratio_family b (P m)) = ratio_index (fun m => cross_ratio_family b (P' m)) ∧ ratio_index P = ratio_index P' ∧
        ratio_index (fun m => cross_ratio_family b (P m)) ≤ ratio_index P

def exists_dvd_of_box_dimension : Prop := ∀ (n : ℕ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), complex_locus_condition (complex_solution_set E IndependentResidueFamily)

def card_common_zeros_le_of_not_dvd : Prop :=
  ∀ (n c : ℕ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → arithmetic_compatibility_of_three_comparisons E) (p : Fin n → ℂ),
    affine_locus_parameter_condition (complex_solution_set E IndependentResidueFamily) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, NaturalScalarFamilyCondition (Submodule.Quotient.mk (p i) : cross_ratios_in_subfield E)) →
    (∀ v ∈ CompatibleLieEmbedding fun i => (Submodule.Quotient.mk (p i) : cross_ratios_in_subfield E),
      ∃ q : arithmetic_compatibility_of_three_comparisons E, q ≠ 0 ∧ q • v ∈ Submodule.span (arithmetic_compatibility_of_three_comparisons E) (Set.range a)) →
      ∃ η : Fin n → cross_ratios_in_subfield E, (∀ G ∈ IndependentResidueFamily, MvPolynomial.aeval (co η) G = 0) ∧
        algebraic_complex_pair_condition (fun i => (Submodule.Quotient.mk (p i) : cross_ratios_in_subfield E)) η

def vanishing_of_many_curve_points_2 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E), CoprimeTripleSequence P → (∃ j : ℕ, ∀ᶠ m in hyp, cross_ratio_height (P m) ≤ (sequence_index_bound κ P m : ℝ) ^ j) → germ_derivation_compatibility κ P
def exists_small_kernel_vector_3 {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E), CoprimeTripleSequence P → germ_derivation_compatibility κ P → False

variable {E}

def SublatticeShiftAndTailConditions {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → cross_ratios_in_subfield E) (θ : ℝ) : Prop :=
  ∀ σ : period_function_space κ, rep_apply_of_differential_action σ u ≠ u → ∃ b : Fin n → arithmetic_compatibility_of_three_comparisons E, dot_singleton_coordinate b (rep_apply_of_differential_action σ u - u) ≠ 0 ∧ isi_100 (dot_singleton_coordinate b (rep_apply_of_differential_action σ u - u)) ≤ θ

def bou_100 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → cross_ratios_in_subfield E) (Y : ℝ) : Set (period_function_space κ) :=
  {σ | (∀ τ : period_function_space κ, rep_apply_of_differential_action σ (rep_apply_of_differential_action τ u) = rep_apply_of_differential_action τ u) ∧ ∀ τ τ' : period_function_space κ,
    (∀ k, isi_100 (arithmeticAction_1 τ (P k) - arithmeticAction_1 τ' (P k)) ≤ Y) → rep_apply_of_differential_action σ (rep_apply_of_differential_action τ P - rep_apply_of_differential_action τ' P) = rep_apply_of_differential_action τ P - rep_apply_of_differential_action τ' P}

def WeightReflectionOrbit {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → cross_ratios_in_subfield E) (Y : ℝ) : Set (Fin n → cross_ratios_in_subfield E) :=
  (fun σ : period_function_space κ => rep_apply_of_differential_action σ P) '' bou_100 κ P u Y

def Equ_100 {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → cross_ratios_in_subfield E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = cross_ratio_complexity κ P ∧ weierstrass_field_constant K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → cross_ratios_in_subfield E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → arithmetic_compatibility_of_three_comparisons E) : Prop :=
  ∃ eventually_eq_of_equal_invariants : ℕ, ∀ᶠ m in hyp, (∀ l, PolynomialExpressionBound (A m l) ((X m : ℝ) ^ eventually_eq_of_equal_invariants)) ∧
    ∃ q : arithmetic_compatibility_of_three_comparisons E, q ≠ 0 ∧ ∀ a ∈ CompatibleLieEmbedding (P m), ∑ l, a l • A m l = q • a

variable (E)

def scaled_corrections_mem_valuation_subring {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → cross_ratios_in_subfield E), (∀ i, NaturalScalarFamilyCondition (u i)) → 1 ≤ Q →
    bounded_relation u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → SublatticeShiftAndTailConditions κ u (c * cross_ratio_height u / Q)

def finite_place_chordal_distance_properties {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (is_compatible_lie_extension : ℕ), 0 < is_compatible_lie_extension ∧ ∀ (characteristic_locus : Type) [Field characteristic_locus] [NumberField characteristic_locus] [IsGalois ℚ characteristic_locus] (φ : characteristic_locus →+* ℂ)
    (F : IntermediateField ℚ characteristic_locus) (n μ : ℕ) (u : Fin n → cross_ratios_in_subfield E) (θ : ℝ) (H : Subgroup (characteristic_locus ≃ₐ[ℚ] characteristic_locus))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → SublatticeShiftAndTailConditions κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : characteristic_locus) = k i) →
    ((fun (σ : characteristic_locus ≃ₐ[ℚ] characteristic_locus) i => σ (z i : characteristic_locus)) '' (H : Set (characteristic_locus ≃ₐ[ℚ] characteristic_locus))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (is_compatible_lie_extension : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 characteristic_locus), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (characteristic_locus ≃ₐ[ℚ] characteristic_locus) w.asIdeal ∧ ∃ i, σ (z i : characteristic_locus) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def is_admissible_complex_tuple {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → cross_ratios_in_subfield E) (A : Fin n → Fin n → arithmetic_compatibility_of_three_comparisons E) (Y h_le_4518 h_loc_18791 : ℝ), (∀ i, NaturalScalarFamilyCondition (P i)) →
    0 ≤ Y → SublatticeShiftAndTailConditions κ P h_le_4518 → (∀ τ : period_function_space κ, SublatticeShiftAndTailConditions κ (rep_apply_of_differential_action τ (cross_ratio_family A P)) h_loc_18791) → (WeightReflectionOrbit κ P (cross_ratio_family A P) Y).ncard ≤ μ →
      Equ_100 κ P (((cross_ratio_complexity κ P : ℝ) + 2) ^ c * (Y ^ 2 + h_loc_18791 ^ 2 + 1) + c * h_le_4518 ^ 2)

def log_discr_le_finrank_sq_mul_sum_log_primes : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → arithmetic_compatibility_of_three_comparisons E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, bounded_relation (cross_ratio_family (A m) (P m)) ((X m : ℝ) ^ j)

def affine_height_bound_for_eval_ratios : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, residue_matrix_condition_6.G.BoundedCoefficientFamily G (X m ^ j) →
      residue_matrix_condition_6.G.BoundedCoefficientFamily G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        affineHeight_1 (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def complex_tuple_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → cross_ratios_in_subfield E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, NaturalScalarFamilyCondition (P m i)) →
    ∃ η : ℕ → ι → cross_ratios_in_subfield E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → arithmetic_compatibility_of_three_comparisons E, PolynomialExpressionBound a ((X m : ℝ) ^ j) →
        (dot_singleton_coordinate a (P m) = 0 → dot_singleton_coordinate a (η m) = 0) ∧ (NaturalScalarFamilyCondition (dot_singleton_coordinate a (η m)) → isi_100 (dot_singleton_coordinate a (P m)) ≤ (X m : ℝ) ^ j')

def indexed_polynomial_parameter_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → arithmetic_compatibility_of_three_comparisons E) (σ : ℕ → ℕ → period_function_space κ), CoprimeTripleSequence P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, cross_ratio_family (A m) (rep_apply_of_differential_action (σ k m) (P m)) = cross_ratio_family (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → arithmetic_compatibility_of_three_comparisons E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        isi_100 (r • arithmeticAction_1 (σ i m) (P m l) - ∑ k : Fin i, dot_singleton_coordinate (φ l k) (rep_apply_of_differential_action (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def complex_tuple_integrality_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → arithmetic_compatibility_of_three_comparisons E), CoprimeTripleSequence P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : period_function_space κ → Fin (t0 + 1), ∀ σ τ : period_function_space κ,
      cross_ratio_family (A m) (rep_apply_of_differential_action σ (P m)) = cross_ratio_family (A m) (P m) → cross_ratio_family (A m) (rep_apply_of_differential_action τ (P m)) = cross_ratio_family (A m) (P m) →
        cl σ = cl τ → ∀ l, isi_100 (arithmeticAction_1 σ (P m l) - arithmeticAction_1 τ (P m l)) ≤ (X m : ℝ) ^ j

def complex_family_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (H : ℕ → Subgroup (period_function_space κ)), CoprimeTripleSequence P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, rep_apply_of_differential_action τ (rep_apply_of_differential_action σ (P m) - P m) = rep_apply_of_differential_action σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (rep_apply_of_differential_action σ (P m) - P m) = 0

def finite_complex_tuple_condition {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → arithmetic_compatibility_of_three_comparisons E), CoprimeTripleSequence P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (WeightReflectionOrbit κ (P m) (cross_ratio_family (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def CountingScaleBounds {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → cross_ratios_in_subfield E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (sequence_index_bound κ P m : ℝ) ^ j < cross_ratio_height (P m)

def has_normalized_inverse_data {n : ℕ} (P : ℕ → Fin n → cross_ratios_in_subfield E) (RingExtensionWithParameters : ℕ → ℝ) (a : Fin n → arithmetic_compatibility_of_three_comparisons E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, isi_100 (dot_singleton_coordinate a (P m)) ^ 2 ≤ C * RingExtensionWithParameters m

def cross_ratio_sequence_bound {n : ℕ} (P : ℕ → Fin n → cross_ratios_in_subfield E) (RingExtensionWithParameters : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → arithmetic_compatibility_of_three_comparisons E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (optional_place_transition fun m (i : σ) => complex_cross_ratio (dot_singleton_coordinate (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => complex_cross_ratio (dot_singleton_coordinate (b i) (P m))) F = 0 ∧ sign_order_of_weights_3 (dot_singleton_coordinate (b none) (P m)) *
      MvPolynomial.aeval (fun i => complex_cross_ratio (dot_singleton_coordinate (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, affineHeight_1 (polynomial_coordinate_value_1 F (fun i => complex_cross_ratio (dot_singleton_coordinate (b i) (P m))) (fun i => sign_order_of_weights_3 (dot_singleton_coordinate (b i) (P m))) i) ≤
        ε * perfect_field_interpolant (fun i => complex_cross_ratio (dot_singleton_coordinate (b i) (P m))) + C * RingExtensionWithParameters m

variable (E)

def decode_assignment {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E), CoprimeTripleSequence P → CountingScaleBounds κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, Equ_100 κ (P m) (ε * cross_ratio_height (P m) ^ 2)

def singleton_height_bound_iff {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  polynomial_coordinate_affine_height_bound → ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E), CountingScaleBounds κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, Equ_100 κ (P m) (ε * cross_ratio_height (P m) ^ 2)) → ∃ RingExtensionWithParameters : ℕ → ℝ, (∀ m, 1 ≤ RingExtensionWithParameters m) ∧
      cross_ratio_sequence_bound P RingExtensionWithParameters ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, RingExtensionWithParameters m ≤ ε * cross_ratio_height (P m) ^ 2

def eventually_zero_of_wronskian_eq_zero : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (optional_place_transition g))) (Germ.ofFun u : AnalyticFieldExtensions_1.Z.DirectionalValuationData ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, affineHeight_1 (u m) ≤ C * (1 + perfect_field_interpolant (g m))

def integral_locus_condition : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → cross_ratios_in_subfield E)
    (b : τ → Option σ → arithmetic_compatibility_of_three_comparisons E), MvPolynomial.aeval (fun i => complex_cross_ratio (U i)) F = 0 →
    sign_order_of_weights_3 (U none) * MvPolynomial.aeval (fun i => complex_cross_ratio (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → arithmetic_compatibility_of_three_comparisons E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (polynomial_coordinate_value_1 F (fun i => complex_cross_ratio (U i)) fun i => sign_order_of_weights_3 (U i)))) (complex_cross_ratio (dot_singleton_coordinate a U)) →
      ∃ q : arithmetic_compatibility_of_three_comparisons E, q ≠ 0 ∧ q • a ∈ Submodule.span (arithmetic_compatibility_of_three_comparisons E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => complex_cross_ratio (dot_singleton_coordinate (b k) U)

def polynomial_differentiation_condition_1 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (RingExtensionWithParameters : ℕ → ℝ), (∀ m i, NaturalScalarFamilyCondition (P m i)) → (∀ m, 1 ≤ RingExtensionWithParameters m) → cross_ratio_sequence_bound P RingExtensionWithParameters →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → arithmetic_compatibility_of_three_comparisons E), (∀ k, has_normalized_inverse_data P RingExtensionWithParameters (c k)) →
      AlgebraicIndependent ℚ (optional_place_transition fun m k => complex_cross_ratio (dot_singleton_coordinate (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → arithmetic_compatibility_of_three_comparisons E),
        (∀ lam : Fin r → arithmetic_compatibility_of_three_comparisons E, has_normalized_inverse_data P RingExtensionWithParameters (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (optional_place_transition fun m k => complex_cross_ratio (dot_singleton_coordinate (Sum.elim c z k) (P m)))

def double_block_equiv : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → cross_ratios_in_subfield E) (RingExtensionWithParameters : ℕ → ℝ), CoprimeTripleSequence P → (∀ m, 1 ≤ RingExtensionWithParameters m) → cross_ratio_sequence_bound P RingExtensionWithParameters →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, RingExtensionWithParameters m ≤ ε * cross_ratio_height (P m) ^ 2) → False

theorem polynomial_value_reconstruction_of_blocks {s : ℕ} {κ : Fin s → ℂ} (m1 : FreeGradedGenerators E) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2 E κ) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3 E κ) (e1 : decode_assignment E κ)
    (tez_100 : singleton_height_bound_iff E κ) (e2 : double_block_equiv E) (h : polynomial_coordinate_affine_height_bound) (n : ℕ) : PolynomialValueReconstruction E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : CoprimeTripleSequence P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, cross_ratio_height (P m) ≤ (sequence_index_bound κ P m : ℝ) ^ j
    · exact integer_ring_criterion_of_saturation n P hb (curve_point_vanishing_of_fiber_hypotheses n P hb hs)
    · have hl : CountingScaleBounds κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨RingExtensionWithParameters, h1, h2, h3⟩ := tez_100 h n P hl (e1 n P hb hl)
      exact e2 n P RingExtensionWithParameters hb h1 h2 h3

def dedekind_integrality_principle : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → cross_ratios_in_subfield E), (∀ m i, NaturalScalarFamilyCondition (P m i)) →
    ∀ᶠ m in hyp, submodule_dimension (CompatibleLieEmbedding (P m)) ≤ submodule_dimension (valuation_subspace_1 P) + ratio_index P

def adjoint_translation_formula {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → cross_ratios_in_subfield E) (U : τ → cross_ratios_in_subfield E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => complex_cross_ratio (U k)) → ∃ (P' : ι ⊕ τ → cross_ratios_in_subfield E) (r : ℕ), 0 < r ∧ (∀ i, NaturalScalarFamilyCondition (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → arithmetic_compatibility_of_three_comparisons E, PolynomialExpressionBound a S → (dot_singleton_coordinate a (Sum.elim P U) = 0 ↔ dot_singleton_coordinate a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def AdjointGeneratingTriple : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → cross_ratios_in_subfield E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → cross_ratios_in_subfield E, (∀ i, complex_cross_ratio (U i) = t i + k) → ∀ (a : ι → arithmetic_compatibility_of_three_comparisons E) (c : τ → arithmetic_compatibility_of_three_comparisons E),
      dot_singleton_coordinate a P + dot_singleton_coordinate c U = 0 → c = 0

def eventual_dimension_bound_of_alg_indep : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → cross_ratios_in_subfield E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      submodule_dimension (CompatibleLieEmbedding (P m)) + Fintype.card τ ≤ submodule_dimension (valuation_subspace_1 P) + total_degree_aeval_le_sq ℚ (Sum.elim (optional_place_transition fun m => co (P m)) (optional_place_transition t))

def extend_with_witnesses : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → cross_ratios_in_subfield E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => complex_cross_ratio (P i)) (fun i => sign_order_of_weights_3 (P i)) ∈ complex_zero_locus_of_ideal q →
    (∀ F : MvPolynomial (Fin (n + n)) Alg_100,
      MvPolynomial.aeval (Fin.append (fun i => complex_cross_ratio (P i)) fun i => sign_order_of_weights_3 (P i)) F = 0 →
        MvPolynomial.map (algebraMap Alg_100 ℂ) F ∈ q) → locus_dimension E (complex_zero_locus_of_ideal q) = submodule_dimension (CompatibleLieEmbedding P)

def finite_witnesses_for_derivation_defect_drop : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → local_derivation_defect E n q < local_derivation_defect E n p → ∃ F ∈ S, F ∈ q

structure MatrixImplicationChain : Prop where
  q0 : ∀ E, entry_condition E
  bracket_quadratic_form_le : ∀ E, has_maximal_galois_displacement E
  aut : zilber_pink_height_bound_13
  ex : scaled_period_pair_of_algebraic_parameter
  lie_representation_of_adjoint_generation : ∀ E, entry_condition E → has_maximal_galois_displacement E → dedekind_ideal_condition_44 E
  act : ∀ E {s} (κ : Fin s → ℂ), complex_embedding_condition E κ → entry_condition E → has_maximal_galois_displacement E → zilber_pink_height_bound_13 → complex_tuple_arithmetic_condition E κ
  con : ∀ E {s} (κ : Fin s → ℂ), complex_embedding_condition E κ → entry_condition E → has_maximal_galois_displacement E → period_tuple_condition E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), complex_embedding_condition E κ → entry_condition E → zilber_pink_height_bound_13 → period_tuple_condition E κ → exists_cross_ratio_germ_transfer E
  om : ∀ E {s} (κ : Fin s → ℂ), complex_embedding_condition E κ → entry_condition E → uniform_realization_condition E
  ht : ∀ E {s} (κ : Fin s → ℂ), complex_embedding_condition E κ → entry_condition E → has_maximal_galois_displacement E → complex_tuple_arithmetic_condition E κ → weighted_degree_sequence_condition E κ
  blm_100 : ∀ E, has_maximal_galois_displacement E → differential_field_condition_11 E
  integrality_of_entry_condition : ∀ E, entry_condition E → derivation_separator_scalar_eq_zero E
  red : ∀ E, entry_condition E → valuation_reduction_principle E
  finite_index_condition_64 : affine_locus_parameter_of_large_finset
  multivariate_polynomial_condition_102 : affine_height_bound_for_eval_ratios
  wei_121 : eventually_zero_of_wronskian_eq_zero
  c1 : ∀ E, exists_dvd_of_box_dimension E
  valuation_of_polynomial_conditions : ∀ E {s} (κ : Fin s → ℂ), Base E κ → complex_tuple_condition_1 E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → derivation_separator_scalar_eq_zero E → local_test_dedekind_field_condition E
  affine_relation_system_and : ∀ E {s} (κ : Fin s → ℂ), Base E κ → local_test_dedekind_field_condition E → cross_ratio_derivation_card_bound E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → cross_ratio_derivation_card_bound E → local_test_dedekind_height_condition E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → FreeGradedGenerators E
  dot_product_singleton_words : ∀ E {s} (κ : Fin s → ℂ), Base E κ → lie_word_functionals E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → cross_ratio_derivation_card_bound E → card_common_zeros_le_of_not_dvd E
  curve_point_vanishing_of_fiber_hypotheses : ∀ E {s} (κ : Fin s → ℂ), Base E κ → complex_tuple_condition_1 E κ → affine_locus_parameter_of_large_finset → exists_dvd_of_box_dimension E → card_common_zeros_le_of_not_dvd E → vanishing_of_many_curve_points_2 E κ
  integer_ring_criterion_of_saturation : ∀ E {s} (κ : Fin s → ℂ), Base E κ → lie_word_functionals E κ → local_test_dedekind_height_condition E → exists_small_kernel_vector_3 E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → scaled_corrections_mem_valuation_subring E κ
  projection_eq_of_bracket_eq_zero : ∀ E {s} (κ : Fin s → ℂ), Base E κ → valuation_reduction_principle E → finite_place_chordal_distance_properties E κ
  mul_vec_mem : ∀ E {s} (κ : Fin s → ℂ), Base E κ → differential_continuity_condition_7.subfield_degree_and_field_constant_bounds → finite_place_chordal_distance_properties E κ → is_admissible_complex_tuple E κ
  height_one_condition_2 : differential_continuity_condition_7.subfield_degree_and_field_constant_bounds
  meromorphic_data : ∀ E {s} (κ : Fin s → ℂ), Base E κ → log_discr_le_finrank_sq_mul_sum_log_primes E
  polynomial_condition_of_base_1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → affine_height_bound_for_eval_ratios → complex_tuple_condition E κ
  diff_integral_of_matrix_bounds : ∀ E {s} (κ : Fin s → ℂ), Base E κ → lie_word_functionals E κ → local_test_dedekind_height_condition E → complex_tuple_condition E κ → indexed_polynomial_parameter_condition E κ
  differential_comparison : ∀ E {s} (κ : Fin s → ℂ), Base E κ → indexed_polynomial_parameter_condition E κ → complex_tuple_integrality_condition E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → local_test_dedekind_field_condition E → complex_family_condition E κ
  valuation_data_of_base : ∀ E {s} (κ : Fin s → ℂ), Base E κ → complex_tuple_integrality_condition E κ → complex_family_condition E κ → finite_complex_tuple_condition E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → lie_word_functionals E κ → scaled_corrections_mem_valuation_subring E κ → is_admissible_complex_tuple E κ → log_discr_le_finrank_sq_mul_sum_log_primes E → finite_complex_tuple_condition E κ → decode_assignment E κ
  tez_100 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → singleton_height_bound_iff E κ
  polynomial_condition_of_base : ∀ E {s} (κ : Fin s → ℂ), Base E κ → local_test_dedekind_field_condition E → integral_locus_condition E
  twm_100 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → eventually_zero_of_wronskian_eq_zero → integral_locus_condition E → polynomial_differentiation_condition_1 E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → polynomial_differentiation_condition_1 E → double_block_equiv E
  com_109 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, PolynomialValueReconstruction E n) → dedekind_integrality_principle E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → adjoint_translation_formula E κ
  matrix_submodule_bound_combined : ∀ E {s} (κ : Fin s → ℂ), Base E κ → AdjointGeneratingTriple E
  dot_product_ad_eq : ∀ E {s} (κ : Fin s → ℂ), Base E κ → adjoint_translation_formula E κ → AdjointGeneratingTriple E → dedekind_integrality_principle E → eventual_dimension_bound_of_alg_indep E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → valuation_reduction_principle E → adjoint_translation_formula E κ → extend_with_witnesses E
  def_101 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → extend_with_witnesses E → eventual_dimension_bound_of_alg_indep E → finite_witnesses_for_derivation_defect_drop E
  polynomial_criterion_of_uniformity : (polynomial_coordinate_affine_height_bound → ∀ E, finite_witnesses_for_derivation_defect_drop E) → coordinate_field_polynomial_system_condition
  opt : coordinate_field_polynomial_system_condition → coordinate_field_polynomial_solution_condition

theorem arithmetic_growth_of_auxiliary_bounds (l : MatrixImplicationChain) : coordinate_field_polynomial_system_condition ∧ coordinate_field_polynomial_solution_condition ∧ scaled_period_pair_of_algebraic_parameter := by
  have hO : polynomial_coordinate_affine_height_bound → ∀ E, finite_witnesses_for_derivation_defect_drop E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.lie_representation_of_adjoint_generation E (l.q0 E) (l.bracket_quadratic_form_le E)
    have ha := l.act E κ hk (l.q0 E) (l.bracket_quadratic_form_le E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.bracket_quadratic_form_le E)
    have b : Base E κ := ⟨hk, l.q0 E, l.bracket_quadratic_form_le E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.bracket_quadratic_form_le E) ha, l.blm_100 E (l.bracket_quadratic_form_le E)⟩
    have hres := l.res E κ b (l.integrality_of_entry_condition E (l.q0 E))
    have hax := l.affine_relation_system_and E κ b hres
    have hwz := l.wz E κ b hax
    have par_101 := l.dot_product_singleton_words E κ b
    have h_loc_10644 := l.red E (l.q0 E)
    have h_loc_3239 := l.valuation_data_of_base E κ b (l.differential_comparison E κ b (l.diff_integral_of_matrix_bounds E κ b par_101 hwz (l.polynomial_condition_of_base_1 E κ b l.multivariate_polynomial_condition_102))) (l.fin E κ b hres)
    exact l.def_101 E κ b (l.g1 E κ b h_loc_10644 (l.t2 E κ b)) (l.dot_product_ad_eq E κ b (l.t2 E κ b) (l.matrix_submodule_bound_combined E κ b) (l.com_109 E κ b
      (polynomial_value_reconstruction_of_blocks E (l.m1 E κ b) (l.curve_point_vanishing_of_fiber_hypotheses E κ b (l.valuation_of_polynomial_conditions E κ b) l.finite_index_condition_64 (l.c1 E) (l.c2 E κ b hax))
        (l.integer_ring_criterion_of_saturation E κ b par_101 hwz) (l.e1 E κ b par_101 (l.p1 E κ b) (l.mul_vec_mem E κ b l.height_one_condition_2 (l.projection_eq_of_bracket_eq_zero E κ b h_loc_10644))
          (l.meromorphic_data E κ b) h_loc_3239) (l.tez_100 E κ b) (l.e2 E κ b (l.twm_100 E κ b l.wei_121 (l.polynomial_condition_of_base E κ b hres))) h)))
  exact ⟨l.polynomial_criterion_of_uniformity hO, l.opt (l.polynomial_criterion_of_uniformity hO), l.ex⟩

end

end analytic_valuation_criterion
