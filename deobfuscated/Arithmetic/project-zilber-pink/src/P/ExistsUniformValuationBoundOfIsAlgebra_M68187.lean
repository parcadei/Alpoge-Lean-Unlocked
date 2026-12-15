import Mathlib
import P.CompareCompatibleMatrixImages_M70059
import P.BoundedCoefficientFamily_M44476
import P.ValuativeRankOneBounds_M62595
import P.AffineRelationSystem_M11457

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differentiable_map_condition_3

open Filter NumberField IsDedekindDomain AnalyticFieldExtensions_1.Z EllipticFunctionArithmetic residue_matrix_condition_6

noncomputable section

def exi_136 {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem matrix_image_eq_balancing_action {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : compare_compatible_matrix_images a x = exi_136 a x := rfl

def exists_uniform_valuation_bound_of_is_algebraic {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => exi_136 (b l) x

def vanishes_on_lifts {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def CompatibleLieEmbedding {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | exi_136 a x = 1}

def integer_relation_lattice_over_base (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = exi_136 a x}

def valuation_subspace_1 {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, exi_136 a (x m) = 1}

def span_eventual_multiplicative_relations (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = exi_136 a (x m)}

abbrev lattice_index {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def exists_polynomial_span_expansion (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def total_degree_aeval_le_sq (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (AnalyticFieldExtensions_1.exi_111 C (Set.range x)).toNat

def optional_place_transition {F ι : Type} (x : ℕ → ι → F) : ι → AnalyticFieldExtensions_1.Z.DirectionalValuationData F := fun i => Germ.ofFun fun m => x m i

instance char_zero_directional_field (F : Type) [Field F] [CharZero F] : CharZero (AnalyticFieldExtensions_1.Z.DirectionalValuationData F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* AnalyticFieldExtensions_1.Z.DirectionalValuationData F))

abbrev directional_valuation_map (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (AnalyticFieldExtensions_1.Z.DirectionalValuationData C) (AnalyticFieldExtensions_1.Z.DirectionalValuationData F) :=
  (map_directional_valuation_data (algebraMap C F)).toAlgebra

def sequence_adjoin_rank (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := directional_valuation_map C F
  total_degree_aeval_le_sq (AnalyticFieldExtensions_1.Z.DirectionalValuationData C) (optional_place_transition x)

def bounded_relation {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ CompatibleLieEmbedding x, a ⬝ᵥ e = 0) → e = 0

def perfect_field_interpolant {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, affineHeight_1 (x i)

abbrev map_111 : Type := Alg_100 ≃ₐ[ℚ] Alg_100

def exists_alg_equiv_of_fixed_values {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def coefficient_bound_of_algebraic_independence {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def sequence_index_bound {n : ℕ} (x : ℕ → Fin n → Alg_100) (m : ℕ) : ℕ := coefficient_bound_of_algebraic_independence (x m) + 2

def PolynomialValueReconstruction (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → Alg_100, (∀ m, vanishes_on_lifts (x m)) → valuation_subspace_1 x = ⊥ → ∀ᶠ m in hyp, lattice_index (CompatibleLieEmbedding (x m)) ≤ total_degree_aeval_le_sq ℚ (optional_place_transition x)

def algebraic_sequence_condition_2 {n : ℕ} (x : ℕ → Fin n → Alg_100) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, total_degree_aeval_le_sq ℚ (optional_place_transition x) + k <
      total_degree_aeval_le_sq ℚ (optional_place_transition fun m => exists_uniform_valuation_bound_of_is_algebraic b (x m)) + lattice_index (Submodule.span ℤ (Set.range b) ⊔ CompatibleLieEmbedding (x m))

def vector_submodule_of_matrix : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, vanishes_on_lifts x → ∀ a b : ι → ℤ, exi_136 (a + b) x = exi_136 a x * exi_136 b x ∧ exi_136 a x ≠ 0 ∧
      (∀ r : ℤ, exi_136 (r • a) x = exi_136 a x ^ r) ∧ (a ∈ CompatibleLieEmbedding x ↔ exi_136 a x = 1) ∧
      (a ∈ integer_relation_lattice_over_base C x ↔ ∃ c : C, algebraMap C F c = exi_136 a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, vanishes_on_lifts (x m)) →
      (∀ a, a ∈ valuation_subspace_1 x ↔ ∀ᶠ m in hyp, exi_136 a (x m) = 1) ∧
      (∀ a, a ∈ span_eventual_multiplicative_relations C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = exi_136 a (x m)) ∧
      (∀ᶠ m in hyp, valuation_subspace_1 x ≤ CompatibleLieEmbedding (x m)) ∧ (∀ᶠ m in hyp, span_eventual_multiplicative_relations C x ≤ integer_relation_lattice_over_base C (x m)) ∧
      vanishes_on_lifts (optional_place_transition x) ∧ ∀ a, exi_136 a (optional_place_transition x) = Germ.ofFun fun m => exi_136 a (x m)

def differential_field_condition_11 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    lattice_index (B ⊔ L) + lattice_index (B ⊓ L) = lattice_index B + lattice_index L ∧
    (∃ b : Fin (lattice_index B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + lattice_index B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ lattice_index B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → lattice_index L ≤ lattice_index B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, lattice_index (B ⊔ L) ≤ T.card + lattice_index B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ exists_polynomial_span_expansion C B → ∀ l ∈ T, lam l = 0

def block_matrix_data : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def coordinate_norm_bound_1 : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → total_degree_aeval_le_sq C y ≤ total_degree_aeval_le_sq C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), vanishes_on_lifts x → vanishes_on_lifts y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      total_degree_aeval_le_sq ℚ (exists_uniform_valuation_bound_of_is_algebraic b x) = total_degree_aeval_le_sq ℚ (exists_uniform_valuation_bound_of_is_algebraic b y) ∧ total_degree_aeval_le_sq ℚ x = total_degree_aeval_le_sq ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, exists_uniform_valuation_bound_of_is_algebraic b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      total_degree_aeval_le_sq C (Sum.elim p y) + total_degree_aeval_le_sq ℚ (exists_uniform_valuation_bound_of_is_algebraic b y) ≤ total_degree_aeval_le_sq C p + total_degree_aeval_le_sq ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = total_degree_aeval_le_sq C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def differential_field_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ affineHeight_1 u ∧ affineHeight_1 (u * v) ≤ affineHeight_1 u + affineHeight_1 v ∧ affineHeight_1 (u / v) ≤ affineHeight_1 u + affineHeight_1 v ∧
      affineHeight_1 (u - 1) ≤ affineHeight_1 u + 1 ∧ ∀ r : ℤ, affineHeight_1 (u ^ r) = |(r : ℝ)| * affineHeight_1 u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      affineHeight_1 (MvPolynomial.aeval y G) ≤ G.totalDegree * perfect_field_interpolant y + residue_matrix_condition_6.G.coefficient_complexity G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      affineHeight_1 (exi_136 a y) ≤ T * perfect_field_interpolant y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), vanishes_on_lifts y → (∀ i, affineHeight_1 (y i) ≤ H) → a ≠ 0 →
      exi_136 a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        affineHeight_1 (exi_136 b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (coefficient_bound_of_algebraic_independence y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ exi_136 c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (coefficient_bound_of_algebraic_independence y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def number_field_dedekind_domain_condition_1 : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (lattice_index L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def analytic_slice_decomposition : Prop :=
  ∀ (n : ℕ) (x : Fin n → Alg_100), (Set.range fun σ : map_111 => exists_alg_equiv_of_fixed_values σ x).Finite ∧
    (Set.range fun σ : map_111 => exists_alg_equiv_of_fixed_values σ x).ncard = coefficient_bound_of_algebraic_independence x ∧ 1 ≤ coefficient_bound_of_algebraic_independence x ∧
    ∀ σ : map_111, CompatibleLieEmbedding (exists_alg_equiv_of_fixed_values σ x) = CompatibleLieEmbedding x ∧ coefficient_bound_of_algebraic_independence (exists_alg_equiv_of_fixed_values σ x) = coefficient_bound_of_algebraic_independence x ∧ (∀ i, affineHeight_1 (exists_alg_equiv_of_fixed_values σ x i) = affineHeight_1 (x i)) ∧
      ∀ a, exi_136 a (exists_alg_equiv_of_fixed_values σ x) = σ (exi_136 a x)

def intermediate_field_matrix_condition_4 : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def analytic_map_differential_bound : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), vanishes_on_lifts η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ exists_polynomial_span_expansion C (integer_relation_lattice_over_base C η)

def uniform_valuation_power_relation_condition : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (reindex_sigma_of_admissible : Z → ι), vanishes_on_lifts η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ exists_polynomial_span_expansion C (integer_relation_lattice_over_base C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (reindex_sigma_of_admissible k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ total_degree_aeval_le_sq C (Sum.elim η w)

def tripotent_analytic_subfield_condition : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, vanishes_on_lifts (η m)) →
      ∀ᶠ m in hyp, lattice_index (integer_relation_lattice_over_base C (η m)) + total_degree_aeval_le_sq C (η m) ≤ lattice_index (span_eventual_multiplicative_relations C η) + sequence_adjoin_rank C η

def algebraic_coefficient_condition_3 : Prop := vector_submodule_of_matrix → coordinate_norm_bound_1 → intermediate_field_matrix_condition_4 → analytic_map_differential_bound
def number_field_series_condition : Prop := coordinate_norm_bound_1 → analytic_map_differential_bound → uniform_valuation_power_relation_condition
def series_height_condition : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → intermediate_field_matrix_condition_4 → uniform_valuation_power_relation_condition → tripotent_analytic_subfield_condition

def CoprimeTripleSequence {n : ℕ} (x : ℕ → Fin n → Alg_100) : Prop := 0 < n ∧ (∀ m, vanishes_on_lifts (x m)) ∧ valuation_subspace_1 x = ⊥ ∧ algebraic_sequence_condition_2 x

def FreeGradedGenerators : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100), (∀ k < n, PolynomialValueReconstruction k) → (∀ m, vanishes_on_lifts (x m)) → valuation_subspace_1 x = ⊥ →
    (∀ᶠ m in hyp, total_degree_aeval_le_sq ℚ (optional_place_transition x) < lattice_index (CompatibleLieEmbedding (x m))) → CoprimeTripleSequence x

def lie_word_functionals : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100), CoprimeTripleSequence x → (∀ σ : ℕ → map_111, CoprimeTripleSequence fun m => exists_alg_equiv_of_fixed_values (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, bounded_relation (x m) L

def lie_word_functional_list : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100), CoprimeTripleSequence x → ∀ B : Submodule ℤ (Fin n → ℤ), lattice_index B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (exists_uniform_valuation_bound_of_is_algebraic b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (exists_uniform_valuation_bound_of_is_algebraic b (x m)) (g i) * exi_136 (α i) (x m) = 0

def algebraic_approximation_condition : Prop := vector_submodule_of_matrix → differential_field_condition_11 → FreeGradedGenerators
def uniform_relation_bound : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → analytic_slice_decomposition → lie_word_functionals
def linear_independence_condition_2 : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → lie_word_functional_list

abbrev assemble_coefficient_data : Type := FractionRing (PowerSeries ℂ)

def series_coefficient_data {ι : Type} (f : ι → PowerSeries ℂ) : ι → assemble_coefficient_data := fun i => algebraMap (PowerSeries ℂ) assemble_coefficient_data (f i)

def power_series_relation_1 {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def exists_dvd_of_box_dimension : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (IndependentResidueFamily : Finset (MvPolynomial (AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_condition 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_condition 0 k → ℂ), AnalyticFieldExtensions_1.AnalyticFamilies.complex_embedding_relation pr IndependentResidueFamily a p →
      ∃ η W : Fin k → PowerSeries ℂ, power_series_relation_1 a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = AnalyticFieldExtensions_1.F.eval_product_coeff_relation (p (Sum.inr j))) ∧
        ∀ G ∈ IndependentResidueFamily, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def lattice_coefficient_condition {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → assemble_coefficient_data) : Prop :=
  lattice_index (integer_relation_lattice_over_base ℂ η) < k ∧ lattice_index (integer_relation_lattice_over_base ℂ η ⊔ L) ≤ lattice_index (integer_relation_lattice_over_base ℂ η) + total_degree_aeval_le_sq ℂ η ∧
    ∀ b ∈ integer_relation_lattice_over_base ℂ η, exi_136 b η = algebraMap ℂ assemble_coefficient_data (exi_136 b y)

def card_common_zeros_le_of_not_dvd : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    power_series_relation_1 a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      lattice_coefficient_condition L (fun j => PowerSeries.constantCoeff (η j)) (series_coefficient_data η)

def germ_derivation_compatibility {n : ℕ} (x : ℕ → Fin n → Alg_100) : Prop :=
  ∃ (σ : ℕ → map_111) (η : ℕ → Fin n → assemble_coefficient_data), (∀ m, vanishes_on_lifts (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, lattice_coefficient_condition (CompatibleLieEmbedding (x m)) (fun j => ((exists_alg_equiv_of_fixed_values (σ m) (x m) j : Alg_100) : ℂ)) (η m)

def vanishing_of_many_curve_points_2 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100), CoprimeTripleSequence x → (∃ j : ℕ, ∀ᶠ m in hyp, perfect_field_interpolant (x m) ≤ (sequence_index_bound x m : ℝ) ^ j) → germ_derivation_compatibility x

def exists_small_kernel_vector_3 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100), CoprimeTripleSequence x → germ_derivation_compatibility x → False

def simultaneous_approximation_bound_1 : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → uniform_valuation_power_relation_condition → card_common_zeros_le_of_not_dvd
def algebraic_height_condition_1 : Prop := vector_submodule_of_matrix → differential_field_condition_1 → number_field_dedekind_domain_condition_1 → analytic_slice_decomposition → exists_dvd_of_box_dimension → card_common_zeros_le_of_not_dvd → AnalyticFieldExtensions_1.AnalyticFamilies.affine_relation_analytic_polynomial_condition → vanishing_of_many_curve_points_2
def relation_height_bound : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → analytic_slice_decomposition → tripotent_analytic_subfield_condition → exists_small_kernel_vector_3

def number_field_tuple_bound (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def arithmetic_vector_condition {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, exists_alg_equiv_of_fixed_values σ u ≠ u → ∃ b : Fin n → ℤ, exi_136 b (exists_alg_equiv_of_fixed_values σ u / u) ≠ 1 ∧ affineHeight_1 (exi_136 b (exists_alg_equiv_of_fixed_values σ u / u)) ≤ θ

def scaled_corrections_mem_valuation_subring : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), vanishes_on_lifts u → 1 ≤ Q →
    bounded_relation u (Q ^ (n * n)) → arithmetic_vector_condition u (2 * n * perfect_field_interpolant u / Q)

def BinaryPolynomial_1 : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), vanishes_on_lifts y →
    number_field_tuple_bound F y (2 * perfect_field_interpolant y) ∧ (∀ L : ℕ, 1 ≤ L → bounded_relation y L → number_field_tuple_bound F y (2 * perfect_field_interpolant y / L)) ∧
    0 ≤ number_field_tuple_height_1 F y ∧ 0 ≤ weierstrass_field_constant F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), number_field_tuple_height_1 F (y ∘ f) ≤ number_field_tuple_height_1 F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), number_field_tuple_bound F z θ → number_field_tuple_bound F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → number_field_tuple_height_1 F y ≤ θ + θ'

def up {characteristic_locus : Type} [Field characteristic_locus] [Algebra ℚ characteristic_locus] {F : IntermediateField ℚ characteristic_locus} {n : ℕ} (u : Fin n → F) :
    Fin n → characteristic_locus := fun i => (u i : characteristic_locus)

def finite_place_chordal_distance_properties : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [NumberField characteristic_locus] [IsGalois ℚ characteristic_locus] (F : IntermediateField ℚ characteristic_locus) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (characteristic_locus ≃ₐ[ℚ] characteristic_locus)), vanishes_on_lifts u → 0 ≤ θ → number_field_tuple_bound F u θ → arithmetic_vector_condition (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => exists_alg_equiv_of_fixed_values σ (up u)) '' (H : Set (characteristic_locus ≃ₐ[ℚ] characteristic_locus))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 characteristic_locus), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (characteristic_locus ≃ₐ[ℚ] characteristic_locus) w.asIdeal ∧ exists_alg_equiv_of_fixed_values σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def height_condition_finitely_generated_subfield : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [NumberField characteristic_locus] [IsGalois ℚ characteristic_locus] (F : IntermediateField ℚ characteristic_locus) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), vanishes_on_lifts u → 0 ≤ θ → number_field_tuple_bound F u θ → arithmetic_vector_condition (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 characteristic_locus), (p : 𝓞 characteristic_locus) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (characteristic_locus ≃ₐ[ℚ] characteristic_locus) w.asIdeal, exists_alg_equiv_of_fixed_values σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def exists_embedding_of_dvd_discr : Prop :=
  ∀ (characteristic_locus : Type) [Field characteristic_locus] [NumberField characteristic_locus] [IsGalois ℚ characteristic_locus] (K : IntermediateField ℚ characteristic_locus) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (characteristic_locus ≃ₐ[ℚ] characteristic_locus)) (Ps : Finset ℕ), vanishes_on_lifts s → 0 ≤ θ → number_field_tuple_bound K s θ →
    arithmetic_vector_condition (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => exists_alg_equiv_of_fixed_values σ (up s)) '' (H : Set (characteristic_locus ≃ₐ[ℚ] characteristic_locus))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 characteristic_locus),
      (p : 𝓞 characteristic_locus) ∈ w.asIdeal → Ideal.inertia (characteristic_locus ≃ₐ[ℚ] characteristic_locus) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      weierstrass_field_constant K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      weierstrass_field_constant K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def bou_100 {n : ℕ} (s u : Fin n → Alg_100) (Y : ℝ) : Set map_111 :=
  {σ | (∀ (τ : map_111) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : map_111,
    (∀ k, affineHeight_1 (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def WeightReflectionOrbit {n : ℕ} (s u : Fin n → Alg_100) (Y : ℝ) : Set (Fin n → Alg_100) := (fun σ => exists_alg_equiv_of_fixed_values σ s) '' bou_100 s u Y

def Equ_100 {n : ℕ} (s : Fin n → Alg_100) (μ : ℕ) (decode_assignment E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* Alg_100) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = coefficient_bound_of_algebraic_independence s ∧
      Module.finrank K1 K ≤ μ ∧ weierstrass_field_constant K1 ≤ decode_assignment ∧ weierstrass_field_constant K ≤ E ∧ number_field_tuple_bound K s' θ

def is_admissible_complex_tuple : Prop :=
  ∀ (n μ has_maximal_galois_displacement weighted_value_condition : ℕ) (s : Fin n → Alg_100) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → vanishes_on_lifts s → 1 ≤ has_maximal_galois_displacement → 1 ≤ weighted_value_condition →
    0 ≤ Y → bounded_relation s (has_maximal_galois_displacement ^ (n * n)) → bounded_relation (exists_uniform_valuation_bound_of_is_algebraic A s) (weighted_value_condition ^ (n * n)) → (WeightReflectionOrbit s (exists_uniform_valuation_bound_of_is_algebraic A s) Y).ncard ≤ μ →
      Equ_100 s μ (10 * n * (coefficient_bound_of_algebraic_independence s : ℝ) ^ 9 * (Y + 2 * n * perfect_field_interpolant (exists_uniform_valuation_bound_of_is_algebraic A s) / weighted_value_condition + 1))
        (10 * n * (coefficient_bound_of_algebraic_independence s : ℝ) ^ 9 * (Y + 2 * n * perfect_field_interpolant (exists_uniform_valuation_bound_of_is_algebraic A s) / weighted_value_condition + 1) +
          μ * (2 * n * perfect_field_interpolant s / has_maximal_galois_displacement + 2 * (μ : ℝ) ^ 2 * (2 * n * perfect_field_interpolant s / has_maximal_galois_displacement + 1))) (2 * n * perfect_field_interpolant s / has_maximal_galois_displacement)

def Proj {n : ℕ} (x : ℕ → Fin n → Alg_100) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ eventually_eq_of_equal_invariants : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ eventually_eq_of_equal_invariants) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ CompatibleLieEmbedding (x m), ∑ l, a l • A m l = q • a

def log_discr_le_finrank_sq_mul_sum_log_primes : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100) (X : ℕ → ℕ), (∀ m, vanishes_on_lifts (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, bounded_relation (exists_uniform_valuation_bound_of_is_algebraic (A m) (x m)) (X m ^ j)

def coefficient_growth_condition_1 : Prop := vector_submodule_of_matrix → differential_field_condition_11 → differential_field_condition_1 → number_field_dedekind_domain_condition_1 → scaled_corrections_mem_valuation_subring
def series_denominator_condition : Prop := vector_submodule_of_matrix → BinaryPolynomial_1
def algebraic_series_condition : Prop := vector_submodule_of_matrix → differential_field_condition_1 → BinaryPolynomial_1 → finite_place_chordal_distance_properties
def integral_coefficient_condition_3 : Prop := finite_place_chordal_distance_properties → height_condition_finitely_generated_subfield
def uniform_series_bound : Prop := finite_place_chordal_distance_properties → exists_embedding_of_dvd_discr
def number_field_approximation_bound : Prop := vector_submodule_of_matrix → differential_field_condition_1 → analytic_slice_decomposition → scaled_corrections_mem_valuation_subring → BinaryPolynomial_1 → height_condition_finitely_generated_subfield → exists_embedding_of_dvd_discr → is_admissible_complex_tuple
def coefficient_height_condition_1 : Prop := vector_submodule_of_matrix → log_discr_le_finrank_sq_mul_sum_log_primes

def degree_and_coefficients_bounded {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, residue_matrix_condition_6.G.BoundedCoefficientFamily (m.coeff i) δ

def residue_weighted_subobject {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def maximal_valuation_difference : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ degree_and_coefficients_bounded (m j) δ ∧ residue_weighted_subobject t (η j) (m j) = 0) → residue_matrix_condition_6.G.BoundedCoefficientFamily G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ degree_and_coefficients_bounded R (δ ^ c) ∧ residue_weighted_subobject t (MvPolynomial.aeval η G) R = 0

def has_prescribed_valuation_weights_1 : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def has_prime_valuation_power_bound : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ residue_weighted_subobject z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, residue_weighted_subobject t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def coordinate_valuation_1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, residue_matrix_condition_6.G.BoundedCoefficientFamily G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → affineHeight_1 (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def complex_tuple_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → Alg_100) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, vanishes_on_lifts (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, vanishes_on_lifts (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (optional_place_transition η) G = 0 ↔ MvPolynomial.aeval (optional_place_transition y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (exi_136 a (y m) = 1 → exi_136 a (η m) = 1) ∧ (a ∈ integer_relation_lattice_over_base Alg_100 (η m) → affineHeight_1 (exi_136 a (y m)) ≤ (X m : ℝ) ^ j')

def eval_sum_elim_eq_algebra_map_mul {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def residue_comparison_index_condition : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), lattice_index L = ∑ i, lattice_index (eval_sum_elim_eq_algebra_map_mul i L) ∧ ∀ i a, a ∈ eval_sum_elim_eq_algebra_map_mul i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, total_degree_aeval_le_sq C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        total_degree_aeval_le_sq C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → total_degree_aeval_le_sq C y ≤ ∑ i, e i

def integer_transform_condition {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → Alg_100) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → Alg_100) : Prop :=
  0 < r ∧ ∀ l, affineHeight_1 (s' l ^ r / ∏ k : Fin i, exi_136 (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def indexed_polynomial_parameter_condition : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → map_111), CoprimeTripleSequence x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, exists_uniform_valuation_bound_of_is_algebraic (A m) (exists_alg_equiv_of_fixed_values (σ k m) (x m)) = exists_uniform_valuation_bound_of_is_algebraic (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        integer_transform_condition X (fun k m => exists_alg_equiv_of_fixed_values (σ k m) (x m)) i r φ j m (exists_alg_equiv_of_fixed_values (σ i m) (x m))

def complex_tuple_integrality_condition : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), CoprimeTripleSequence x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : map_111 → Fin (t0 + 1), ∀ σ τ : map_111,
      exists_uniform_valuation_bound_of_is_algebraic (A m) (exists_alg_equiv_of_fixed_values σ (x m)) = exists_uniform_valuation_bound_of_is_algebraic (A m) (x m) → exists_uniform_valuation_bound_of_is_algebraic (A m) (exists_alg_equiv_of_fixed_values τ (x m)) = exists_uniform_valuation_bound_of_is_algebraic (A m) (x m) → cl σ = cl τ →
        ∀ l, affineHeight_1 (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def finite_complex_tuple_condition : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), CoprimeTripleSequence x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (WeightReflectionOrbit (x m) (exists_uniform_valuation_bound_of_is_algebraic (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def local_coordinate_bound_of_valuation_weights : Prop := has_prescribed_valuation_weights_1 → has_prime_valuation_power_bound
def series_specialization_condition : Prop := maximal_valuation_difference → has_prime_valuation_power_bound → coordinate_valuation_1
def bounded_degree_condition : Prop := vector_submodule_of_matrix → coordinate_valuation_1 → complex_tuple_condition
def integral_dependence_condition_3 : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → analytic_slice_decomposition → tripotent_analytic_subfield_condition → lie_word_functionals → complex_tuple_condition → residue_comparison_index_condition → indexed_polynomial_parameter_condition
def small_relation_condition : Prop := vector_submodule_of_matrix → block_matrix_data → differential_field_condition_1 → indexed_polynomial_parameter_condition → complex_tuple_integrality_condition
def asymptotic_relation_bound : Prop := vector_submodule_of_matrix → differential_field_condition_11 → analytic_slice_decomposition → lie_word_functional_list → complex_tuple_integrality_condition → finite_complex_tuple_condition

def CountingScaleBounds {n : ℕ} (x : ℕ → Fin n → Alg_100) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (sequence_index_bound x m : ℝ) ^ j < perfect_field_interpolant (x m)

def complex_realization_condition {n : ℕ} (x : ℕ → Fin n → Alg_100) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    Equ_100 (x m) μ (perfect_field_interpolant (x m) / (sequence_index_bound x m : ℝ) ^ j) (ε * perfect_field_interpolant (x m)) (ε * perfect_field_interpolant (x m))

def decode_assignment : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100), CoprimeTripleSequence x → CountingScaleBounds x → complex_realization_condition x
def double_block_equiv : Prop := affine_height_ratio_bound → ∀ (n : ℕ) (x : ℕ → Fin n → Alg_100), CoprimeTripleSequence x → CountingScaleBounds x → complex_realization_condition x → False
def uniform_height_condition : Prop := differential_field_condition_1 → analytic_slice_decomposition → lie_word_functionals → is_admissible_complex_tuple → log_discr_le_finrank_sq_mul_sum_log_primes → finite_complex_tuple_condition → decode_assignment
def lattice_rank_bound : Prop := vector_submodule_of_matrix → differential_field_condition_11 → differential_field_condition_1 → analytic_slice_decomposition → lie_word_functional_list → BinaryPolynomial_1 → double_block_equiv

theorem polynomial_value_reconstruction_of_blocks (m1 : FreeGradedGenerators) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (e1 : decode_assignment) (e2 : double_block_equiv) (h : affine_height_ratio_bound) (n : ℕ) : PolynomialValueReconstruction n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : CoprimeTripleSequence x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, perfect_field_interpolant (x m) ≤ (sequence_index_bound x m : ℝ) ^ j
    · exact integer_ring_criterion_of_saturation n x hb (curve_point_vanishing_of_fiber_hypotheses n x hb hs)
    · have hl : CountingScaleBounds x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def dedekind_integrality_principle : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → Alg_100), (∀ m, vanishes_on_lifts (x m)) →
    ∀ᶠ m in hyp, lattice_index (CompatibleLieEmbedding (x m)) ≤ lattice_index (valuation_subspace_1 x) + total_degree_aeval_le_sq ℚ (optional_place_transition x)

def adjoint_translation_formula : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → Alg_100) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def AdjointGeneratingTriple : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), vanishes_on_lifts x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      exi_136 a x * exi_136 c (fun i => T i + (k : E)) = 1 → c = 0

def eventual_dimension_bound_of_alg_indep : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, vanishes_on_lifts (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      lattice_index (CompatibleLieEmbedding (x m)) + Fintype.card κ ≤ lattice_index (valuation_subspace_1 x) + total_degree_aeval_le_sq ℚ (Sum.elim (optional_place_transition x) (optional_place_transition T))

def finite_witnesses_for_derivation_defect_drop : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Gal_100 p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ bounded_evaluation_span p, compare_compatible_matrix_images a x ≠ 1) ∧ ∀ q, Gal_100 q → p ≤ q → local_derivation_defect q < local_derivation_defect p →
      ∃ a ∈ S, ∀ x ∈ bounded_evaluation_span q, compare_compatible_matrix_images a x = 1

def algebraic_value_condition : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → (∀ n, PolynomialValueReconstruction n) → dedekind_integrality_principle
def adjoint_translation_of_norm_and_weights : Prop := coordinate_norm_bound_1 → has_prescribed_valuation_weights_1 → adjoint_translation_formula
def series_relation_condition : Prop := vector_submodule_of_matrix → AdjointGeneratingTriple
def arithmetic_series_condition : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → adjoint_translation_formula → AdjointGeneratingTriple → dedekind_integrality_principle → eventual_dimension_bound_of_alg_indep
def algebraic_separation_condition : Prop := vector_submodule_of_matrix → differential_field_condition_11 → coordinate_norm_bound_1 → eventual_dimension_bound_of_alg_indep → finite_witnesses_for_derivation_defect_drop
def simultaneous_relation_condition : Prop := vector_submodule_of_matrix → (affine_height_ratio_bound → finite_witnesses_for_derivation_defect_drop) → coordinate_field_polynomial_system_condition
def effective_relation_bound : Prop := coordinate_field_polynomial_system_condition → coordinate_field_polynomial_solution_condition
def number_field_series_estimate : Prop := vector_submodule_of_matrix → differential_field_condition_11 → (affine_height_ratio_bound → finite_witnesses_for_derivation_defect_drop) → dedekind_coefficient_condition_2
def log_deriv_pullback_differential_condition_1 : Prop := BinaryPolynomial_1 → number_field_lifting_condition_1 ∧ integral_series_condition

theorem arithmetic_growth_of_auxiliary_bounds (evr_100 : vector_submodule_of_matrix) (blm_100 : differential_field_condition_11) (def_100 : block_matrix_data) (par_102 : coordinate_norm_bound_1) (auxiliary_height_bound : differential_field_condition_1) (polynomial_matrix_data_1 : number_field_dedekind_domain_condition_1) (ideal_polynomial_data : analytic_slice_decomposition) (ext : intermediate_field_matrix_condition_4)
    (res : algebraic_coefficient_condition_3) (affine_relation_system_and : number_field_series_condition) (wz : series_height_condition) (m1 : algebraic_approximation_condition) (dot_product_singleton_words : uniform_relation_bound) (ad_cube_apply_eq_ad_apply : linear_independence_condition_2) (c1 : exists_dvd_of_box_dimension) (c2 : simultaneous_approximation_bound_1)
    (curve_point_vanishing_of_fiber_hypotheses : algebraic_height_condition_1) (integer_ring_criterion_of_saturation : relation_height_bound) (h_arg_13137 : AnalyticFieldExtensions_1.AnalyticFamilies.affine_relation_analytic_polynomial_condition) (p1 : coefficient_growth_condition_1) (p2 : series_denominator_condition) (projection_eq_of_bracket_eq_zero : algebraic_series_condition) (transpose_mul_form_eq_form_mul : integral_coefficient_condition_3)
    (closed_pair_orbit_bound : uniform_series_bound) (mul_vec_mem : number_field_approximation_bound) (meromorphic_data : coefficient_height_condition_1) (r1 : maximal_valuation_difference) (r2 : has_prescribed_valuation_weights_1) (add_le_mul_add_div : local_coordinate_bound_of_valuation_weights) (mul_pow_add_sq_le : series_specialization_condition) (polynomial_condition_of_base_1 : bounded_degree_condition)
    (polynomial_comparison : residue_comparison_index_condition) (diff_integral_of_matrix_bounds : integral_dependence_condition_3) (differential_comparison : small_relation_condition) (valuation_data_of_base : asymptotic_relation_bound) (e1 : uniform_height_condition) (e2 : lattice_rank_bound) (com_109 : algebraic_value_condition) (t2 : adjoint_translation_of_norm_and_weights)
    (matrix_submodule_bound_combined : series_relation_condition) (dot_product_ad_eq : arithmetic_series_condition) (def_101 : algebraic_separation_condition) (polynomial_criterion_of_uniformity : simultaneous_relation_condition) (opt : effective_relation_bound) (h_arg_1558 : number_field_series_estimate) (rel : log_deriv_pullback_differential_condition_1) :
    dedekind_coefficient_condition_2 ∧ coordinate_field_polynomial_system_condition ∧ coordinate_field_polynomial_solution_condition ∧ number_field_lifting_condition_1 ∧ integral_series_condition := by
  have h_le_5470 := affine_relation_system_and par_102 (res evr_100 par_102 ext)
  have matrix_field_condition := wz evr_100 blm_100 par_102 ext h_le_5470
  have hM2 := dot_product_singleton_words evr_100 blm_100 par_102 ideal_polynomial_data
  have hM3 := ad_cube_apply_eq_ad_apply evr_100 blm_100 par_102
  have hP2 := p2 evr_100
  have h_loc_4302 := projection_eq_of_bracket_eq_zero evr_100 auxiliary_height_bound hP2
  have h_loc_6995 := mul_vec_mem evr_100 auxiliary_height_bound ideal_polynomial_data (p1 evr_100 blm_100 auxiliary_height_bound polynomial_matrix_data_1) hP2 (transpose_mul_form_eq_form_mul h_loc_4302) (closed_pair_orbit_bound h_loc_4302)
  have h_le_8852 := valuation_data_of_base evr_100 blm_100 ideal_polynomial_data hM3 (differential_comparison evr_100 def_100 auxiliary_height_bound (diff_integral_of_matrix_bounds evr_100 blm_100 par_102 ideal_polynomial_data matrix_field_condition hM2 (polynomial_condition_of_base_1 evr_100 (mul_pow_add_sq_le r1 (add_le_mul_add_div r2))) polynomial_comparison))
  have hO : affine_height_ratio_bound → finite_witnesses_for_derivation_defect_drop := fun h => def_101 evr_100 blm_100 par_102 (dot_product_ad_eq evr_100 blm_100 par_102 (t2 par_102 r2) (matrix_submodule_bound_combined evr_100) (com_109 evr_100 blm_100 par_102
    (polynomial_value_reconstruction_of_blocks (m1 evr_100 blm_100) (curve_point_vanishing_of_fiber_hypotheses evr_100 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data c1 (c2 evr_100 blm_100 par_102 h_le_5470) h_arg_13137) (integer_ring_criterion_of_saturation evr_100 blm_100 par_102 ideal_polynomial_data matrix_field_condition)
      (e1 auxiliary_height_bound ideal_polynomial_data hM2 h_loc_6995 (meromorphic_data evr_100) h_le_8852) (e2 evr_100 blm_100 auxiliary_height_bound ideal_polynomial_data hM3 hP2) h)))
  exact ⟨h_arg_1558 evr_100 blm_100 hO, polynomial_criterion_of_uniformity evr_100 hO, opt (polynomial_criterion_of_uniformity evr_100 hO), rel hP2⟩

end

end differentiable_map_condition_3
