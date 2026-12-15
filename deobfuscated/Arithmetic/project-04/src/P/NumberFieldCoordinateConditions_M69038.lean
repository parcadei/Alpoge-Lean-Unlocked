import P.OrthogonalTripotentDecomposition_M32657

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set
open DynamicalSetting_1 (base_field)
section differential_membership_iff
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def exists_auxiliary_polynomial_degree_bound (D : κ → R → R) (f : Option κ → R) : R := (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det
variable (Ω) in
def map_aeval_eq_zero_of_ker_le (x : ι → R) : Submodule Ω R := span Ω (range x)
variable (Ω) in
def directional_polynomial_function_condition (D : κ → R → R) (x : ι → R) : Submodule Ω R := map_aeval_eq_zero_of_ker_le Ω fun J : Option κ → ι => exists_auxiliary_polynomial_degree_bound D (x ∘ J)
variable (Ω) in
structure PadicComplexRealization (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) : Prop where
  mem : insert 1 (range y) ⊆ range x
  top : adjoin Ω (range x) = ⊤
  ne : θ ≠ 0
  pos : 0 < e
  cert : span Ω {θ} * map_aeval_eq_zero_of_ker_le Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ directional_polynomial_function_condition Ω D x ^ e * map_aeval_eq_zero_of_ker_le Ω x ^ N
variable (Ω) in
def GermExpressionBound (D : κ → R → R) (x : ι → R) (θ : R) (a w : ℕ) : Submodule Ω R := span Ω {θ ^ a} * directional_polynomial_function_condition Ω D x ^ w * map_aeval_eq_zero_of_ker_le Ω x ^ (a - w * (Fintype.card κ + 1))
def ProjectiveKobayashiChain (δ : τ → R → R) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (ρ : ℕ) : Prop :=
  ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I]
def Z (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) : τ ⊕ I × κ → L := Sum.elim (algebraMap Ω L ∘ t) fun p => ι p.1 (y p.2)
variable (k) in
def Num_100 [Algebra k L] (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, OrthogonalTripotentDecomposition (k := k) (Z t y ι) D → PairedRepresentationBounds D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
variable {r : ℕ} (ψ : Fin r → R) {Λ : Type} [Fintype Λ] (j : Λ × Fin r → R →ₐ[Ω] L)
def exists_integral_commutator_expansion : L := ∏ l, (Matrix.of fun a b => j (l, a) (ψ b)).det
variable (k) in
def Φ [Algebra k L] : IntermediateField k L := adjoin k (range fun π : Equiv.Perm (Λ × Fin r) => exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j)
variable (Ω) in
def embedding_family_condition_1 : Prop := 0 < r ∧ LinearIndependent Ω ψ ∧ adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤
end differential_membership_iff
def derivation_tower_condition (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, extension_valuation_condition k Ω → IsTranscendenceBasis k t → OrthogonalTripotentDecomposition y D → GeometricReductionHypotheses Ω R → GeneralType_1 Ω R → p Ω R τ κ t y D
def embedding_family_condition (k Ω R I : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Fintype I]
    (p : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] ι, DerivationEmbeddingFamily ι → p L ι
def differential_certificate_induction (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k], p k

def intermediate_field_valuation_extension_condition_2 : Prop := uniform_local_cover_condition fun Ω R _ _ _ _ _ _ y D => GeneralType_1 Ω R → ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), PadicComplexRealization Ω y (D ·) x θ e N
def prime_power_window_valuation_extension_condition : Prop := uniform_local_cover_condition fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, PadicComplexRealization Ω y (D ·) x θ e N → GeneralType_1 Ω R ∧
  ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ GermExpressionBound Ω (D ·) x θ a w, PairedRepresentationBounds D (e * a + w) (fun _ => 1) g
def multivariate_relation_condition_4 : Prop := intermediate_field_valuation_extension_condition_2 → prime_power_window_valuation_extension_condition → dehomogenization_coeff_spec_1 → eventual_linear_change_height_criterion → scalar_extension_hypothesis → general_type_descent_of_valuation → mv_polynomial_elimination_condition
def uniform_valuation_condition : Prop := differential_certificate_induction fun k _ => derivation_tower_condition k fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ M (x : Fin M → R) θ e N, PadicComplexRealization Ω y (D ·) x θ e N → ∀ a w, w * (Fintype.card κ + 1) ≤ a →
  ∀ U ≤ GermExpressionBound Ω (D ·) x θ a w, ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), map_aeval_eq_zero_of_ker_le Ω g = U ∧ range t ⊆ range b ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, embedding_family_condition k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, Num_100 k t y ι (e * a + w) c b (∏ i, ι i (g (J i)))
def complex_family_condition : Prop := uniform_local_cover_condition fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (x : ι → R), ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g,
  PairedRepresentationBounds D m (fun O => ht x O ^ a) g → δ ^ (m + a + 1) * g ∈ span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * map_aeval_eq_zero_of_ker_le Ω μ
def absolute_value_bound_statement : Prop := uniform_local_cover_condition fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, PadicComplexRealization Ω y (D ·) x θ e N → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) m ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → 0 < m → ∃ (l : ℕ) (K : ℕ → Submodule Ω R), ρ * (Fintype.card κ + 1) ≤ l ∧ ProjectiveKobayashiChain (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ GermExpressionBound Ω (D ·) x θ (m * l) (i * m)) ∧ ∃ d ∈ map_aeval_eq_zero_of_ker_le Ω x ^ (m * l), d ≠ 0 ∧ θ ^ (m * l) * d ∈ K 0
def valuation_transfer_condition_2 : Prop := uniform_local_cover_condition fun Ω R κ _ _ _ _ _ _ D => ∀ M (x : Fin M → R) l (J : Option κ → Fin M), exists_auxiliary_polynomial_degree_bound (D ·) (x ∘ J) ≠ 0 → ∀ d ∈ map_aeval_eq_zero_of_ker_le Ω x ^ l, d ≠ 0 →
  ∃ l', ∃ d' ∈ map_aeval_eq_zero_of_ker_le Ω x ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ J) P

def minor_function_space : Prop := derivation_tower_condition base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), embedding_family_condition_1 Ω ψ ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), embedding_family_condition base_field Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Num_100 base_field t y ι m c b (g • exists_integral_commutator_expansion ψ ι)
def field_valuation_extension_condition (k : Type) [Field k] : Prop := derivation_tower_condition k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, PairedRepresentationBounds D m (fun _ => 1) (ψ i)) ∧
  ∀ n, embedding_family_condition k Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, Num_100 k t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
def normalized_weight_valuation_condition : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra base_field Ω] [Algebra Ω L] [Algebra base_field L] [IsScalarTower base_field Ω L] [Algebra base_field S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), extension_valuation_condition base_field L →
  IsTranscendenceBasis base_field t → is_valuation_minimal base_field O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : base_field, ∃ h, φ ⟨algebraMap base_field L c, h⟩ = algebraMap base_field S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType_1 (adjoin base_field (range s)) S → GeneralType_1 Ω L

def polynomial_relation_condition_18 : Prop := uniform_local_cover_condition fun k L σ _ _ _ _ _ z D => ∀ (O : ValuationSubring L) i π D', is_valuation_minimal k O z i → siegel_uniformization_1 O π → OrthogonalTripotentDecomposition (k := k) (Function.update z i π) D' →
  (∃ e : ℕ, 0 < e ∧ O.valuation (eval_complexity_bound D' z * π / z i - e) < 1) ∧ ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S) Δ, IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨z j.1, h⟩ = w j) → OrthogonalTripotentDecomposition (k := k) w Δ → ∀ j (f : O), ∃ h, φ ⟨D j.1 f, h⟩ = Δ j (φ f)
def intermediate_valuation_condition_63 : Prop := field_valuation_extension_condition base_field → ∀ (F : Type) [Field F] [Algebra base_field F], extension_valuation_condition base_field F → field_valuation_extension_condition F
def intermediate_field_bound : Prop := differential_certificate_induction fun k _ => derivation_tower_condition k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ (O : ValuationSubring R) i₀, is_valuation_minimal k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) →
  ∀ n, embedding_family_condition k Ω R (Fin (n + 1)) fun L _ _ _ _ ι => let T := {O' : ValuationSubring L | is_valuation_minimal k O' (Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
    (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
    (siegel_uniformization_1 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, OrthogonalTripotentDecomposition (k := k) (Z t y ι) D → ∀ a, weighted_witt_matrix_condition (D a) O' univ)
def general_type_transfer : Prop := differential_certificate_induction fun k _ => field_valuation_extension_condition k → derivation_tower_condition k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => GeneralType_1 k Ω → GeneralType_1 k R
def valuation_extension_condition_74 : Prop := dehomogenization_coeff_spec_1 → parabolic_automorphism_condition → mv_polynomial_elimination_condition → (∀ (F : Type) [Field F] [Algebra base_field F], extension_valuation_condition base_field F → field_valuation_extension_condition F) → general_type_transfer → general_type_transitivity
def local_section_map_property (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (r : ℕ), (Fin r → R) → Prop) : Prop :=
  PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => extension_valuation_condition Ω R → GeometricReductionHypotheses Ω R → ∀ r ψ, embedding_family_condition_1 Ω ψ → p k Ω R r ψ
def prime_power_valuation_comparison : Prop := local_section_map_property fun k Ω R _ _ _ _ _ r ψ => ∀ (Λ : Type) [Fintype Λ], embedding_family_condition k Ω R (Λ × Fin r) fun L _ _ _ _ ι => exists_integral_commutator_expansion ψ ι ≠ 0 ∧
  (∀ (Λ' : Type) [Fintype Λ'] (e : Λ' × Fin r ↪ Λ × Fin r), Φ k ψ (ι ∘ e) ≤ Φ k ψ ι) ∧ (4 ≤ Fintype.card Λ → ∀ e : Option (Fin r) ↪ Λ × Fin r,
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ ⨆ i, (ι (e i)).fieldRange) ∧ ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ Φ k ψ ι) ∧ ι z ∘ ψ = c • A.mulVec ν)
def zilber_pink_height_bound_13 : Prop := local_section_map_property fun k Ω R _ _ _ _ _ r ψ => GeneralType_1 Ω R → ∃ s₀, ∀ s ≥ s₀, embedding_family_condition k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
  Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L
def valuation_relation_hypothesis : Prop := derivation_tower_condition base_field fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∃ n > 0, embedding_family_condition base_field Ω R (Fin n) fun L _ _ _ _ _ =>
  ∃ W : IntermediateField base_field L, GeneralType_1 base_field W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def number_field_polynomial_height_condition_6 : Prop := dehomogenization_coeff_spec_1 → etale_solution_closure_laws → siegel_family_number_field_valuation_condition → differential_span_height_comparison → scalar_extension_hypothesis → general_type_descent_of_valuation → prime_power_valuation_comparison → zilber_pink_height_bound_13 → minor_function_space → valuation_relation_hypothesis
def adjoint_span_continuity_hypothesis : Prop := dehomogenization_coeff_spec_1 → parabolic_automorphism_condition → mv_polynomial_elimination_condition → prime_arithmetic_condition → differential_span_height_comparison → general_type_finite_sup_condition → number_field_prime_condition_16 → valuation_relation_hypothesis → exists_general_type_subfield_algebraic_over_join
def intermediate_valuation_condition_64 : Prop := valuation_minimal_transcendence_basis_criterion → parabolic_automorphism_condition → mv_polynomial_elimination_condition → normalized_weight_valuation_condition → uniform_rational_point_condition

def local_basis_condition : Prop := ∀ (W : Type) [Field W] [CharZero W], GeneralType_1 ℚ W → TorusCoordinateRealization ℚ W → Algebra.IsAlgebraic ℚ W
def torsion_action_condition : Prop := lie_valuation_induction fun Ω R _ _ _ => ∀ [CharZero Ω], TorusCoordinateRealization ℚ Ω → TorusCoordinateRealization Ω R → GeometricReductionHypotheses Ω R ∧ ∀ C : IntermediateField Ω R, GeneralType_1 Ω C → C = ⊥
def even_theta_parameter_criterion : Prop := ∀ (L ι ν μ : Type) [Field L] [Algebra base_field L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ eval_eq_zero_of_mapped_theta_vanishing base_field c,
  ∀ (c' : ι → base_field) (L' : Type) [Field L'] [Algebra base_field L'] (coordinate_values : ν → L'), s ∉ eval_eq_zero_of_mapped_theta_vanishing base_field c' → eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim c ξ) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim (algebraMap _ L' ∘ c') coordinate_values) →
    (∀ x : ν → base_field, eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim c ξ) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim c' x) → eval_eq_zero_of_mapped_theta_vanishing base_field coordinate_values ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x) → GeneralType_1 base_field (adjoin base_field (range (coordinate_values ∘ e))) →
    GeneralType_1 (adjoin base_field (range c)) (adjoin (adjoin base_field (range c)) (range (ξ ∘ e)))
def derivation_rank_condition_1 : Prop := parabolic_automorphism_condition → number_field_prime_condition_16 → torsion_action_condition → even_theta_parameter_criterion → Uniform_1
def even_theta_power_transfer : Prop := ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → base_field), CutOutInWeight_1 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 X Z ∧ CutOutInWeight_1 B Z
def matrix_growth_condition_1 : Prop := even_theta_power_transfer → Uniform_1 → SeparatingFormFamily
def intermediate_field_valuation_extension_property : Prop := SeparatingFormFamily → Count_1
def intermediate_field_valuation_condition : Prop := GT.shafarevich_finiteness_condition → parabolic_automorphism_condition → Count_1 → uniform_hyperelliptic_point_bound
end UniformBounds_1
