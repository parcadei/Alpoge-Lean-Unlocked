import P.ArithmeticFunctionFamily_M32806

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Filter Module
open Fintype (card)
open DynamicalSetting_1 (base_field)
section differential_membership_iff
variable {F K S β σ κ ι : Type} [Field F] [Field K] [Field S] [Algebra F K] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
structure ScaledLaurentMonomialData (x : ι → K) (a X : K) {l : ℕ} (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ) : Prop where
  ne : X ≠ 0 ∧ ∀ j, e j ≠ 0
  mem : X ∈ range x ∧ ∀ j, X * e j ∈ range x
  mon : a = ∏ j, e j ^ δ j ∧ ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j
def eta_100 (D : κ → Derivation F K K) {l : ℕ} (e : Fin l → K) (h : κ → K) : K := (∏ j, e j) * eval_complexity_bound D h / ∏ i, h i
structure Ab [Algebra F S] [Algebra base_field S] (s : β → S) (Δ : β ⊕ σ → Derivation base_field S S) (x : ι → S) (Ψ : ℕ → ℕ → Submodule F S) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c')
  wr : ∀ w c f, (∀ o, f o ∈ Ψ w c) → exists_auxiliary_polynomial_degree_bound (Δ <| .inr ·) f ∈ Ψ ((card σ + 1) * w + 1) ((card σ + 1) * c)
  ext : ∀ (v : β ⊕ σ → S) (P : MvPolynomial (β ⊕ σ) base_field) g n r w c, eval_complexity_bound Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) →
    (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * eval_complexity_bound Δ v ∈ Ψ (r * w + 1) (r * c) → g * eval_complexity_bound Δ v ∈ Ψ (w + 1) c
def exists_residue_specialization {L : Type} [Field L] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end differential_membership_iff
def valuation_derivation_principle (p : ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra Ω L] [Algebra base_field S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] (O : ValuationSubring L),
    (O →+* S) → (σ → Derivation Ω L L) → (β → S) → (β ⊕ σ → Derivation base_field S S) → Prop) : Prop :=
  ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra base_field Ω] [Algebra Ω L] [Algebra base_field L] [IsScalarTower base_field Ω L] [Algebra base_field S] [Fintype β] [DecidableEq β] [Fintype σ]
    [DecidableEq σ] (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (y : σ → L) D s y' Δ, extension_valuation_condition base_field L → IsTranscendenceBasis base_field t → OrthogonalTripotentDecomposition (k := Ω) y D →
    is_valuation_minimal base_field O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl none) → siegel_uniformization_1 O (algebraMap Ω L (t none)) → Function.Surjective φ → IsLocalHom φ →
    (∀ c : base_field, ∃ h, φ ⟨algebraMap base_field L c, h⟩ = algebraMap base_field S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t (some j)), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
    OrthogonalTripotentDecomposition (k := base_field) (Sum.elim s y') Δ → p Ω L S β σ O φ D s Δ
def sized_presentation_condition : Prop := valuation_derivation_principle fun Ω L S _ _ _ _ _ _ _ _ _ _ _ O φ D s Δ => ∀ (F ι : Type) [Field F] [Algebra F S] [Fintype ι] (x : ι → O), range (algebraMap F S) ⊆ exists_residue_specialization φ (range (algebraMap Ω L)) →
  ∃ Ψ : ℕ → ℕ → Submodule F S, Ab s Δ (φ ∘ x) Ψ ∧ ∀ w c, (Ψ w c : Set S) = exists_residue_specialization φ {g | PairedRepresentationBounds D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}
def field_tower_property (p : ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra base_field S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [DecidableEq κ], (β → S) → (σ → S) → (κ → K) → (κ → Derivation F K K) → (β ⊕ σ ⊕ κ → Derivation base_field S S) → Prop) : Prop :=
  ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra base_field F] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra base_field S] [IsScalarTower F K S] [IsScalarTower base_field F S]
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] (s : β → F) ξ y D Δ, IsTranscendenceBasis base_field s → OrthogonalTripotentDecomposition (k := F) y D →
    OrthogonalTripotentDecomposition (k := base_field) (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ → p F K S β σ κ (algebraMap F S ∘ s) ξ y D Δ
def bounded_span_condition {F S σ : Type} [Field F] [Field S] [Algebra F S] [Fintype σ] (U : Submodule F S) (a : S) (ξ : σ → S) (N : ℕ) : Prop := a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → a * ∏ i, ξ i ^ γ i ∈ U
def valuation_descent_condition_2 : Prop := field_tower_property fun F K S _ σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a X l e (h : κ → K) δ lam W (ρ : K) w c c₀, Ab s Δ (algebraMap K S ∘ x) Ψ →
  insert 1 (range y) ⊆ range x → adjoin F (range x) = ⊤ → ScaledLaurentMonomialData (l := l) x a X e h δ → eval_complexity_bound D h ≠ 0 → 0 < W → bounded_span_condition (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) →
  (∀ v ∈ map_aeval_eq_zero_of_ker_le F x ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) → ∀ γ : σ → ℕ, (∀ i, γ i ≤ 1) → ∀ v ∈ map_aeval_eq_zero_of_ker_le F x ^ c,
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * eta_100 D e h * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀
def valuation_subring_cover_condition : Prop := uniform_local_cover_condition fun F K κ _ _ _ _ _ _ D => ∀ O : ValuationSubring K, Over F O → ∀ a ≠ (0 : K), ∀ u : κ → K, (∀ i, u i ∈ O) →
  ∃ (l : ℕ) (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ), ScaledLaurentMonomialData (Option.elim · 1 e) a 1 e h δ ∧ (∀ j, e j ∈ O) ∧ eval_complexity_bound D h ≠ 0 ∧ eval_complexity_bound D u / eta_100 D e h ∈ O
def GradedAnalyticSystem {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] [DecidableEq κ] (y : κ → K) (D : κ → Derivation F K K) {M n : ℕ} (x : Fin M → K) (a : K) (m : ℕ) (g : Fin n → K) : Prop :=
  insert 1 (range y) ⊆ range x ∧ adjoin F (range x) = ⊤ ∧ ∃ (b l : ℕ) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (δ : Fin b → Fin l → ℤ), (∀ i, ScaledLaurentMonomialData x a (X i) (e i) (h i) (δ i) ∧
    eval_complexity_bound D (h i) ≠ 0 ∧ ∀ j, X i * g j / eta_100 D (e i) (h i) ^ m ∈ range x) ∧ ∀ c, ∃ N, map_aeval_eq_zero_of_ker_le F x ^ (c + N) ≤ map_aeval_eq_zero_of_ker_le F (X ^ c) * map_aeval_eq_zero_of_ker_le F x ^ N
def even_theta_relations_compatibility_1 : Prop := uniform_local_cover_condition fun _ K _ _ _ _ _ _ y D => ∀ m > 0, ∀ a ≠ (0 : K), ∀ n (g : Fin n → K), (∀ j, g j ∈ ThetaAdditionLaw D m) → ∃ (M : ℕ) (x : Fin M → K), GradedAnalyticSystem y D x a m g
def scaled_chart_power_membership : Prop := field_tower_property fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a m n (g : Fin n → K) lam W, Ab s Δ (algebraMap K S ∘ x) Ψ →
  GradedAnalyticSystem y D x a m g → 0 < W → bounded_span_condition (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) → ∃ c, ∀ J, ∀ f ∈ map_aeval_eq_zero_of_ker_le F g ^ (W * J), algebraMap K S (a ^ (m * J) * f) ∈ Ψ ((lam + 1) * m * W * J) c
def field_tower_principle_1 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Algebra base_field k] [Algebra base_field F], Prop) : Prop :=
  PrimeFamilyCompatibility fun k F K _ _ _ _ _ _ => ∀ [Algebra base_field k] [Algebra base_field F] [IsScalarTower base_field k F], extension_valuation_condition base_field k → extension_valuation_condition k K → GeometricReductionHypotheses k K → p k F K
def box_specialization_span_condition : Prop := field_tower_principle_1 fun k F K _ _ _ _ _ _ _ _ => ∀ (U : Set K) N, Box k F U N → ∀ (β κ : Type) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (s : β → F) (y : κ → K),
  IsTranscendenceBasis base_field s → IsTranscendenceBasis F y → ∃ (Ω L S σ : Type) (_ : Field Ω) (_ : Field L) (_ : Field S) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Algebra base_field Ω) (_ : Algebra k Ω)
    (_ : Algebra Ω L) (_ : Algebra base_field L) (_ : Algebra k L) (_ : IsScalarTower base_field Ω L) (_ : IsScalarTower k Ω L) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra base_field S) (_ : IsScalarTower F K S)
    (_ : IsScalarTower base_field F S) (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (z : σ → F) (ξ : σ → L) (coordinate_values : σ → S) (j : K →ₐ[k] L) (a : K),
    IndependentTriple Ω j ∧ IsTranscendenceBasis k z ∧ (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ extension_valuation_condition base_field L ∧ IsTranscendenceBasis base_field t ∧
    is_valuation_minimal base_field O (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) (.inl none) ∧ siegel_uniformization_1 O (algebraMap Ω L (t none)) ∧ Function.Surjective φ ∧ IsLocalHom φ ∧
    (∀ c : base_field, ∃ h, φ ⟨algebraMap base_field L c, h⟩ = algebraMap base_field S c) ∧ (∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i)) ∧ (∀ i, ∃ h, φ ⟨ξ i, h⟩ = coordinate_values i) ∧
    (∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f) ∧ range (algebraMap F S) = exists_residue_specialization φ (range (algebraMap Ω L)) ∧ AlgebraicIndependent K coordinate_values ∧
    (∀ V : Set K, exists_residue_specialization φ (span Ω (j '' V)) ⊆ span (adjoin F (range coordinate_values)) (algebraMap K S '' V)) ∧
    a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → algebraMap K S a * ∏ i, coordinate_values i ^ γ i ∈ exists_residue_specialization φ (span Ω (j '' U))
def valuation_intermediate_condition : Prop := field_tower_principle_1 fun k F K _ _ _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D lam W, OrthogonalTripotentDecomposition (k := k) z D → 0 < W → Box k F (ThetaAdditionLaw D (lam * W) : Set K) (2 * W + 1) →
  (Function.Surjective (algebraMap F K) → Ari_100 k K (lam + 1)) ∧ (GeneralType_1 k K → ∀ m > 0, ∀ d : ℕ, Ari_100 F K m → Algebra.trdeg F K = d →
    ∃ w, ∀ J, (W * J + d).choose d ≤ exi_111 F (ThetaAdditionLaw D ((lam + 1) * m * W * J + w) : Set K))
def theta_addition_bound_of_valuation_descent : Prop := dehomogenization_coeff_spec_1 → valuation_minimal_transcendence_basis_criterion → parabolic_automorphism_condition → eventual_linear_change_height_criterion → number_field_analytic_bound_criterion → intermediate_field_ideal_condition_3 → ideal_extension_condition → sized_presentation_condition → valuation_descent_condition_2 → even_theta_relations_compatibility_1 → scaled_chart_power_membership → box_specialization_span_condition → valuation_intermediate_condition
def ratio_multiplier_intermediate_valuation_condition : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ z D => ∀ [Algebra base_field k], extension_valuation_condition base_field k → ∀ m, ∀ g ≠ 0, PairedRepresentationBounds D m (fun O => (ht z O)⁻¹) g →
  span (adjoin k (range z)) (ThetaAdditionLaw D ((card σ + 1) * m + 1) : Set K) = ⊤
def smoothness_condition : Prop := ∀ n e : ℕ, ∃ m > 0, lie_valuation_induction fun k K _ _ _ => ∀ z : Fin (n + 1) → K, adjoin k (range z) = ⊤ → Algebra.trdeg k K = n → GeometricReductionHypotheses k K →
  (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ MvPolynomial.aeval z P = 0) → GeneralType_1 k K → Ari_100 k K m
def valuation_extension_condition_135 : Prop := ∀ n : ℕ, ∃ m > 0, lie_valuation_induction fun k K _ _ _ => ∀ [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k K → Algebra.trdeg k K = n → GeneralType_1 k K → Ari_100 k K m
def arithmetic_function_family_of_smoothness : Prop := dehomogenization_coeff_spec_1 → parabolic_automorphism_condition → intermediate_ideal_condition_2 → number_field_analytic_bound_criterion → ideal_extension_condition → valuation_intermediate_condition → ratio_multiplier_intermediate_valuation_condition → smoothness_condition → valuation_extension_condition_135
def general_position_bound_of_valuation_extension : Prop := dehomogenization_coeff_spec_1 → parabolic_automorphism_condition → mv_polynomial_elimination_condition → prime_arithmetic_condition → number_field_analytic_bound_criterion → intermediate_field_ideal_condition_3 → ideal_extension_condition → valuation_intermediate_condition → ratio_multiplier_intermediate_valuation_condition → valuation_extension_condition_135 → GeneralPosition_1.Bounded_1
def height_bound_condition_3 : Prop := uniform_hypersurface_condition fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ X → ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, MvPolynomial.aeval ξ P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0) → ∀ n (y : Fin n → L), (∀ i, y i ∈ map_aeval_eq_zero_of_ker_le k ξ) → ¬ AlgebraicIndependent k y →
    ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ B ∧ MvPolynomial.aeval y P = 0
def uniform_multiplier_for_span_power : Prop := ∀ N B m : ℕ, ∃ c, uniform_local_cover_condition fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ map_aeval_eq_zero_of_ker_le k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ B ∧ MvPolynomial.aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, PairedRepresentationBounds D m (fun O => ht ξ O ^ (2 * N * m)) g → d * g ∈ span k (insert 1 (range ξ)) ^ c
def theta_stabilizer_action_norm_bound : Prop := uniform_hypersurface_condition fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition_1.CutOutInWeight_1 δ X → ∀ e, GeneralPosition_1.Dominates_1 e X → GeneralPosition_1.Dominates_1 B X
def even_theta_compatibility_of_general_position : Prop := dehomogenization_coeff_spec_1 → ideal_extension_condition → height_bound_condition_3 → uniform_multiplier_for_span_power → GeneralPosition_1.Bounded_1 → theta_stabilizer_action_norm_bound
def lang_of_even_theta_and_invariance : Prop := theta_stabilizer_action_norm_bound → GeneralPosition_1.SeparatingFormFamily → GeneralPosition_1.Lang_1
theorem bounded_ratio_multiplier_of_joint_hypotheses (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (sub : parabolic_automorphism_condition) (exi_138 : eventual_linear_change_height_criterion) (exi_145 : mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : prime_arithmetic_condition) (exists_unique_power_series_lift : intermediate_field_ideal_condition_2) (exists_uniform_section_bound : intermediate_ideal_condition_1) (even_theta_relation_estimate : ExtendedRiemannHypothesis_1) (ord : even_theta_compatibility) (field_tower_derivation_property_of_uniformity : power_series_subspace_bound_transfer) (exists_algebraic_theta_stabilizer : bounded_signed_level_realization) (valuation_one_of_integrality_criterion : intermediate_field_ideal_condition) (box : intermediate_field_ideal_condition_1)
    (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (uniform_bound_of_auxiliary_estimates : intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : ideal_extension_condition) (psi : sized_presentation_condition) (valuation_descent_condition_holds : valuation_descent_condition_2) (finite_bound_of_valuation_extension : even_theta_relations_compatibility_1) (uniform_submodule_bound_of_stronger_bound : scaled_chart_power_membership) (valuation_finiteness_of_ideal_condition : box_specialization_span_condition) (tow : theta_addition_bound_of_valuation_descent) (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) (field_tower_polynomial_criterion : smoothness_condition) (hm0 : arithmetic_function_family_of_smoothness) (uniform_intermediate_valuation_condition_1 : general_position_bound_of_valuation_extension) (deg : height_bound_condition_3)
    (polynomial_bound_of_differential_measure : uniform_multiplier_for_span_power) (exists_uniform_lattice_bound_1 : even_theta_compatibility_of_general_position) (valuation_bound_of_integrality_2 : lang_of_even_theta_and_invariance) : GeneralPosition_1.Bounded_1 ∧ (GeneralPosition_1.SeparatingFormFamily → GeneralPosition_1.Lang_1) :=
  have t := tow exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd sub exi_138 scaled_ratio_mem_valuation_subring uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization psi valuation_descent_condition_holds finite_bound_of_valuation_extension uniform_submodule_bound_of_stronger_bound valuation_finiteness_of_ideal_condition
  have b := uniform_intermediate_valuation_condition_1 exists_homogeneous_of_bounded_polynomial sub exi_145 exists_ring_model_of_product_independence scaled_ratio_mem_valuation_subring uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization t homogeneous_descent_of_ratio_generation (hm0 exists_homogeneous_of_bounded_polynomial sub (box exists_homogeneous_of_bounded_polynomial exists_unique_power_series_lift exists_uniform_section_bound even_theta_relation_estimate ord field_tower_derivation_property_of_uniformity exists_algebraic_theta_stabilizer valuation_one_of_integrality_criterion) scaled_ratio_mem_valuation_subring uniform_algebra_bounds_of_dehomogenization t homogeneous_descent_of_ratio_generation field_tower_polynomial_criterion)
  ⟨b, valuation_bound_of_integrality_2 (exists_uniform_lattice_bound_1 exists_homogeneous_of_bounded_polynomial uniform_algebra_bounds_of_dehomogenization deg polynomial_bound_of_differential_measure b)⟩
end UniformBounds_1
