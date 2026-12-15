module
public import P.ProjectiveImageCriterion_M90199
public import P.SmoothHomogeneousFamily_M54617
public import P.WeightedNormMulLe_M02675
public import P.AffineChartOfDegreeGrowth_M98793

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}

def ideal_pair_compatibility (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded_1 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def matrix_function_level_condition (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  ideal_pair_compatibility s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | Siegel_1 d.2} fun (o : Option (Option (upper_triangular_indices g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * theta_value_at_level M d.2 (f i)

def bombieri_lang_height_condition (g M s : ℕ) : Prop := (∀ a : Der_100 g M, matrix_function_level_condition s M 1 fun τ => theta_value_at_level M τ a) ∧
  (∀ f : Frame g M, matrix_function_level_condition s M (matrix_size_bound_3 g) fun τ => derivation_divergence M τ f) ∧
  (∀ E : Fin g → Der_100 g M, matrix_function_level_condition s M (g + 2) fun τ => theta_matrix_value M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → Der_100 g M),
    ideal_pair_compatibility s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel_1 d.2.1}
      (Sum.elim (fun i d => d.1.1 * theta_value_at_level M d.2.1 (f i)) fun j d => d.1.2 * the_102 M d.2.1 d.2.2 (c j))

def growth_comparison_1 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → bombieri_lang_height_condition g M (G (g + M))

def ConjugateTorusForms (P : WeightedGenerators g M) (σ₀ : Der_100 g 2 → Der_100 g M)
    (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ) : Prop :=
  derivation_index_compatibility σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ) ∧ (rank_reindex_matrix M σ₀).1 ≠ 0 ∧
    polynomial_index_of_multiplicities M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 →
      (x₂ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def polynomial_level_condition (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ field_level_condition g M ∧ level_algebraic_relation_condition g M ∧
  relative_polynomial_condition_2 g M ∧ field_polynomial_bound g M ∧ rank_parameter_condition g M ∧
    ∀ P : WeightedGenerators g M, ∃ σ₀ n₂, ConjugateTorusForms P σ₀ n₂

def polynomial_degree_growth_2 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → polynomial_level_condition g M

def weighted_tuple_condition_1 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (FinitelyIndexedField.mk K τ y h).Inv_100 s w

def derivation_minor_term (T : FramedConeData g M) : (T.cone.θ ⊕ T.cone.η) ⊕ Der_100 g M → period_scalar_algebra g :=
  Sum.elim (fun l => period_fraction_map g (T.ρ (X l))) (period_scalar_of_rank_data_1 M)

def period_generator_1 (g M : ℕ) :
    Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)) ⊕ Der_100 g M → period_scalar_algebra g :=
  Sum.elim (fun o => period_algebra_map g (o.elim (algebraMap ℂ _ (residue_character_component M))
    (Sum.elim (theta_constant M) (Sum.elim (frame_index M) (rank_index_polynomial M))))) (period_scalar_of_rank_data_1 M)

structure WeightedGeneratorSizeBound (P : WeightedGenerators g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : weighted_tuple_condition_1 s (Sum.elim (fun l => period_fraction_map g (P.standard_monomial l)) (period_generator_1 g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (Der_100 g M) ℤ), q.Monic ∧ height_polynomial_bound s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.sta_100 ℤ) ∈ P.valuation_approximation_of_dedekind
  filtered_piece_le_homogeneous_image : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E)

structure FramedConeSizeBound (T : FramedConeData g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : weighted_tuple_condition_1 s (derivation_minor_term T)
  weight : ∀ y, T.cone.wt y ≤ s
  deg_101 : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  filtered_piece_le_homogeneous_image : (∀ f, Bounded_1 s (T.cone.W f)) ∧ (∀ E, Bounded_1 s (T.D E)) ∧ (∀ k, Bounded_1 s (T.ch k)) ∧ Bounded_1 s T.root
  exists_curve_derivation_bound : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ Bounded_1 s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.weighted_norm_mul_le d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ height_polynomial_bound s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ Bounded_1 s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def polynomial_growth_condition_2 : Prop := CommonModulusApproximation_1 G ∧ polynomial_jet_compatibility G ∧ ValuationRingParametrization G

def number_field_subfield_condition : Prop := ∀ g M s, polynomial_level_condition g M → g + M ≤ s → bombieri_lang_height_condition g M s → weighted_tuple_condition_1 (G s) (period_generator_1 g M)

def period_fraction_mem_generator_closure : Prop := ∀ g M, polynomial_level_condition g M → ∀ x ∈ level_function_field g M,
  period_fraction_map g x ∈ Subfield.closure (Set.range fun o => period_generator_1 g M (.inl o))

def JacobianSystem : Prop := ∀ g M s, polynomial_level_condition g M → g + M ≤ s → weighted_tuple_condition_1 s (period_generator_1 g M) →
  ∃ P : WeightedGenerators g M, WeightedGeneratorSizeBound P (G s)

def Pair : Prop := ∀ g M s (P : WeightedGenerators g M), polynomial_level_condition g M → WeightedGeneratorSizeBound P s →
  ∃ σ₀ n₂, ConjugateTorusForms P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def framed_cone_existence : Prop := ∀ g M s (P : WeightedGenerators g M), polynomial_level_condition g M → WeightedGeneratorSizeBound P s →
  ∃ T : FramedConeData g M, FramedConeSizeBound T (G s)

def polynomial_specialization_condition_14 : Prop := ∀ (E : FinitelyIndexedField) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.Inv_100 s w → E.Inv_100 s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := generated_subring_at_level N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (generated_subring_at_level N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (generated_subring_at_level N w) B'] (q m : ℕ), G s ≤ m →
    curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var 𝔞 (ν →₀ B')) (curve_open_pair_data.tensor_degree_filtration 𝔞 (ν →₀ B')) q m

def witt_homogeneous_certificate : Prop := ∀ g M s (T : FramedConeData g M), polynomial_level_condition g M → FramedConeSizeBound T s →
  ∃ (N : ℕ) (F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.reduction_of_canonical_height_hypotheses ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.degree_growth_parameter_bound ≤ G s ∧ card F.index_type ≤ s ∧ (∀ a, ∃ c, F.coord a = period_scalar_of_rank_data_1 M c) ∧
    Nonempty (T.SmoothHomogeneousFamily N F)

def affine_chart_data : Prop := ∀ g M s (T : FramedConeData g M), polynomial_level_condition g M → FramedConeSizeBound T s →
  ∃ b ≤ G s, T.cone.polynomial_degree_growth_condition g (g * matrix_size_bound_3 g - 2) b fun _ => G s

def weighted_polynomial_condition : Prop := ∀ g M s (T : FramedConeData g M) (e b p₀ : ℕ), FramedConeSizeBound T s → s ≤ p₀ →
  T.cone.polynomial_degree_growth_condition g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.LatticeThetaFunction g M ∧ 𝒞.jacobian_level_condition (2 ^ (s + matrix_size_bound_3 g)) ∧ 𝒞.polynomial_degree_growth_condition g e b fun _ => p₀

def polynomial_bound_for (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.LatticeThetaFunction g M ∧ 𝒞.jacobian_level_condition (G (g + M)) ∧
    𝒞.polynomial_degree_growth_condition g (g * matrix_size_bound_3 g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def jacobian_polynomial_family_condition : Prop := ∀ G G', Lift G G' → number_field_subfield_condition G'
def polynomial_derivation_rank_condition : Prop := period_fraction_mem_generator_closure → ∀ G G', Lift G G' → polynomial_growth_condition_2 G → JacobianSystem G'
def pair_of_lift_and_polynomial_growth : Prop := ∀ G G', Lift G G' → polynomial_growth_condition_2 G → Pair G'
def framed_cone_of_lift_and_pair : Prop := ∀ G G', Lift G G' → polynomial_growth_condition_2 G → Pair G → framed_cone_existence G'
def specialization_of_theta_locus_and_growth : Prop := ∀ G G', theta_locus_at 1 G G' → polynomial_growth_condition_2 G → polynomial_specialization_condition_14 G'
def jacobian_polynomial_relation_condition : Prop := ∀ G G', Lift G G' → polynomial_growth_condition_2 G → polynomial_specialization_condition_14 G → witt_homogeneous_certificate G'
def polynomial_equation_condition : Prop := ∀ G G', Lift G G' → polynomial_growth_condition_2 G → witt_homogeneous_certificate G → affine_chart_data G'
def polynomial_product_bound_of_jacobian_system : Prop := weighted_polynomial_condition → ∀ M₁ M₂ G G', Lift G G' → polynomial_degree_growth_2 M₁ → growth_comparison_1 M₂ G → number_field_subfield_condition G →
  JacobianSystem G → framed_cone_existence G → affine_chart_data G → polynomial_bound_for G' fun g => M₁ g * M₂ g

def degree_bound_sequence (R : ℕ → ℕ) : ℕ → ℕ := jump_1^[3] fun b => projective_image_extension_degree_bound b + ∑ j ∈ Finset.range (b + 1), R j

def uniform_polynomial_bound_7 : Prop := ∀ M₁ M₂ R, polynomial_degree_growth_2 M₁ → growth_comparison_1 M₂ R →
  polynomial_bound_specification (fun g => M₁ g * M₂ g) (fun g M => degree_bound_sequence R (g + M)) (fun g M => degree_bound_sequence R (g + M))
    (fun g M _ => 2 * degree_bound_sequence R (g + M)) ∧ (Computable R → Computable (degree_bound_sequence R))

end w_arith.AbelianHeights_1.PolynomialRelations_11
