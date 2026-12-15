import P.InvariantSiegelFamily_M72022
import P.BoundedSpecialization_M77219
set_option autoImplicit false

namespace ValuedFieldExtensions_3.S
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal Matrix
noncomputable section
structure Inv_100 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (OrthogonalTripotentDecomposition M Ω)
  hom : Hom I
  exists_iterate_stable_prime_subset : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (OrthogonalTripotentDecomposition M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → OrthogonalTripotentDecomposition M Ω
  induced_element_map : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  cont_diff_and_polynomial_of_linear_generators : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ eval_eq_zero_of_mapped_theta_vanishing Ω x → sup_coordinate_valuation O (cont_diff_at_complex_linear_apply F x) = sup_coordinate_valuation O x ^ δ
def affine_relation_valuation_condition : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : Inv_100 ℚ Ω), ∃ (A : SplitLieQuotient Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SeparatingLiftFamily ℚ D y → compatible_level_coordinates Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      EquivariantDomainMap D (η * (C.map (algebraMap Ω L) *ᵥ exists_ring_model_of_product_independence (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, sup_coordinate_valuation O ((cont_diff_at_complex_linear_apply Φ.F)^[ν] (x i)) ^ w a

structure FermionicVacuumRelations (d : ℕ) (σ : RationalUltrascale) extends ValuedFieldExtensions_3.FermionicVacuumRelations σ where
  K : σ.I → translated_modular_norm
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : RationalUltrascale} {d : ℕ}
def ArithmeticProjectorData (K : σ.I → translated_modular_norm) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def FermionicVacuumRelations.projections_preserve_neg_eigenspace (D : FermionicVacuumRelations d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x ∧ (∀ j, ArithmeticProjectorData D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, affineHeight_1 ((cont_diff_at_complex_linear_apply (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def FermionicVacuumRelations.P (D : FermionicVacuumRelations d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.projections_preserve_neg_eigenspace c
structure ModularDivisibilityData (d : ℕ) (σ : RationalUltrascale) extends toS : FermionicVacuumRelations d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (OrthogonalTripotentDecomposition M σ.Q ⧸ I) = (κ + 1 : ℕ)
  trace_span_of_paired_scalars : ∀ x ∈ toS.P, ∃ c : σ.Q, c • cont_diff_at_complex_linear_apply F x ∈ toS.P
  dense : ∀ (G : OrthogonalTripotentDecomposition M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.projections_preserve_neg_eigenspace 1, eval x G ≠ 0
def ModularDivisibilityData.modular_divisibility_data_condition (D : ModularDivisibilityData d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  eval_eq_zero_of_mapped_theta_vanishing σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ sup_coordinate_valuation O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure PairedRepresentationBounds (d : ℕ) (σ : RationalUltrascale) extends ModularDivisibilityData d σ where
  tendsto_of_completion_fixed : toModularDivisibilityData.modular_divisibility_data_condition
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.uniform_bound_of_projective_generators ω = 0
  one : σ.recursive_weight_bound y.uncurry = 1
  transfer_definable_iff_from_distinguished_model : HasBoundedRelationComplexity (adjoin ℚ (Set.range y.uncurry)) I F
abbrev PairedRepresentationBounds.E (D : PairedRepresentationBounds d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev PairedRepresentationBounds.J (D : PairedRepresentationBounds d σ) : Ideal (OrthogonalTripotentDecomposition D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def ModularDivisibilityData.modular_divisibility_data_condition_1 (D : ModularDivisibilityData d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def valuation_reduction_principle : Prop := ¬ projective_point_field_condition → ∃ σ, ∃ D : ModularDivisibilityData 1 σ, D.modular_divisibility_data_condition_1
def matrix_descent_1 : Prop := ∀ σ (D : ModularDivisibilityData 1 σ), D.modular_divisibility_data_condition_1 → ∃ D : ModularDivisibilityData 1 σ, D.modular_divisibility_data_condition_1 ∧ D.modular_divisibility_data_condition
def dehomogenization_coeff_spec_1 : Prop := ∀ σ (D : ModularDivisibilityData 1 σ), D.modular_divisibility_data_condition_1 → D.modular_divisibility_data_condition → ∃ σ', Nonempty (PairedRepresentationBounds 1 σ')
def valuation_chart_condition : Prop := ¬ Lang_1 → ∃ d σ, Nonempty (PairedRepresentationBounds d σ)
def number_field_extension_of_theta_elimination : Prop := projective_point_field_condition → BoundedSpecialization
def has_bounded_valuation_representation : Prop := ∀ d σ (D : PairedRepresentationBounds d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.recursive_weight_bound x ≤ C
def extension_submodule_1 (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : RationalUltrascale) (K : σ.I → translated_modular_norm) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, ArithmeticProjectorData K a ∧ σ.recursive_weight_bound ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), SeparatingLiftFamily ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, eval_coordinate_pair D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.valuation_family_bound (fun u : U => e (eval_coordinate_pair D u.1)) (fun u i => e (u.1 i)) (c * H)
def finite_place_chordal_distance_properties (d : ℕ) : Prop := ∀ σ (D : PairedRepresentationBounds d σ), ∃ (A : SplitLieQuotient D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → compatible_level_coordinates D.J D.κ x → σ.recursive_weight_bound (C *ᵥ exists_ring_model_of_product_independence (A.P a) x) ≤ C₀
def CompatibleRealComplexCoordinates (d : ℕ) : Prop := ∀ σ (D : PairedRepresentationBounds d σ), ∃ (A : SplitLieQuotient D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : OrthogonalTripotentDecomposition D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, cont_diff_at_complex_linear_apply D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.recursive_weight_bound (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def chordal_properties_of_symplectic_action : Prop := has_bounded_valuation_representation → (extension_submodule_1 1 → ValuedFieldExtensions_3.affine_relation_valuation_condition → finite_place_chordal_distance_properties 1) ∧ ∀ d, extension_submodule_1 d → affine_relation_valuation_condition → finite_place_chordal_distance_properties d
def real_complex_compatibility_of_chordal_data : Prop := ∀ d, finite_place_chordal_distance_properties d → CompatibleRealComplexCoordinates d
def number_field_polynomial_height_condition_6 : Prop := has_bounded_valuation_representation → ∀ d, CompatibleRealComplexCoordinates d → ∀ σ, IsEmpty (PairedRepresentationBounds d σ)

theorem matrix_coordinate_transfer (red : valuation_reduction_principle) (isi_100 : matrix_descent_1) (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (hb : has_bounded_valuation_representation) (subspace_discrepancy : extension_submodule_1 1) (valued_matrix_criterion_1 : ValuedFieldExtensions_3.affine_relation_valuation_condition) (projection_eq_of_bracket_eq_zero : chordal_properties_of_symplectic_action) (cr : real_complex_compatibility_of_chordal_data) (en : number_field_polynomial_height_condition_6) : projective_point_field_condition :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := isi_100 σ D t
    obtain ⟨σ, ⟨G⟩⟩ := exists_homogeneous_of_bounded_polynomial σ D t c
    exact (en hb 1 (cr 1 ((projection_eq_of_bracket_eq_zero hb).1 subspace_discrepancy valued_matrix_criterion_1)) σ).false G
theorem lang_of_valuation_and_height (red : valuation_chart_condition) (hb : has_bounded_valuation_representation) (subspace_discrepancy : ∀ d, extension_submodule_1 d) (valued_matrix_criterion_1 : affine_relation_valuation_condition) (projection_eq_of_bracket_eq_zero : chordal_properties_of_symplectic_action) (cr : real_complex_compatibility_of_chordal_data) (en : number_field_polynomial_height_condition_6) : Lang_1 := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((projection_eq_of_bracket_eq_zero hb).2 d (subspace_discrepancy d) valued_matrix_criterion_1)) σ).false G

end
end ValuedFieldExtensions_3.S
