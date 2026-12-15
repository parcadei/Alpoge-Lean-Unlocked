import P.Uniform_M80963
import P.EtaleSolution_M34931
import P.InertiaActionOfFiniteOrder_M82492
set_option autoImplicit false

namespace ValuedFieldExtensions_3
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal Matrix
noncomputable section
abbrev OrthogonalTripotentDecomposition (M : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (M + 1)) R
def cont_diff_at_complex_linear_apply {M : ℕ} {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (F : Fin (M + 1) → OrthogonalTripotentDecomposition M R) (x : Fin (M + 1) → L) :
    Fin (M + 1) → L := fun j => aeval x (F j)

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
def is_adapted_valuation_tuple (O : ValuationSubring L) (u : Fin (n + 1) → L) : Prop := Over k O ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
  ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1
structure SeparatingLiftFamily (D : Fin n → Derivation k L L) (y : Fin n → L) : Prop where
  tb : IsTranscendenceBasis k y
  dual : ∀ a b, D a (y b) = if a = b then 1 else 0
variable {k}
def EquivariantDomainMap (D : Fin (n + 1) → Derivation k L L) (g : L) (A : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∀ O u, is_adapted_valuation_tuple k O u → O.valuation g ^ A < O.valuation (eval_coordinate_pair D u) ^ A * w O
end
def tagged_matrix_family_condition (P : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ), (Fin (n + 1) → Derivation k L L) → (Fin (n + 1) → L) → Prop) :
    Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] n D y, SeparatingLiftFamily k D y → P k L n D y
def valuation_extension_condition_16 : Prop := tagged_matrix_family_condition fun k L _ _ _ n D y => ∀ (g : L) (A l : ℕ) (s : Fin l → L), 0 < A → EquivariantDomainMap D g A (sup_coordinate_valuation · s) →
  ∀ O : ValuationSubring L, Over k O → O ≠ ⊤ → ∃ z : Fin (n + 1) → L,
    (∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) ∧ O.valuation (g * ∏ j, z j) ^ A < sup_coordinate_valuation O s
def signed_level_compact_cover_criterion : Prop := tagged_matrix_family_condition fun k L _ _ _ n D y => ∀ (E : IntermediateField k L) (A r l l' l'' : ℕ) (g : Fin r → L) (s : Fin l → L)
  (s' : Fin l' → L) (b : Fin l'' → L), (∀ i, y i ∈ E) → (∀ i, g i ∈ E) → (∀ i, s i ∈ E) → (∀ i, s' i ∈ E) → (∀ i, b i ∈ E) → 0 < A →
  s ≠ 0 → (∀ i, EquivariantDomainMap D (g i) A (sup_coordinate_valuation · s)) → (∀ O : ValuationSubring L, Over k O → (∀ i, b i ∈ O) → sup_coordinate_valuation O s = sup_coordinate_valuation O s' ^ A) →
  ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, eval_coordinate_pair D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, Over k O → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧
      sup_coordinate_valuation O g ^ A ≤ O.valuation (eval_coordinate_pair D u) ^ A * (sup_coordinate_valuation O s * max 1 (sup_coordinate_valuation O b) ^ A)

structure Inv_100 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  reg : ∀ a : Ω, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k Ω)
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
structure SplitLieQuotient {M : ℕ} {Ω : Type} [Field Ω] (I : Ideal (OrthogonalTripotentDecomposition M Ω)) where
  e : ℕ
  r : Fin 2 → ℕ
  P : ∀ a, Fin (r a) → OrthogonalTripotentDecomposition M Ω
  hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a)
  ind : ∀ a, LinearIndependent Ω fun j => Ideal.Quotient.mk I (P a j)
  mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk I (P 1 j)) =
    Submodule.span Ω (Set.range fun p : Fin (M + 1) × Fin (r 0) => Ideal.Quotient.mk I (X p.1 * P 0 p.2))
  ne : 0 < r 0
def exists_ring_model_of_product_independence {M m r : ℕ} {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : Fin r → OrthogonalTripotentDecomposition M Ω) (x : Fin m → Fin (M + 1) → L)
    (J : Fin m → Fin r) : L := ∏ i, aeval (x i) (P (J i))
def compatible_level_coordinates {M : ℕ} {Ω L ι : Type} [Field Ω] [Field L] [Algebra Ω L] (I : Ideal (OrthogonalTripotentDecomposition M Ω)) (κ : ℕ) (x : ι → Fin (M + 1) → L) : Prop :=
  (∀ i, I ≤ eval_eq_zero_of_mapped_theta_vanishing Ω (x i) ∧ ∃ j, x i j = 1) ∧ ∀ s : Finset ι, trdeg_of_independent_coordinate_polynomials Ω {a | ∃ i ∈ s, ∃ j, a = x i j} = (s.card * κ : ℕ)
def affine_relation_valuation_condition : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : Inv_100 ℚ Ω), ∃ (A : SplitLieQuotient Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SeparatingLiftFamily ℚ D y → compatible_level_coordinates Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      EquivariantDomainMap D (η * (C.map (algebraMap Ω L) *ᵥ exists_ring_model_of_product_independence (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, sup_coordinate_valuation O ((cont_diff_at_complex_linear_apply Φ.F)^[ν] (x i)) ^ w a

instance (σ : RationalUltrascale) : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap base_field σ.Q).injective
structure FermionicVacuumRelations (σ : RationalUltrascale) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → OrthogonalTripotentDecomposition M base_field
  homogeneous_entries : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → OrthogonalTripotentDecomposition M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (OrthogonalTripotentDecomposition M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x → cont_diff_at_complex_linear_apply F x = 0 → x = 0
variable {σ : RationalUltrascale}
def ArithmeticProjectorData (a : σ.Q) : Prop := ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep a i = q
def FermionicVacuumRelations.P (D : FermionicVacuumRelations σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q x ∧ (∀ j, ArithmeticProjectorData (x j)) ∧
  ∀ᶠ i in σ.U, ∃ (m n : ℕ) (c : base_field), m < n ∧ (cont_diff_at_complex_linear_apply (D.f i))^[n] (fun j => σ.rep (x j) i) = c • (cont_diff_at_complex_linear_apply (D.f i))^[m] (fun j => σ.rep (x j) i)}
structure ModularDivisibilityData (σ : RationalUltrascale) extends FermionicVacuumRelations σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (OrthogonalTripotentDecomposition M σ.Q ⧸ I) = (κ + 1 : ℕ)
  trace_span_of_paired_scalars : ∀ x ∈ toFermionicVacuumRelations.P, ∃ c : σ.Q, c • cont_diff_at_complex_linear_apply F x ∈ toFermionicVacuumRelations.P
  dense : ∀ (G : OrthogonalTripotentDecomposition M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toFermionicVacuumRelations.P, eval x G ≠ 0
def ModularDivisibilityData.modular_divisibility_data_condition (D : ModularDivisibilityData σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  eval_eq_zero_of_mapped_theta_vanishing σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ sup_coordinate_valuation O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
def HasBoundedRelationComplexity {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] (E : IntermediateField k Q) (I : Ideal (OrthogonalTripotentDecomposition M Q)) (F : Fin (M + 1) → OrthogonalTripotentDecomposition M Q) :
    Prop := (∀ j α, (F j).coeff α ∈ E) ∧ (I.comap (MvPolynomial.map (algebraMap E Q))).map (MvPolynomial.map (algebraMap E Q)) = I
structure PairedRepresentationBounds (σ : RationalUltrascale) extends ModularDivisibilityData σ where
  tendsto_of_completion_fixed : toModularDivisibilityData.modular_divisibility_data_condition
  frame : 1 ∈ toFermionicVacuumRelations.P ∧ ∀ j, Pi.single j 1 ∈ toFermionicVacuumRelations.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toFermionicVacuumRelations.P ∧ y i 0 = 1
  one : σ.recursive_weight_bound y.uncurry = 1
  transfer_definable_iff_from_distinguished_model : HasBoundedRelationComplexity (adjoin ℚ (Set.range y.uncurry)) I F
abbrev PairedRepresentationBounds.E (D : PairedRepresentationBounds σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev PairedRepresentationBounds.J (D : PairedRepresentationBounds σ) : Ideal (OrthogonalTripotentDecomposition D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def valuation_reduction_principle : Prop := ¬ Uniform_1 → ∃ σ, Nonempty (ModularDivisibilityData σ)
def matrix_descent_1 : Prop := ∀ σ, ModularDivisibilityData σ → ∃ D : ModularDivisibilityData σ, D.modular_divisibility_data_condition
def stabilizer_index_and_conjugate_bounds : Prop := ∀ σ (D : FermionicVacuumRelations σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → ArithmeticProjectorData c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, HasBoundedRelationComplexity E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → OrthogonalTripotentDecomposition D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def paired_representation_bounds_empty : Prop := ∀ (σ : RationalUltrascale) (T : Type) (c : ℕ → σ.I → T → Prop), (∀ n, ∀ᶠ i in σ.U, ∃ t, ∀ m ≤ n, c m i t) →
  ∃ t : σ.I → T, ∀ n, ∀ᶠ i in σ.U, c n i (t i)
def admissible_growth : Prop := ∀ (k Q : Type) [Field k] [Field Q] [IsAlgClosed Q] [Algebra k Q] (E : IntermediateField k Q) M δ (I : Ideal (OrthogonalTripotentDecomposition M Q))
  (F : Fin (M + 1) → OrthogonalTripotentDecomposition M Q) (Y : Set (Fin (M + 1) → Q)), I.IsPrime → Hom I → (∀ j, (F j).IsHomogeneous δ) →
  (∀ x : Fin (M + 1) → Q, I ≤ eval_eq_zero_of_mapped_theta_vanishing Q x → cont_diff_at_complex_linear_apply F x = 0 → x = 0) → (∀ (G : OrthogonalTripotentDecomposition M Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0) →
  (∀ x ∈ Y, I ≤ eval_eq_zero_of_mapped_theta_vanishing Q x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * cont_diff_at_complex_linear_apply F x j ∈ E) →
  ∃ (c : Q) (F' : Fin (M + 1) → OrthogonalTripotentDecomposition M Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧ HasBoundedRelationComplexity E I F'
def dehomogenization_coeff_spec_1 : Prop := ∀ σ (D : ModularDivisibilityData σ), D.modular_divisibility_data_condition → ∃ σ', Nonempty (PairedRepresentationBounds σ')
def has_bounded_valuation_representation : Prop := ∀ σ (D : PairedRepresentationBounds σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.recursive_weight_bound x ≤ C
def extension_submodule_1 : Prop := ∀ (σ : RationalUltrascale) (T : Set σ.Q), (∀ a ∈ T, ArithmeticProjectorData a ∧ σ.recursive_weight_bound ![1, a] ≠ ⊤) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
  (e : L →+* σ.Q) n (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), SeparatingLiftFamily ℚ D y → (∀ i, e (y i) ∈ T) →
  (∀ u ∈ U, eval_coordinate_pair D u ≠ 0 ∧ ∀ i, e (u i) ∈ T) → σ.valuation_family_bound (fun u : U => e (eval_coordinate_pair D u.1)) (fun u i => e (u.1 i)) 0
def finite_place_chordal_distance_properties : Prop := ∀ σ (D : PairedRepresentationBounds σ), ∃ (A : SplitLieQuotient D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → compatible_level_coordinates D.J D.κ x → σ.recursive_weight_bound (C *ᵥ exists_ring_model_of_product_independence (A.P a) x) ≤ C₀
def chordal_properties_of_symplectic_action : Prop := stabilizer_index_and_conjugate_bounds → has_bounded_valuation_representation → extension_submodule_1 → signed_level_compact_cover_criterion → affine_relation_valuation_condition → finite_place_chordal_distance_properties
def modular_matrix_condition_4 : Prop := ∀ (σ : RationalUltrascale) (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) σ.Q) (w : Fin m → Fin 2 × Fin r → Fin r → σ.Q)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ≥0∞), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  (∀ i : Fin m → Fin 2 × Fin r, σ.recursive_weight_bound (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, σ.recursive_weight_bound ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * Θ
def CompatibleRealComplexCoordinates : Prop := ∀ σ (D : PairedRepresentationBounds σ), ∃ (A : SplitLieQuotient D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : OrthogonalTripotentDecomposition D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, cont_diff_at_complex_linear_apply D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.recursive_weight_bound (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def real_complex_compatibility_of_chordal_data : Prop := stabilizer_index_and_conjugate_bounds → paired_representation_bounds_empty → modular_matrix_condition_4 → finite_place_chordal_distance_properties → CompatibleRealComplexCoordinates
def number_field_polynomial_height_condition_6 : Prop := stabilizer_index_and_conjugate_bounds → admissible_growth → has_bounded_valuation_representation → CompatibleRealComplexCoordinates → ∀ σ, IsEmpty (PairedRepresentationBounds σ)

theorem valuation_descent_of_reduction (red : valuation_reduction_principle) (isi_100 : matrix_descent_1) (iterated_ratio_analytic_criterion : stabilizer_index_and_conjugate_bounds) (sat : paired_representation_bounds_empty) (transfer_definable_iff_from_distinguished_model : admissible_growth) (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (hb : has_bounded_valuation_representation) (subspace_discrepancy : extension_submodule_1) (loc : signed_level_compact_cover_criterion) (valued_matrix_criterion_1 : affine_relation_valuation_condition)
    (projection_eq_of_bracket_eq_zero : chordal_properties_of_symplectic_action) (det : modular_matrix_condition_4) (cr : real_complex_compatibility_of_chordal_data) (en : number_field_polynomial_height_condition_6) : Uniform_1 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := isi_100 σ D
  obtain ⟨σ, ⟨G⟩⟩ := exists_homogeneous_of_bounded_polynomial σ D c
  exact (en iterated_ratio_analytic_criterion transfer_definable_iff_from_distinguished_model hb (cr iterated_ratio_analytic_criterion sat det (projection_eq_of_bracket_eq_zero iterated_ratio_analytic_criterion hb subspace_discrepancy loc valued_matrix_criterion_1)) σ).false G

end
end ValuedFieldExtensions_3
