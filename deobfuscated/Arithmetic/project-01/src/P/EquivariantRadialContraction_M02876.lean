import P.BoundedFiltration_M59368
import P.InseparableResidueComparison_M45289

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.ShafarevichVarieties_2

namespace ProjectiveVarieties_1.W

def EquivariantRadialContraction : Prop := ∀ (N n : ℕ) (A : Type) [CommRing A] (I : Ideal (is_polynomial_map N A)),
  (∀ d a b, IntegralProjectiveFamily n d a b I → FiberwisePrimePresentation n I ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∀ D, d ≤ D → IntegralProjectiveFamily n D a b I) ∧ (FiberwisePrimePresentation n I → (∀ g : GL (Fin N) A, FiberwisePrimePresentation n (move g I)) ∧
      (∀ (B : Type) [CommRing B] (ψ : A →+* B), FiberwisePrimePresentation n (I.map (map ψ))) ∧ (Nontrivial A → n + 1 ≤ N))

def exists_bounded_annihilator_of_affine_eval : Prop := val_166 fun σ D => ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
  (G : Fin c → is_polynomial_map c F) (x : Fin c → L) (t : is_polynomial_map c F), (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) →
  aeval x (row_100 G id id) ≠ 0 → t.totalDegree ≤ 1 →
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0

def is_search_approximation : Prop := ∀ (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (is_polynomial_map N O)) (t : Fin N → O)
  (x : Fin N → ResidueField O) (χ : Polynomial (IntermediateField.adjoin K (ξ '' (Set.range κ)ᶜ))),
  (∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0) → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ ξ '' (Set.range κ)ᶜ)) (ξ i)) → χ ≠ 0 → χ.natDegree ≤ D →
  Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0 →
  (∀ (k : Type) [Field k] (φ : ResidueField O →+* k) (z : Fin N → k), (∀ f ∈ I, eval₂ (φ.comp (residue O)) z f = 0) →
    (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (residue O (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) →
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ (residue O) x g ≠ 0) → eval₂ (residue O) x f ≠ 0) ∧
      ∀ G : Fin c → is_polynomial_map N O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ (residue O) x g = 0) →
        eval₂ (residue O) x (row_100 G id κ) ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * residue O (t (κ j))

def valued_extension_bound : Prop := ∀ (N n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (is_polynomial_map N k))
  (w : Fin (n + 1) → Fin N → k), FiberwisePrimePresentation n I → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → LinearIndependent k w →
  ∃ (g : GL (Fin N) k) (κ : Fin (N - (n + 1)) → Fin N), κ.Injective ∧
    (∀ (K : Type) [Field K] (φ : k →+* K) x, power_series_evaluation_condition (move g I) φ x → ∃ i ∉ Set.range κ, x i ≠ 0) ∧
      ∀ v : Fin N → k, g.val.mulVec v ∈ Submodule.span k (Set.range w) → (∀ i ∉ Set.range κ, v i = 0) → v = 0

def GradedWittAction : Prop := ∀ (N : ℕ) (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] (ι : A →+* B) (I : Ideal (is_polynomial_map N A))
  (S : Set (Fin N)) (ξ : Fin N → B), (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → (∀ f ∈ I, eval₂ ι ξ f = 0) →
  (∀ (k : Type) [Field k] (φ : ResidueField A →+* k) x, power_series_evaluation_condition I (φ.comp (residue A)) x → ∃ i ∈ S, x i ≠ 0) →
    ∀ i, IsIntegral (Subring.closure (Set.range ι ∪ ξ '' S)) (ξ i)

def indexed_ideal_predicate_condition (Q : ∀ (h_arg_13812 N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (is_polynomial_map N O)), Prop) : Prop :=
  val_166 fun σ D => σ ≤ D ∧ ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (is_polynomial_map N K)),
    N + d ≤ σ → IntegralProjectiveFamily n d a b I → FiberwisePrimePresentation n (I.comap (map O.subtype)) → Q D N n K O (I.comap (map O.subtype))

def valuation_lift_condition_4 : Prop := indexed_ideal_predicate_condition fun D N n K _ O J => IsAlgClosed K → ∀ x : Fin N → ResidueField O, x ≠ 0 →
  (∀ f ∈ J, f.IsHomogeneous D → eval₂ (residue O) x f = 0) → power_series_evaluation_condition J (residue O) x ∧ ∃ (G : Fin (N - (n + 1)) → is_polynomial_map N O)
    (κ : _), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (row_100 G id κ) ≠ 0

def valuation_restriction_condition_56 : Prop := indexed_ideal_predicate_condition fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → is_polynomial_map N O), IsDiscreteValuationRing O →
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) →
    polynomial_map_family_condition (N - (n + 1)) G ∧ ∀ (k : Type) [Field k] (φ : O →+* k) x, power_series_evaluation_condition (gen G) φ x → power_series_evaluation_condition J φ x

def radial_contraction_valued_subfield_condition : Prop := ∀ (N c : ℕ) (A k : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
  (φ : A →+* k) (G : Fin c → is_polynomial_map N A) (κ : Fin c → Fin N) (x : Fin N → k), (∀ j, eval₂ φ x (G j) = 0) →
  eval₂ φ x (row_100 G id κ) ≠ 0 → ∃ P : Ideal (is_polynomial_map N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
    ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen G

def bounded_valuation_ideal_condition (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (is_polynomial_map N O)), Prop) :
    Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (is_polynomial_map N K)),
  IsDiscreteValuationRing O → IntegralProjectiveFamily n d a b I → FiberwisePrimePresentation n (I.comap (map O.subtype)) →
    Q N n d a b K O (I.comap (map O.subtype))

def CutOutInWeight_1 : Prop := bounded_valuation_ideal_condition fun N n _ _ _ _ _ O J => ∀ (q : ℕ) (G : Fin q → is_polynomial_map N O), (∀ j, G j ∈ J) →
  polynomial_map_family_condition (N - (n + 1)) G → (∀ (k : Type) [Field k] (φ : O →+* k) x, power_series_evaluation_condition (gen G) φ x → power_series_evaluation_condition J φ x) →
    polynomial_map_family_bound (N - (n + 1)) G ∧ exists_nsmul_mem_lattice_span (gen G) = J

def Order : Prop := bounded_valuation_ideal_condition fun N _ _ _ _ _ _ O J => ∀ π : O, Irreducible π → J.IsPrime ∧ Flat J ∧
  (exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π}) ∧ ∀ (f : is_polynomial_map N O) (m : ℕ), f ∉ J →
    f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : is_polynomial_map N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ exists_nsmul_mem_lattice_span (J ⊔ Ideal.span {C π}) ∧
      X l ^ e * f - C π ^ k * f₀ ∈ J

def valuation_extension_bound : Prop := bounded_valuation_ideal_condition fun N n d a b _ _ O J => ∀ (q : ℕ) (G : Fin q → is_polynomial_map N O),
  (∀ j, (G j).IsHomogeneous d) → n + 1 ≤ N → polynomial_map_family_bound (N - (n + 1)) G → exists_nsmul_mem_lattice_span (gen G) = J → ∃ e γ, ExponentialIntegrabilityBounds n a b e J γ

def valuation_subfield_condition : Prop := val_166 fun σ D => ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (is_polynomial_map N K)), N + d ≤ σ →
  IntegralProjectiveFamily n d a b I → IntegralProjectiveFamily n D a b I ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → exists_move_with_fiberwise_prime_comap n O I →
    GoodReduction_1 n D a b O I

def GeometricAuxiliaryHypotheses : Prop := (EffectiveCase_1.Torsion_1 → ShafarevichVarieties_2.Torsion_1) ∧ (EffectiveCase_1.intermediate_field_valuation_extension_1 → ShafarevichVarieties_2.intermediate_field_valuation_extension_1)

structure EffectiveReductionBounds : Prop where
  exists_bihomogeneous_coordinates : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → EquivariantRadialContraction
  degBound : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → exists_bounded_annihilator_of_affine_eval
  valuation_polynomial_spec : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → is_search_approximation
  position : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → homogeneous_linear_nonvanishing_condition → valued_extension_bound
  eventually_filtration_succ_eq : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → GradedWittAction
  field_condition_of_witt_action : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → EquivariantRadialContraction → exists_bounded_annihilator_of_affine_eval → is_search_approximation → valued_extension_bound → GradedWittAction → valuation_lift_condition_4
  valuation_submodule_of_reduction : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → EquivariantRadialContraction → valuation_lift_condition_4 → valuation_restriction_condition_56
  ideal_condition_of_reduction : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → radial_contraction_valued_subfield_condition
  cut : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → EquivariantRadialContraction → radial_contraction_valued_subfield_condition → CutOutInWeight_1
  order : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → Order
  generator : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → exists_unit_derivation_minor_1 → Order → valuation_extension_bound
  ideal_condition_of_weight_cut : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → EquivariantRadialContraction → valuation_restriction_condition_56 → CutOutInWeight_1 → valuation_extension_bound → valuation_subfield_condition
  independence_bounds_of_model_lifting_jump : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → number_field_ideal_hypothesis_1 → valuation_subfield_condition → GeometricAuxiliaryHypotheses

theorem arithmetic_growth_of_auxiliary_bounds (o : ReductionAndAtlasHypotheses) (e : primrec_computable_arithmetic_closure) (q : EffectiveReductionBounds) (h_loc_5408 : homogeneous_linear_nonvanishing_condition) (h_loc_21251 : exists_unit_derivation_minor_1)
    (h_loc_4120 : number_field_ideal_hypothesis_1) : GeometricAuxiliaryHypotheses :=
  have h_loc_2020 := q.exists_bihomogeneous_coordinates o e
  have h_loc_9353 := q.degBound o e
  have h_loc_17161 := q.valuation_polynomial_spec o e
  have h_loc_1174 := q.position o e h_loc_5408
  have h_loc_14713 := q.eventually_filtration_succ_eq o e
  have h_loc_24789 := q.field_condition_of_witt_action o e h_loc_2020 h_loc_9353 h_loc_17161 h_loc_1174 h_loc_14713
  have h_loc_9672 := q.valuation_submodule_of_reduction o e h_loc_2020 h_loc_24789
  have h_loc_20063 := q.ideal_condition_of_reduction o e
  have h_loc_2340 := q.cut o e h_loc_2020 h_loc_20063
  have h_loc_14840 := q.order o e
  have h_loc_17940 := q.generator o e h_loc_21251 h_loc_14840
  have h_loc_7278 := q.ideal_condition_of_weight_cut o e h_loc_2020 h_loc_9672 h_loc_2340 h_loc_17940
  have h_loc_13955 := q.independence_bounds_of_model_lifting_jump o e h_loc_4120 h_loc_7278
  h_loc_13955

end ProjectiveVarieties_1.W
