module
public import P.IsFractionFieldImage_M05035

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial IntermediateField

structure ArithmeticSpecialization_1 (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : integral_coordinate_family_1 s
  hΘ : arithmetic_point_condition X b Θ ∧ (minpoly (integral_parameter_space s) Θ).natDegree ≤ b
  χ : integral_coordinate_family_1 s →+* ℂ
  hχ : ∀ i, χ (restrict_derivation_to_int (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → integral_coordinate_family_1 s
  hy : ∀ i, (y i : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ ∧ arithmetic_point_condition X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : integral_coordinate_family_1 s
  hζ : (ζ : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : integral_index_type s) / g₀) P = ((restrict_derivation_to_int (MvPolynomial.X j) : integral_coordinate_family_1 s) : integral_index_type s)

def degree_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → integral_coordinate_family_1 s), 2 ≤ X → n ≤ b → (∀ k, arithmetic_point_condition X b (g k)) →
    Module.finrank (extension_index_2 s) (adjoin (extension_index_2 s) (Set.range fun k => (g k : integral_index_type s))) ≤ b →
    ∃ Θ : integral_coordinate_family_1 s, arithmetic_point_condition X (G b) Θ ∧ (minpoly (integral_parameter_space s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : integral_index_type s) ∈ (extension_index_2 s)⟮(Θ : integral_index_type s)⟯

def is_field_bound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (ArithmeticSpecialization_1 X (G b) s d S.exists_embedding_tensor_retraction fun i => σ i x₀)

structure BoundedSimpleExtensionPresentation (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integral_coordinate_family_1 s) (f : Φ → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯) where
  dl : integral_parameter_space s
  δ : integral_parameter_space s
  el : Φ → Polynomial (integral_parameter_space s)
  small : projective_point_field_condition X b dl ∧ projective_point_field_condition X b δ ∧ bounded_integral_polynomial X b (minpoly (integral_parameter_space s) Θ) ∧
    ∀ φ, bounded_integral_polynomial X b (el φ) ∧ bounded_integral_polynomial X b (minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((restrict_derivation_to_int dl : integral_coordinate_family_1 s) : integral_index_type s) * (f φ : integral_index_type s) = (Polynomial.aeval Θ (el φ) : integral_coordinate_family_1 s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (extension_index_2 s)⟮(Θ : integral_index_type s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = extension_index_element _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (scale_eq_1 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (integral_parameter_space s) Θ).eval₂ (aeval T').toRingHom scale_eq_1 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom scale_eq_1) →
    IsUnit ((minpoly (integral_parameter_space s) Θ).derivative.eval₂ (aeval T').toRingHom scale_eq_1) ∧
    (∀ φ, (minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom scale_eq_1) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : integral_coordinate_family_1 s →+* ℂ, χ (restrict_derivation_to_int δ) ≠ 0 → ∀ φ,
    ((minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ))).map (χ.comp restrict_derivation_to_int)).Separable ∧
    ∀ c, ((minpoly (integral_parameter_space s) (Polynomial.aeval Θ (el φ))).map (χ.comp restrict_derivation_to_int)).IsRoot c →
      ∃ ϑ, ((minpoly (integral_parameter_space s) Θ).map (χ.comp restrict_derivation_to_int)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp restrict_derivation_to_int) ϑ

def field_extension_growth_condition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : integral_coordinate_family_1 s) (f : Φ → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → arithmetic_point_condition X b Θ → (minpoly (integral_parameter_space s) Θ).natDegree ≤ b → (∀ φ, IsFractionFieldImage X b (f φ)) →
    Nonempty (BoundedSimpleExtensionPresentation X (G b) Θ f)

def optional_coordinate {s : ℕ} {K : extension_index s} {Adj_101 : Type} (v : Adj_101 → K) (β : Fin s → Option Adj_101) (i : Fin s) : K :=
  (β i).elim (extension_index_element K i) v

def FilteredUnitFamily (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Adj_101 : Type) [Fintype Adj_101] [DecidableEq Adj_101] (Θ : integral_coordinate_family_1 s) (𝒟 : CoordinateDerivations (extension_index_2 s)⟮(Θ : integral_index_type s)⟯)
    (v : Adj_101 → (extension_index_2 s)⟮(Θ : integral_index_type s)⟯), 2 ≤ X → 0 < s → s ≤ b → arithmetic_point_condition X b Θ →
    (minpoly (integral_parameter_space s) Θ).natDegree ≤ b → (∀ a, IsFractionFieldImage X b (v a)) →
    ∃ (S : Finset (Fin s → Option Adj_101)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (optional_coordinate v β) ≠ 0 ∧ projective_point_field_condition X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (optional_coordinate v (par β)) * aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (extension_index_element _ (pos β)) (optional_coordinate v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (optional_coordinate v β))) ∧
      ∀ H : Fin s → Adj_101, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def intermediate_field_condition_65 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : TensorDensityOperator d, (b.exists_valuation_adapted_coordinates ζ x, b.exists_valuation_adapted_coordinates ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.prime_factors_at_chart ζ x g j, b.prime_factors_at_chart ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → TensorDensityOperator d, (∀ a, (((H a).exists_valuation_adapted_coordinates ζ x)⁻¹, ((H a).exists_valuation_adapted_coordinates ζ' x')⁻¹) ∈ Γ) →
      (complement_jacobian ζ x g H, complement_jacobian ζ' x' g' H) ∈ Γ

def field_extension_condition_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : TensorDensityOperator d) j, D j (b.exists_valuation_adapted_coordinates ζ x) = b.prime_factors_at_chart ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → TensorDensityOperator d, (∀ a, (H a).exists_valuation_adapted_coordinates ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * complement_jacobian ζ x (fun i j => D j (x i)) H

def tensor_density_laurent_representation_bound (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : TensorDensityOperator d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, projective_point_field_condition 2 (G d) P ∧ projective_point_field_condition 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.exists_valuation_adapted_coordinates ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def field_embedding_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def field_generation_condition_7 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def lmul_charpoly_factorization_over_embeddings : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def field_degree_condition_5 : Prop := lmul_charpoly_factorization_over_embeddings → sequence_predicate_principle prime_ideal_growth_condition

def intermediate_number_field_hypothesis : Prop :=
  lmul_charpoly_factorization_over_embeddings → intermediate_field_integrality_condition_3 → arithmetic_point_stability → integral_extension_condition_2 → integral_subfield_condition_2 → sequence_predicate_principle degree_growth_condition →
    sequence_predicate_principle is_field_bound

def field_extension_condition_18 : Prop :=
  arithmetic_point_stability → intermediate_field_integrality_condition_3 → integral_extension_condition_8 → integral_extension_condition_61 → sequence_predicate_principle integral_growth_condition

def number_field_embedding_condition_10 : Prop :=
  intermediate_field_integrality_2 → arithmetic_point_stability → integral_extension_condition_61 → intermediate_integrality_condition → sequence_predicate_principle integral_complexity_bound

def uniform_intermediate_field_condition_2 : Prop :=
  arithmetic_point_stability → intermediate_field_integrality_condition_3 → integral_extension_condition_8 → integral_extension_condition_61 → intermediate_integrality_condition → sequence_predicate_principle fraction_field_image_integral_growth_condition

def filtered_unit_family_of_integral_growth : Prop := intermediate_integrality_condition → sequence_predicate_principle fraction_field_image_integral_growth_condition → sequence_predicate_principle FilteredUnitFamily

def intermediate_field_bound_16 : Prop :=
  intermediate_field_integrality_2 → arithmetic_point_stability → intermediate_field_integrality_condition_3 → integral_extension_condition_2 → integral_subfield_condition_2 → intermediate_field_integrality_condition → integral_extension_condition_8 → integral_extension_condition_61 →
    sequence_predicate_principle integral_growth_condition → sequence_predicate_principle field_extension_growth_condition_2

def number_ring_sequence_of_integral_extensions : Prop :=
  intermediate_field_integrality_2 → arithmetic_point_stability → intermediate_field_integrality_condition_3 → integral_extension_condition_2 → integral_subfield_condition_2 → intermediate_field_integrality_condition → integral_extension_condition_8 → integral_extension_condition_61 →
    sequence_predicate_principle is_number_ring_bound

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
