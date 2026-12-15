import P.HomogeneousValuationTests_M35042
import P.GeometricReductionHypotheses_M43846
import P.EquivariantRadialContraction_M02876

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1 IntermediateField

namespace ProjectiveVarieties_1.B

def valuation_log_derivative_decomposition : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p q s : ℕ) (τ : Fin p → K)
  (z : Fin q → K) (c : Fin s → Fin q → K) (M : Fin s → Fin p → K), Over ℚ O → (∀ i, z i ≠ 0 ∧ ∀ j, c j i ∈ O) →
  (∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, c j i * (D (z i) / z i)) →
    ∃ (q' : ℕ) (u : Fin q' → K) (Ξ : Fin s → Fin q' → K), (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      ((∀ l, O.valuation (z l) = 1) → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
      ∀ (D : Derivation ℚ K K) j, ∑ a, M j a * D (τ a) = ∑ i, Ξ j i * (D (u i) / u i)

def log_derivative_expansion_with_integrality : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K) (g : Prop), Over ℚ O → AlgebraicIndependent ℚ τ →
  valuation_subring_expansion_condition ℚ O {z | g → O.valuation z = 1} τ π → ∃ (q : ℕ) (u : Fin q → K) (Ξ : Fin p → Fin q → K) (t : Fin p → Fin p → K),
    (∀ i, u i ≠ 0 ∧ u i ∈ adjoin ℚ (Set.range τ) ∧ ∀ j, Ξ j i ∈ O ∧
      (g → O.valuation (u i) = 1 ∨ O.valuation (Ξ j i) < 1)) ∧
    (∀ (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t j a * ∑ i, Ξ j i * (D (u i) / u i)) ∧
      ∀ i (I : Fin m → Fin p), tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (t ∘ I) ∈ O

def dedekind_arithmetic_condition_58 : Prop := polynomial_system_transfer_condition fun K _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ K K,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → K) (T : Finset K), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F] [CharZero F] (φ : B →+* F)
    (ev : K → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F) (a) (Λ : ℝ), (T : Set K) ⊆ B → (∀ u : B, ev u = φ u) →
    1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (tendsto_of_flat_valuation_transfer τ a) * sum_bilinear_columns_mul_transpose (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (tendsto_of_flat_valuation_transfer τ a) * sum_bilinear_columns_mul_transpose (ev ∘ π) t)) ≤ Λ ^ m ∧ (v M₀ = 1 → (∀ i, v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (tendsto_of_flat_valuation_transfer τ a) * sum_bilinear_columns_mul_transpose (ev ∘ π) t) ≤ 1))

def dedekind_number_field_condition_10 : Prop := (∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (τ : Fin p → K) (z : K), z ∈ adjoin ℚ (Set.range τ) →
    ∃ (R : MvPolynomial (Option (Fin p)) ℤ) (c : ℕ), aeval (fun o => o.elim z τ) R = 0 ∧
      aeval (fun o => o.elim z τ) (pderiv none R) ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : Option (Fin p) → F),
        aeval y R = 0 → aeval y (pderiv none R) ≠ 0 →
          Height.logHeight₁ (y none) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (y (some a)))) ∧
  ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F) (b : F), w b < 1 →
    w b * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 1

def mixed_weight_condition : Prop := polynomial_system_transfer_condition fun _ ι _ _ _ _ p _ x ψ τ _ => ∀ (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (r : ℕ), (∀ a, aeval x (w a) = aeval x u₀ * τ a) → ∃ (u : MvPolynomial ι ℚ) (c : ℝ),
    aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (M : ℕ), finrank ℚ F = r → 0 < M →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u₀) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

section Defs
variable {N : ℕ} {K J : Type} [Field K]

def polynomial_system_point_condition (G : J → is_polynomial_map N K) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  DifferentialCoordinateSystem G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def bounded_family_with_general_type_model (n d : ℕ) (G : J → is_polynomial_map N K) : Prop := polynomial_family_bounds n d 0 0 G ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x : Fin N → R), polynomial_system_point_condition G x ∧ Algebra.trdeg K R = n ∧ UniformBounds_1.GeometricReductionHypotheses K R ∧ GT.GeneralType_1 K R

def bounded_polynomial_relation_over_extension (n c : ℕ) (H : ℝ) [NumberField K] (G : J → is_polynomial_map N K) : Prop :=
  ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
    (t : Fin (n + 1) → R) (χ : is_polynomial_map (n + 1) L), finrank ℚ L ≤ c ∧ polynomial_system_point_condition (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K L) G) x ∧
    adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, Pol_100 H (χ.coeff α)

end Defs

def finite_fiber_dedekind_condition : Prop := ∀ (N d : ℕ) (K R J : Type) [Field K] [CharZero K] [Field R] [Algebra K R] [Fintype J]
  (G : J → is_polynomial_map N K) (x : Fin N → R), (∀ j, (G j).IsHomogeneous d) → polynomial_system_point_condition G x → polynomial_family_condition_at G x ∧ UniformBounds_1.extension_valuation_condition K R ∧
    (∀ (R₂ : Type) [Field R₂] [Algebra K R₂] (x₂ : Fin N → R₂), polynomial_system_point_condition G x₂ → Nonempty (R ≃ₐ[K] R₂)) ∧
    ∀ (Ω : Type) [Field Ω] (φ : K →+* Ω), (∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (j : R →+* R'), compatible_field_maps φ j) ∧
      ∀ (R' : Type) [Field R'] [Algebra Ω R'] (j : R →+* R'), UniformBounds_1.GeometricReductionHypotheses K R → compatible_field_maps φ j → polynomial_system_point_condition (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (j ∘ x) ∧
        UniformBounds_1.GeometricReductionHypotheses Ω R' ∧ (GT.GeneralType_1 Ω R' ↔ GT.GeneralType_1 K R)

def dedekind_field_condition_8 : Prop := ∀ (N n d : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (G : J → is_polynomial_map N K), polynomial_family_bounds n d 0 0 G →
  (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K (AlgebraicClosure K)) G))).IsPrime → ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
    (x : Fin N → R), polynomial_system_point_condition G x ∧ Algebra.trdeg K R = n ∧ UniformBounds_1.GeometricReductionHypotheses K R

def geometric_reduction_with_prescribed_trdeg : Prop := ∀ (N n d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → is_polynomial_map N A), (∀ j, (G j).IsHomogeneous d) → field_point_condition_3 A fun L _ φ => CharZero L →
    bounded_family_with_general_type_model n d (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) → polynomial_family_bounds n d 0 0 (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
      (x : Fin N → R), polynomial_system_point_condition (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap A E) G) x ∧ Algebra.trdeg E R = n ∧ UniformBounds_1.GeometricReductionHypotheses E R

def polynomial_map_predicate (Q : ∀ (N _n _d : ℕ) (K J ι : Type) [Field K] [CharZero K] (_ : ι → K)
    (_ : J → is_polynomial_map N (MvPolynomial ι ℚ)), Prop) : Prop := ∀ (N n d : ℕ) (K J ι : Type) [Field K] [CharZero K] [Fintype J]
  [Fintype ι] (y : ι → K) (G : J → is_polynomial_map N (MvPolynomial ι ℚ)), adjoin ℚ (Set.range y) = ⊤ →
    (∀ j, (G j).IsHomogeneous d) → Q N n d K J ι y G

abbrev exi_113 {N : ℕ} {K J ι : Type} [Field K] [CharZero K] (G : J → is_polynomial_map N (MvPolynomial ι ℚ)) (y : ι → K) : J → is_polynomial_map N K :=
  eval_eq_zero_of_aeval_eq_zero_of_indep (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom G

def ideal_norm_condition_4 : Prop := polynomial_map_predicate fun _ n d _ _ ι _ _ y G => ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧
  ∀ (F : Type) [Field F] [CharZero F] (y' : ι → F), (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) →
    aeval y' u ≠ 0 → bounded_family_with_general_type_model n d (exi_113 G y') → bounded_family_with_general_type_model n d (exi_113 G y)

def is_local_equation_pair : Prop := ∀ (n p : ℕ) (Ω R : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω),
  Algebra.trdeg Ω R = n → field_tuple_condition_2 n R τ → ∃ (t : Fin (n + 1) → R) (χ : is_polynomial_map (n + 1) (MvPolynomial (Fin p) ℚ)),
    adjoin Ω (Set.range t) = ⊤ ∧ map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ ≠ 0 ∧
      aeval t (map (aeval τ : _ →ₐ[ℚ] Ω).toRingHom χ) = 0

def prime_ideal_condition_1 : Prop := ∀ (N n d : ℕ) (Ω R J : Type) [Field Ω] [IsAlgClosed Ω] [Field R] [Algebra Ω R] [Fintype J]
  (G : J → is_polynomial_map N Ω) (x : Fin N → R) (t : Fin (n + 1) → R) (χ : is_polynomial_map (n + 1) Ω), (∀ j, (G j).IsHomogeneous d) → polynomial_system_point_condition G x →
  adjoin Ω (Set.range t) = ⊤ → aeval t χ = 0 → ∃ T : Set Ω, T.Finite ∧ ∀ (A : Subring Ω) (G₀ : J → is_polynomial_map N A)
    (χ₀ : is_polynomial_map (n + 1) A) (L R' : Type) [Field L] [Field R'] [Algebra L R'] (ψ : A →+* L) (x' : Fin N → R'), T ⊆ A →
    eval_eq_zero_of_aeval_eq_zero_of_indep A.subtype G₀ = G → map A.subtype χ₀ = χ → polynomial_system_point_condition (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G₀) x' →
      ∃ t' : Fin (n + 1) → R', adjoin L (Set.range t') = ⊤ ∧ aeval t' (map ψ χ₀) = 0

def polynomial_height_control_under_specialization : Prop := polynomial_map_predicate fun N n d K _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → K) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure K) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → polynomial_system_point_condition (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K (AlgebraicClosure K)) (exi_113 G y)) x →
  Algebra.trdeg (AlgebraicClosure K) R' = n → field_tuple_condition_2 n R' (algebraMap K (AlgebraicClosure K) ∘ τ) →
  ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ r, ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y' : ι → F) (H : ℝ),
    finrank ℚ F = r → 1 ≤ H → (∀ P : MvPolynomial ι ℚ, aeval y P = 0 → aeval y' P = 0) → aeval y' (u * u₀) ≠ 0 →
    (∀ a, Pol_100 H (aeval y' (w a) / aeval y' u₀)) → bounded_family_with_general_type_model n d (exi_113 G y') → bounded_polynomial_relation_over_extension n c (c * H ^ c) (exi_113 G y')

def polynomial_bound_in_terms_of_discriminant : Prop := ∀ N n d q r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (M : ℕ) (G : Fin q → is_polynomial_map N K), 0 < M → bounded_family_with_general_type_model n d G → (E.uniform_polynomial_criterion M fun O => polynomial_family_valuation_bound_1 (N - (n + 1)) O G) →
    bounded_polynomial_relation_over_extension n c (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) G

def arithmetic_divisor_condition_1 : Prop := ∀ N d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ I : Ideal (is_polynomial_map N K), ∃ (t : ℕ) (G : Fin c → is_polynomial_map N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ E.uniform_polynomial_criterion t fun O =>
    ∃ G₀ : Fin c → is_polynomial_map N O, eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G₀ = G ∧
      ∀ f, f ∈ Submodule.span O (Set.range G₀) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous d

def global_arithmetic_condition_2 : Prop := ∀ N n d r : ℕ, ∃ c D : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (is_polynomial_map N K)), BirationalCase_1.PointTransferHypotheses n d S I →
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin c → is_polynomial_map N K), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧
      exists_nsmul_mem_lattice_span (gen G) = move g I ∧ bounded_family_with_general_type_model n D G ∧
        E.uniform_polynomial_criterion (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => polynomial_family_valuation_bound_1 (N - (n + 1)) O G

end ProjectiveVarieties_1.B
