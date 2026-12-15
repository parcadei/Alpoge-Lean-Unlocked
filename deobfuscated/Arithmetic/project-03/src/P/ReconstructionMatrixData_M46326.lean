module
public import P.NumberFieldCoordinateConditions_M32088
public import P.LocalizationRelationOfWeightedSumEqZer_M25304
public import P.HomogeneousReductionMaps_M34499

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial valuation_level_condition Matrix w_arith.number_field_valuation_condition_1

structure invariant_pair_family (B E Θ : Type) (g : ℕ) where
  t : Θ → B
  D : (Fin g → E) → B
  R : Θ → E → E → Θ → B

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : SmoothHomogeneousPresentation k}

structure PrescribedDeterminantFamily {T : Type} [CommRing T] [Algebra k T] (M : ProjectiveImageCriterion 𝒮 T) (Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim) where
  η : E → Fin 𝒮.dim → M.polynomial_ring_eq
  det_eq : ∀ I, (Matrix.of fun i => η (I i)).det = algebraMap _ _ (Λ.D I)
  ℓ : Fin 𝒮.dim → 𝒮.AnalyticLocalSection → M.Lift
  sub_mem : ∀ b c c', M.approximate_translations_of_small_range.red (ℓ b c) - M.approximate_translations_of_small_range.red (ℓ b c') ∈ M.approximate_translations_of_small_range.overlap c c'
  fderiv_eq_quadratic_integral : ∀ f i, ∃ (v : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) M.polynomial_ring_eq) (d : 𝒮.AnalyticLocalSection → Derivation ℤ M.Lift M.Lift),
    (∀ c b, d c (algebraMap _ _ b) = algebraMap _ _ ((M.univariate_coordinate_grading f).part i b)) ∧
    (∀ c, ∀ z ∈ M.approximate_translations_of_small_range.local_ideal_lift c, d c z ∈ M.approximate_translations_of_small_range.local_ideal_lift c) ∧
    (∀ c z, d c z = d M.approximate_translations_of_small_range.origin z - ∑ a, ∑ b, v a b • (ℓ b c * M.approximate_translations_of_small_range.coordinate_derivations_1 a z)) ∧
    ∀ a e e', 2 ^ 𝒮.dim * algebraMap _ _ (Λ.t a) ^ 2 * (η e ⬝ᵥ v *ᵥ η e') =
      ∑ c, algebraMap _ _ (Λ.R a e e' c) * (M.univariate_coordinate_grading f).part i (algebraMap _ _ (Λ.t c))

structure ReconstructionMatrixData (𝒜 : PolynomialReconstructionConditions 𝒮) (Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim) where
  gen : PrescribedDeterminantFamily 𝒜.gen Λ
  loc : ∀ a, PrescribedDeterminantFamily (𝒜.loc a) Λ
  res : ∀ a e, (𝒜.res a).matrix *ᵥ (fun i => (𝒜.res a).map_additive_coeffs ((𝒜.loc a).approximate_translations_of_small_range.base ((loc a).η e i))) =
    fun i => 𝒜.gen.approximate_translations_of_small_range.base (gen.η e i)
  unit_action : ∀ t e, (𝒜.unit_action t).matrix *ᵥ (fun i => (𝒜.unit_action t).map_additive_coeffs (𝒜.gen.approximate_translations_of_small_range.base (gen.η e i))) =
    fun i => (t : k) • 𝒜.gen.approximate_translations_of_small_range.base (gen.η e i)

section Laws
variable (𝒜 : PolynomialReconstructionConditions 𝒮) (Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim) (p b : ℕ) {ℒ : Type} (P₀ : ℒ → 𝒮.Frame → E → 𝒮.Red)
  (P : ℒ → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red)

def polynomial_order_condition_1 : Prop := ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒮.vanishing_1 + 1) + b) ∧
  (∀ i, P l f e i ∈ 𝒮.grade (p * 𝒮.vanishing_1 + b)) ∧ ∑ i, P l f e i * 𝒮.red (𝒮.frame f i) ^ p = 0

def polynomial_scaling_condition : Prop := ∀ l f e I,
  𝒮.red (Λ.D I) ^ p * P₀ l f e = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P₀ l f (I j) ∧
    ∀ i, 𝒮.red (Λ.D I) ^ p * P l f e i = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P l f (I j) i

def polynomial_prime_condition_8 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.field_coordinate_relations x →
  FrobeniusDerivation p (x.comp 𝒮.red) 1 δ → ∀ l f f' e,
    x (𝒮.red (𝒮.jacobian f')) ^ p * (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i)) =
      x (𝒮.red (𝒮.jacobian f)) ^ p * (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))

def ring_element_condition_1 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A), 𝒜.field_coordinate_relations x →
  (∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) → ∀ a f I,
  IsUnit (x (𝒮.red (Λ.t a * 𝒮.jacobian f * Λ.D I))) → ∀ z : E → A,
  (∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R a e e' c)) * v (Λ.t c) = 0) →
    ∀ l, ∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p = 0

def algebraic_degree_condition : Prop := ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) f I (ξ : 𝒮.Coord → A), 𝒜.Regular_1 x →
  x (𝒮.red (𝒮.jacobian f * Λ.D I)) ≠ 0 →
    LinearIndependent A fun j l => x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i

def prime_window_condition_2 : Prop := polynomial_order_condition_1 p b P₀ P ∧ polynomial_scaling_condition Λ p P₀ P ∧ polynomial_prime_condition_8 𝒜 p P₀ P ∧ ring_element_condition_1 𝒜 Λ p P ∧ algebraic_degree_condition 𝒜 Λ P₀ P
end Laws

def polynomial_growth_bound_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E]
  [DecidableEq E] [Fintype Θ] (𝒮 : SmoothHomogeneousPresentation k) (𝒜 : PolynomialReconstructionConditions 𝒮) (Λ : invariant_pair_family 𝒮.Base E Θ 𝒮.dim) (b : ℕ), p ≠ 2 →
  ReconstructionMatrixData 𝒜 Λ → 𝒮.rank * 𝒮.constant_zero + (𝒮.rank + 1) * 𝒮.degree_growth_parameter_bound = b →
    ∃ (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _), prime_window_condition_2 𝒜 Λ p b P₀ P

def invariant_pair_chart_condition {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} (F : ProjectiveChartData R K g) (ι : E → F.rank_condition_eq)
    (Λ : invariant_pair_family R E Θ g) : Prop := F.unit_value_1 = 1 ∧ (∀ I, Λ.D I = F.minor (ι ∘ I)) ∧
  ∀ f i, ∃ (v : Matrix (Fin g) (Fin g) K) (d : F.index_type → Derivation ℤ K K),
    (∀ c j, d c (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) ∧
    (∀ o c a, d c (F.coord a / F.coord c) ∈ exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K (F.den o)) F.coord c) ∧
    (∀ c z, d c z = d F.origin z - ∑ j, ∑ l, v j l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin) * F.deriv j z)) ∧
    (∀ o e e', F.index_eq e ⬝ᵥ v *ᵥ F.index_eq e' ∈ localization_relation_of_weighted_sum_eq_zero K (F.den o)) ∧
    ∀ a e e', 2 ^ g * algebraMap R K (Λ.t a) ^ 2 * (F.index_eq (ι e) ⬝ᵥ v *ᵥ F.index_eq (ι e')) =
      ∑ c, algebraMap R K (Λ.R a e e' c) * d F.origin (algebraMap R K (Λ.t c))

def projective_chart_coordinate_regularity : Prop := ∀ (R K E Θ : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
  [Algebra R K] [Fintype Θ] (g : ℕ), 0 < g → ∀ (F : ProjectiveChartData R K g) (ι : E → F.rank_condition_eq) (Λ : invariant_pair_family R E Θ g)
  (k : Type) [Field k] (ρ : F.ResidueFieldSpecialization k), Nonempty F.Open → invariant_pair_chart_condition F ι Λ → ∃ 𝒜 : PolynomialReconstructionConditions (F.nonzero_of_avoids_subgroup ρ),
    Nonempty (ReconstructionMatrixData 𝒜 Λ) ∧ (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i I,
      IsUnit (x (ρ.red (F.den i * F.minor I))) → ρ.red (F.minor I) ≠ 0 → 𝒜.field_coordinate_relations x) ∧
    ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.Regular_1 x

def ConePolynomialSystem.derivation_minor_term {𝒞 : Cone} {g g' : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) (h : g = g') {B : Type} [CommRing B]
    (π : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* B) : invariant_pair_family B 𝓗.E 𝒞.θ g' :=
  ⟨fun a => π (X (.inl a)), fun I => π (𝓗.D (I ∘ Fin.cast h)), fun a e e' c => π (𝓗.R a e e' c)⟩

def ConePolynomialSystem.cone_polynomial_bound {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) (b p₀ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ), root.IsWeightedHomogeneous 𝒞.weighted_norm_mul_le 0 ∧ q.Monic ∧
    Polynomial.aeval root q ∈ 𝒞.I ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    (∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) ∧ (q.map (Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p))).Separable ∧
    ∀ ω : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p, Polynomial.aeval ω q = 0 → ∃ (𝒮 : SmoothHomogeneousPresentation (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (𝒜 : PolynomialReconstructionConditions 𝒮)
      (π : 𝒞.HomogeneousReductionMaps (𝒞.specialized_root_ideal root ω) 𝒜) (h : g = 𝒮.dim) (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _),
        𝒮.vanishing_1 = 𝒞.k₁ ∧ prime_window_condition_2 𝒜 (𝓗.derivation_minor_term h π.toBase) p b P₀ P

def cone_indexed_coordinates : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : ConePolynomialSystem 𝒞 g) (b p₀ : ℕ), 𝓗.cone_polynomial_bound b p₀ → 𝓗.IndexedCoordinateData b p₀

end w_arith.AbelianHeights_1.GradedOperatorExpansion
