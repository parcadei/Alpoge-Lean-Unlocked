import P.ExistsJointModularModel_M91539

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height

namespace w_arith.dyadic_derivation_condition

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def GradedEquationFamily.finite_parameter_condition {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : Prop := ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) →
  (∃ l, 1 ≤ O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j)) ∨ ∃ x, O.valuation x < 1 ∧
    ∀ l, O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

def point_transfer_valuation_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), (⊤ : IntermediateField ℚ k).FG → Δ.projective_tuple_condition_1 m τ f → c ≠ 0 →
  (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {v : Fin p → F | ∃ y, point_character_compatible Y y ∧ aeval y G ≠ 0 ∧ Δ.finite_parameter_condition T y ∧
          ∀ i, v i * aeval y (q 0) = aeval y (q i.succ)}.Finite

def bombieri_lang_bound_of_not_bombieri_field : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : HomogeneousPrimeIdeal k) (F : Type) [Field F]
  [Algebra k F] [FiniteDimensional k F], (⊤ : IntermediateField ℚ k).FG → ¬ V.bombieri_field_condition F →
    bombieri_lang_bound_1 k V.coordinate_field_of_two_families

def finite_generic_points_off_hypersurface : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : HomogeneousPrimeIdeal k) (n : ℕ),
  0 < n → (⊤ : IntermediateField ℚ k).FG → field_extension_degree_condition_1 k V.coordinate_field_of_two_families n →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ G ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {x : Projectivization F (Fin (V.M + 1) → F) | V.DifferentialGenericPoint x.rep ∧ aeval x.rep G ≠ 0}.Finite

def exists_valuation_normalized_jacobian_data : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.projective_tuple_condition_1 m τ f →
  AlgebraicIndependent k τ ∧ (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation k K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧ complement_jacobian D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / complement_jacobian D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.IntegralMonicRelation O j x ∧ y = x ^ Δ.weight j))

def GradedEquationFamily.PointTransferHypotheses {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F)
    (w : FinitePlace F) : Prop := ∀ j b l, aeval Y.x (Δ.eqn j l) ≠ 0 →
  (∀ i, Y.x i / Y.x b ∈ z.A ∧ w (z.val (Y.x i / Y.x b)) ≤ 1) →
  (∀ l', aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) ∈ z.A ∧
    w (z.val (aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l))) ≤ 1) →
  aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j ∈ z.A → w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 →
    w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def finite_point_condition {F : Type} [Field F] (z : FieldValuedPoint K F) (G : Finset K) : Prop :=
  ∀ a ∈ G, a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)

def point_transfer_arithmetic_valuation_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.projective_tuple_condition_1 m τ f →
  ∃ (D : Fin p → Derivation k K K) (r : ℕ) (u : Fin r → Fin p → K) (G G₀ : Finset K) (S : Finset k) (C : ℝ),
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ (∀ β, complement_jacobian D (u β) ≠ 0 ∧ ∀ i, u β i ∈ G₀) ∧
    (∀ a ∈ G₀, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F) (T : Finset F), finite_point_condition z G → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.PointTransferHypotheses z w) → ∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * adelic_height (fun β => z.val (complement_jacobian D (u β))) (fun β i => z.val (u β i)) a b +
          C * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + ∑ c ∈ T, logHeight₁ c)

def valuation_height_condition_1 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (g : ι → K) (G₀ : Finset K),
  (∀ a ∈ G₀, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a) → ∃ (h : MvPolynomial ι ℤ) (C : ℝ),
    aeval g h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F), (∀ i, g i ∈ z.A) → (aeval g h)⁻¹ ∈ z.A →
      ∀ a ∈ insert (aeval g h)⁻¹ (G₀ : Set K), a ∈ z.A →
        logHeight₁ (z.val a) ≤ C * (finrank ℚ F + ∑ i, logHeight₁ (z.val (g i)))

def projective_height_bound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)
  (Δ : GradedEquationFamily Y) (p m r : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (t : Fin r → k), (⊤ : IntermediateField ℚ k).FG →
  IsTranscendenceBasis ℚ t → Δ.projective_tuple_condition_1 m τ f → ∃ G G₀ : Finset K, (∀ i, f i / f 0 ∈ G₀) ∧ ∀ d, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F) (T : Finset F), finrank ℚ F = d → finite_point_condition z G →
      (∀ a ∈ G₀, a ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) → (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.PointTransferHypotheses z w) →
        ∀ a ∈ G₀, logHeight₁ (z.val a) ≤ C * (1 + Real.log |(discr F : ℝ)| +
          ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + ∑ c ∈ T, logHeight₁ c)

def LocallyScaledValuation {F E : Type} [Field F] [Field E] (π : FieldValuedPoint F E) : Prop := ∀ a, a ∈ π.A ∨ (a⁻¹ ∈ π.A ∧ π.val a⁻¹ = 0)

def exists_locally_scaled_specialization : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (r : ℕ) (t : Fin r → F)
  (θ : F) (P : Polynomial (MvPolynomial (Fin r) ℚ)) (t₀ : Fin r → ℚ) (measure_parameter : E), AlgebraicIndependent ℚ t →
  IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤ → P.Monic → Irreducible P →
  P.eval₂ (aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0 →
  Polynomial.aeval measure_parameter (P.map (eval t₀)) = 0 → Polynomial.aeval measure_parameter (P.map (eval t₀)).derivative ≠ 0 →
    ∃ π : FieldValuedPoint F E, LocallyScaledValuation π ∧ θ ∈ π.A ∧ π.val θ = measure_parameter ∧ ∀ i, t i ∈ π.A ∧ π.val (t i) = t₀ i

def finite_height_bounded_rational_functions : Prop := ∀ (r : ℕ) (ι : Type) [Finite ι] (h : MvPolynomial (Fin r) ℚ) (C : ℝ), h ≠ 0 →
  {c : ι → FractionRing (MvPolynomial (Fin r) ℚ) | ∀ (a : ι → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ)
    (t₀ : Fin r → ℤ), (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) → eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
      ∀ i, logHeight₁ (eval (fun j => (t₀ j : ℚ)) (a i) / eval (fun j => (t₀ j : ℚ)) b) ≤
        C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))}.Finite

def point_transfer_finite_place_condition : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (r : ℕ) (t : Fin r → F)
  (C : ℕ → ℝ), (⊤ : IntermediateField ℚ F).FG → IsTranscendenceBasis ℚ t →
  {σ : ι → F | ∀ (E : Type) [Field E] [NumberField E] (π : FieldValuedPoint F E), LocallyScaledValuation π → (∀ j, t j ∈ π.A) → (∀ i, σ i ∈ π.A) →
    ∀ i, logHeight₁ (π.val (σ i)) ≤
      C (finrank ℚ E) * (1 + Real.log |(discr E : ℝ)| + ∑ j, logHeight₁ (π.val (t j)))}.Finite

def point_transfer_valuation_extension_condition : Prop := global_valuation_condition → polynomial_bound_hypothesis → exists_valuation_normalized_jacobian_data

def point_transfer_theta_valuation_condition : Prop := bombieri_lang_conjecture → bombieri_lang_conjecture_10 → exists_valuation_normalized_jacobian_data → point_transfer_arithmetic_valuation_condition

def projective_height_bound_of_valuation_data : Prop := Fra_100 → exists_valuation_normalized_jacobian_data → point_transfer_arithmetic_valuation_condition → valuation_height_condition_1 → projective_height_bound

def point_transfer_local_height_condition : Prop := exists_locally_scaled_specialization → finite_height_bounded_rational_functions → point_transfer_finite_place_condition

def point_transfer_number_field_valuation_condition : Prop :=
  bombieri_lang_conjecture_10 → projective_point_lift_away_from_polynomial → valuation_height_condition_1 → projective_height_bound → point_transfer_finite_place_condition → point_transfer_valuation_condition

def point_transfer_global_height_condition : Prop := point_transfer_valuation_condition → bombieri_lang_bound_of_not_bombieri_field

def point_transfer_valuation_product_condition : Prop := point_transfer_valuation_condition → finite_generic_points_off_hypersurface

theorem normalized_coordinate_height_estimate (frames : Fra_100) (loc : global_valuation_condition) (ev : polynomial_bound_hypothesis) (exists_finite_valuation_cover_2 : bombieri_lang_conjecture)
    (place : bombieri_lang_conjecture_10) (point : projective_point_lift_away_from_polynomial) (alg : valuation_height_condition_1) (above : exists_locally_scaled_specialization)
    (rat : finite_height_bounded_rational_functions) (bound : point_transfer_valuation_extension_condition) (rel : point_transfer_theta_valuation_condition) (height : projective_height_bound_of_valuation_data)
    (normalized_coordinates_of_degree_bound : point_transfer_local_height_condition) (image : point_transfer_number_field_valuation_condition) (dense : point_transfer_global_height_condition)
    (lang : point_transfer_valuation_product_condition) : point_transfer_valuation_condition ∧ bombieri_lang_bound_of_not_bombieri_field ∧ finite_generic_points_off_hypersurface :=
  have h := image place point alg (height frames (bound loc ev) (rel exists_finite_valuation_cover_2 place (bound loc ev)) alg) (normalized_coordinates_of_degree_bound above rat)
  ⟨h, dense h, lang h⟩

end w_arith.dyadic_derivation_condition
