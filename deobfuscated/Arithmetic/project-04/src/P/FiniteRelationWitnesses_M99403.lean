import P.Count_M78502
import P.ExistsBoundedDegreeMap_M97223

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module
open Filter hiding map

namespace SmoothHypersurfaces_1.EffectiveForm_1

section CMFieldProperties_1
variable {ι κ L : Type} [Fintype ι] [Field L] {p c : ℕ}

def residue_factors_through_zmod {b : ℕ} (a : (Fin b → Option ι) → ℤ) : MvPolynomial ι ℤ := ∑ w, C (a w) * ∏ j, (w j).elim 1 X

def BoundedLatticePairs (b : ℕ) (P : MvPolynomial ι ℤ) : Prop := ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = residue_factors_through_zmod a

def Val (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ P, BoundedLatticePairs b P ∧ aeval y P = t

def bounded_family_relation (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ s, s ≠ 0 ∧ Val b y s ∧ Val b y (s * t)

def NaturalScalarFamilyCondition (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ a : Fin b → L, a ≠ 0 ∧ (∀ k, Val b y (a k)) ∧ ∑ k, a k * t ^ (k : ℕ) = 0

def IndependentTriple (E : ℕ) (τ : ι → L) : Prop := ∀ P, BoundedLatticePairs E P → aeval τ P = 0 → P = 0

def LocalPeriodChart (b : ℕ) (τ : ι → L) (u : L) (v : ι → L) : Prop := ∃ R : MvPolynomial (Option ι) ℤ, BoundedLatticePairs b R ∧
  aeval (fun o : Option ι => o.elim u τ) R = 0 ∧ aeval (fun o : Option ι => o.elim u τ) (pderiv none R) ≠ 0 ∧
    ∀ a, aeval (fun o : Option ι => o.elim u τ) (pderiv (some a) R) +
      v a * aeval (fun o : Option ι => o.elim u τ) (pderiv none R) = 0

def AuxiliaryPolynomialBounds (b : ℕ) (y : ι → L) (h h' : Fin c → κ → L) : Prop := ∀ k : Fin c → κ, ∃ N ≤ b, 0 < N ∧ ∃ Q : Fin c → L,
  (∀ j, Val b (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (Q j)) ∧ (N : L) = ∑ j, h j (k j) * Q j

def exists_section_derivative_matrix (u : Fin p → L) (v : Fin p → Fin p → L) : L := (Matrix.of fun a i => v a i / u i).det

def exi_138 (s : L) (τ u : Fin p → L) (ξ : L) : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p) → L :=
  Sum.elim (fun i => s / i.elim 1 τ) fun o => o.elim ξ⁻¹ (Sum.elim u fun i => (u i)⁻¹)

def bounded_parameter_condition (E b : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ c ≤ b, ∃ m ≤ b, ∃ (u : Fin c → Fin p → L)
  (v : Fin c → Fin p → Fin p → L) (ξ : Fin c → L) (f : L), IndependentTriple E τ ∧ f ≠ 0 ∧ bounded_family_relation b y f ∧ (∀ a, τ a ≠ 0 ∧ bounded_family_relation b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ exists_section_derivative_matrix (u j) (v j) ≠ 0 ∧ bounded_family_relation b y (ξ j) ∧ ∀ i, bounded_family_relation b y (u j i) ∧ LocalPeriodChart b τ (u j i) fun a => v j a i) ∧
  AuxiliaryPolynomialBounds b (fun _ : Unit => (0 : L)) (fun j (i : Option (Fin p)) => exists_section_derivative_matrix (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  AuxiliaryPolynomialBounds b y (fun j => exi_138 ((exists_section_derivative_matrix (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

def bounded_parameters_after_invertible_substitution {n : ℕ} (E b : ℕ) (F : MvPolynomial (Fin n) L) (y : ι → L) : Prop := ∃ p ≤ b, ∃ τ : Fin p → L,
  bounded_parameter_condition E b y τ ∧ ∃ g g' : Matrix (Fin n) (Fin n) L, g * g' = 1 ∧ (∀ i j, NaturalScalarFamilyCondition b y (g i j)) ∧
    ∀ α, NaturalScalarFamilyCondition b τ ((subst g F).coeff α)

end CMFieldProperties_1

abbrev FiniteRelationWitnesses (n d N : ℕ) : Type := (Fin d → Fin n) ⊕ (Fin n × Fin n) × (Fin N → Option (Fin n))

section
variable {n d N : ℕ} {A : Type} [CommRing A]

def weighted_eval_linear (y : FiniteRelationWitnesses n d N → A) : MvPolynomial (Fin n) A := ∑ w : Fin d → Fin n, C (y (.inl w)) * ∏ j, X (w j)

def witness_relation_polynomial (y : FiniteRelationWitnesses n d N → A) (i j : Fin n) : MvPolynomial (Fin n) A :=
  ∑ w : Fin N → Option (Fin n), C (y (.inr ((i, j), w))) * ∏ k, (w k).elim 1 X

def operator_compatibility (y : FiniteRelationWitnesses n d N → A) : Prop := ∀ i, X i ^ N = ∑ j, witness_relation_polynomial y i j * pderiv j (weighted_eval_linear y)
end

def val_166 (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, P σ (c σ)

def primrec_computable_arithmetic_closure : Prop := ∀ f g : ℕ → ℕ, (Primrec f → Primrec g → (Primrec fun σ => f σ + g σ) ∧ (Primrec fun σ => f σ * g σ) ∧
    (Primrec fun σ => f σ ^ g σ) ∧ Primrec fun σ => (f σ).factorial) ∧ (Computable f → Computable g →
  (Computable fun σ => f σ + g σ) ∧ (Computable fun σ => f σ * g σ) ∧ (Computable fun σ => f σ ^ g σ) ∧
    Computable fun σ => (f σ).factorial)

def dedekind_arithmetic_condition_11 : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℤ) (b : ℕ),
  (P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → BoundedLatticePairs b P) ∧ (∀ᶠ b' in atTop, BoundedLatticePairs b' P) ∧ (BoundedLatticePairs b P →
    (∀ b', b ≤ b' → BoundedLatticePairs b' P) ∧ P.totalDegree ≤ b ∧ ∑ α ∈ P.support, (P.coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b)

def Sized_1 : Prop := ∀ (ι L : Type) [Fintype ι] [Field L] [CharZero L] (y : ι → L) (t : L),
  (t ∈ IntermediateField.adjoin ℚ (Set.range y) → ∀ᶠ b in atTop, bounded_family_relation b y t) ∧
  (IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t → (∀ᶠ b in atTop, NaturalScalarFamilyCondition b y t) ∧
    ∀ [DecidableEq ι] (D : ι → Derivation ℚ L L), (∀ a i, D a (y i) = if a = i then 1 else 0) →
      ∀ᶠ b in atTop, LocalPeriodChart b y t fun a => D a t)

def HeightTransfer_1 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E b p : ℕ) (y : ι → K),
  (∀ t, NaturalScalarFamilyCondition b (φ ∘ y) (φ t) ↔ NaturalScalarFamilyCondition b y t) ∧ ∀ τ' : Fin p → L, bounded_parameter_condition E b (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ bounded_parameter_condition E b y τ

def ideal_arithmetic_condition_1 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
  (w : AbsoluteValue L ℝ), AuxiliaryPolynomialBounds b y h h' → (∀ i, w (y i) ≤ 1) →
  (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k))

def eventual_polynomial_bounds_of_valuation_test : Prop := ∀ (ι κ L : Type) [Fintype ι] [Finite κ] [Field L] [CharZero L] (c : ℕ) (y : ι → L)
  (h h' : Fin c → κ → L), (∀ O : ValuationSubring L, Over ℚ O → (∀ i, y i ∈ O) →
    ∃ j, ∀ k, h' j k ∈ O → 1 ≤ O.valuation (h j k)) → ∀ᶠ b in atTop, AuxiliaryPolynomialBounds b y h h'

def CoreHypotheses : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K) (f : K),
  AlgebraicIndependent ℚ τ → (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * tendsto_of_flat_valuation_transfer τ i * ρ ^ m ∈ O) →
  ∃ (c : ℕ) (u : Fin c → Fin p → K) (ξ : Fin c → K) (D : Fin c → Fin p → Derivation ℚ K K),
    (∀ j, ξ j ≠ 0 ∧ exists_section_derivative_matrix (u j) (fun a i => D j a (u j i)) ≠ 0 ∧ (∀ a i, D j a (τ i) = if a = i then 1 else 0) ∧
      ∀ i, u j i ∈ IntermediateField.adjoin ℚ (Set.range τ)) ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ j, ξ j ∈ O ∧
      (∀ i, f * tendsto_of_flat_valuation_transfer τ i / (exists_section_derivative_matrix (u j) (fun a i => D j a (u j i)) * ξ j) ^ m ∈ O) ∧
        ((∀ i, y i ∈ O) → O.valuation (ξ j) < 1 ∨ ∀ i, O.valuation (u j i) = 1)

def eventually_bounded_parameters_uniformly : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (f : K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * tendsto_of_flat_valuation_transfer τ i * ρ ^ m ∈ O) →
      ∀ᶠ b in atTop, ∀ E, bounded_parameter_condition E b y τ

def finite_relation_witness_surjectivity : Prop := ∀ (n d N : ℕ) (A : Type) [CommRing A], (∀ y : FiniteRelationWitnesses n d N → A, (weighted_eval_linear y).IsHomogeneous d ∧
    (operator_compatibility y → IsSmoothForm_1 (weighted_eval_linear y)) ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), weighted_eval_linear (φ ∘ y) = map φ (weighted_eval_linear y) ∧
      (operator_compatibility y → operator_compatibility (φ ∘ y)) ∧ (Function.Injective φ → operator_compatibility (φ ∘ y) → operator_compatibility y)) ∧
  ∀ (F : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), F.IsHomogeneous d →
    (∀ i j, (G i j).totalDegree ≤ N) → ∃ y : FiniteRelationWitnesses n d N → A, weighted_eval_linear y = F ∧ witness_relation_polynomial y = G

def MonotoneChainCompleteness : Prop := ∀ (n d N : ℕ) (y : FiniteRelationWitnesses n d N → ℂ), 3 ≤ d → operator_compatibility y → ∀ᶠ b in atTop, ∀ E, bounded_parameters_after_invertible_substitution E b (weighted_eval_linear y) y

def polynomial_degree_condition : Prop := ∀ E : ℕ → ℕ, Primrec E → val_166 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ N ≤ σ, ∀ y : FiniteRelationWitnesses n d N → ℂ,
  3 ≤ d → operator_compatibility y → ∃ b ≤ c, bounded_parameters_after_invertible_substitution (E b) b (weighted_eval_linear y) y

def specialized_root_height_bound : Prop := ∀ (b : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (τ : ι → K) (u : K) (v : ι → K),
  LocalPeriodChart b τ u v → Height.logHeight₁ u ≤ b * ∑ a, Height.logHeight₁ (τ a) + finrank ℚ K * (b * (Fintype.card ι + 4))

def primitive_recursive_relation_height_bound : Prop := ∃ E : ℕ → ℕ, Primrec E ∧ val_166 fun σ c => ∀ (b p N : ℕ) (ι K : Type) [Fintype ι] [Field K]
  [NumberField K] (y : ι → K) (τ : Fin p → K), b ≤ σ → p ≤ b → 0 < N → bounded_parameter_condition (E b) b y τ →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ (2 * finrank ℚ K) ^ c * (1 + Real.log N + Real.log |(discr K : ℝ)|)

def uniform_variable_power_mem_homogeneous_span : Prop := ∀ (n e : ℕ) (L : Type) [Field L] (P : Fin n → MvPolynomial (Fin n) L), 0 < e →
  (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) →
    ∀ i, X i ^ (n * e + 1) ^ n ∈ Ideal.span (Set.range P)

def bounded_integral_polynomial_tests : Prop := val_166 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∃ e : IntegralPolynomialTests n d, e.N ≤ c ∧ d ≤ e.N ∧
  (∀ l i j, (e.G l i j).IsHomogeneous (e.N - (d - 1))) ∧ ∀ (F : GeneratedDegreeBound n) (H : ℝ), 1 ≤ H → (∀ α, ‖F.coeff α‖ ≤ H) →
    ∀ l, ‖val F (e.φ l)‖ ≤ c * H ^ c ∧ ∀ i j β, ‖val F ((e.G l i j).coeff β)‖ ≤ c * H ^ c

def dedekind_domain_condition : Prop := ∀ (n d N : ℕ) (e : IntegralPolynomialTests n d) (K : Type) [Field K] [CharZero K] (F : MvPolynomial (Fin n) K), 0 < d →
  0 < N → (∀ l i j, (e.G l i j).totalDegree ≤ e.N) → F.IsHomogeneous d → ThetaValueCompatibility N F → ∃ y : FiniteRelationWitnesses n d e.N → K,
    weighted_eval_linear y = F ∧ operator_compatibility y ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ i, y i ∈ O

def norm_sq_mul_pow_le_sum_of_squares (c r : ℕ) (H : ℝ) : ℝ := (2 * H) ^ (2 * r) ^ c

def dedekind_domain_arithmetic_condition_2 : Prop := ∀ (c c' r r' k : ℕ) (H H' : ℝ), 1 ≤ r → 1 ≤ H → H ≤ norm_sq_mul_pow_le_sum_of_squares c r H ∧ (k : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares k r H ∧
  (c ≤ c' → r ≤ r' → H ≤ H' → norm_sq_mul_pow_le_sum_of_squares c r H ≤ norm_sq_mul_pow_le_sum_of_squares c' r' H') ∧ norm_sq_mul_pow_le_sum_of_squares c r H * norm_sq_mul_pow_le_sum_of_squares c' r H ≤ norm_sq_mul_pow_le_sum_of_squares (c + c' + 1) r H ∧
  norm_sq_mul_pow_le_sum_of_squares c r H ^ k ≤ norm_sq_mul_pow_le_sum_of_squares (c + k) r H ∧ norm_sq_mul_pow_le_sum_of_squares c r H ^ r ≤ norm_sq_mul_pow_le_sum_of_squares (c + 1) r H ∧
  (r' ≤ k * r → norm_sq_mul_pow_le_sum_of_squares c r' (norm_sq_mul_pow_le_sum_of_squares c' r H) ≤ norm_sq_mul_pow_le_sum_of_squares (c * (k + 1) + c' + 1) r H ∧ (r'.factorial : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares (2 * k + 2) r H) ∧
  Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ norm_sq_mul_pow_le_sum_of_squares (c + 1) r H ∧ r * Real.log (norm_sq_mul_pow_le_sum_of_squares c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H)

def polynomial_size_bound_of_parametric_data : Prop := val_166 fun σ c => ∀ b ≤ σ, ∀ p ≤ σ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (y : L)
  (H : ℝ), 1 ≤ H → (∀ i, Pol_100 H (a i)) → NaturalScalarFamilyCondition b a y → Pol_100 (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ L) H) y

def ideal_arithmetic_condition : Prop := val_166 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → ThetaValueCompatibility N F →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c * finrank ℚ K ∧
      ∀ α, Pol_100 (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val (map (algebraMap K L) F)).coeff α)

def ray_independence_condition : Prop := val_166 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∀ (L : Type) [Field L] [NumberField L]
  (F : MvPolynomial (Fin n) L) (H : ℝ), 1 ≤ H → F.IsHomogeneous d → IsSmoothForm_1 F → (∀ α, Pol_100 H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ L) H ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      SublatticeShiftAndTailConditions d D (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ L) H) (map (algebraMap L L') (C ((b : L) ^ d) * F))

def place_sum_condition : Prop := val_166 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ (F : GeneratedDegreeBound n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → degree_height_condition d H F → degree_height_condition d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def lattice_basis_coordinate_bound : Prop := ∀ (m : ℕ) (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ (6 * m + 13) ^ m * ‖Q x‖

def galois_matrix_descent_entry_bounds : Prop := val_166 fun σ c => ∀ n ≤ σ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
  (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) 1 * finrank ℚ L ^ 4 * b * N * |(discr K : ℝ)| * B)
        (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def simultaneous_local_matrix_approximation : Prop := val_166 fun σ c => ∀ n ≤ σ, ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) |(discr K : ℝ)| ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def uniform_parameter_condition : Prop := val_166 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → ThetaValueCompatibility N F →
    ∃ g : GL (Fin n) K, ∀ α, arithmetic_point_condition (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α)

def bounded_log_height_finset_cover : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset K, (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * B) ∧ ∀ x : K, Height.logHeight₁ x ≤ B → x ∈ T

structure ConductorLevelReduction : Prop where
  C0 : primrec_computable_arithmetic_closure
  C1 : dedekind_arithmetic_condition_11
  card_common_zeros_le_of_not_dvd : dedekind_arithmetic_condition_11 → Sized_1
  vanishing_of_many_curve_points_2 : HeightTransfer_1
  exists_small_kernel_vector_3 : dedekind_arithmetic_condition_11 → ideal_arithmetic_condition_1
  curve_point_bound_3 : dedekind_arithmetic_condition_11 → eventual_polynomial_bounds_of_valuation_test
  degree_bound_of_mem_box_1 : Sized_1 → eventual_polynomial_bounds_of_valuation_test → CoreHypotheses → eventually_bounded_parameters_uniformly
  exists_small_irreducible_factor_set_1 : finite_relation_witness_surjectivity
  curve_critical_locus_bound : substitution_and_coefficient_derivation_laws → PointSubgroupData → Sized_1 → HeightTransfer_1 → eventually_bounded_parameters_uniformly → finite_relation_witness_surjectivity → MonotoneChainCompleteness
  polynomial_elimination_condition_11 : dedekind_arithmetic_condition_11 → specialized_root_height_bound
  padic_field_derivation : dedekind_domain_arithmetic_condition_2
  D1 : uniform_variable_power_mem_homogeneous_span
  D2 : primrec_computable_arithmetic_closure → uniform_variable_power_mem_homogeneous_span → bounded_integral_polynomial_tests
  number_field_extension_property : substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → finite_relation_witness_surjectivity → dedekind_domain_condition
  PolynomialDifferentials_2 : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → dedekind_arithmetic_condition_11 → polynomial_size_bound_of_parametric_data
  intermediate_field_property_2 : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → substitution_and_coefficient_derivation_laws → polynomial_size_dedekind_prime_condition → HeightTransfer_1 → finite_relation_witness_surjectivity → polynomial_degree_condition → primitive_recursive_relation_height_bound → bounded_integral_polynomial_tests → dedekind_domain_condition → polynomial_size_bound_of_parametric_data → ideal_arithmetic_condition
  complex_submonoid : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → bounded_integral_polynomial_tests → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → ray_independence_condition
  ValuationRing_1 : primrec_computable_arithmetic_closure → substitution_and_coefficient_derivation_laws → place_sum_condition
  ExtensionMatrix : lattice_basis_coordinate_bound
  NumberFieldPlaces_2 : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → polynomial_size_local_condition → lattice_basis_coordinate_bound → dedekind_extension_property → dedekind_arithmetic_condition_35 → galois_matrix_descent_entry_bounds
  number_field_integer_eq : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → simultaneous_local_matrix_approximation
  LocalHeight_1 : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → ray_independence_condition → homogeneous_polynomial_valuation_tests → place_sum_condition → galois_matrix_descent_entry_bounds → ideal_arithmetic_condition → uniform_parameter_condition
  ideal_norm_property : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → uniform_parameter_condition → shafarevich_finiteness_condition_2
  arithmetic_polynomial_eq : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → ray_independence_condition → homogeneous_polynomial_valuation_tests → place_sum_condition → lattice_basis_coordinate_bound → uniform_parameter_condition → shafarevich_finiteness_2
  computation_eq_1 : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → simultaneous_local_matrix_approximation → uniform_parameter_condition → Szpiro_1
  ArithmeticIntegers : polynomial_size_dedekind_prime_condition → bounded_log_height_finset_cover
  FinitePolynomialBoxes : primrec_computable_arithmetic_closure → bounded_log_height_finset_cover → Szpiro_1 → Count_1

end SmoothHypersurfaces_1.EffectiveForm_1
