module
public import P.MvPolynomialReductionCondition_M00728
public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101
open AbcStatement_1 NumberField Height MvPolynomial Module Matrix w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.V.weighted_order_bound.Moc_101
open w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open Fintype (card)
variable (G : ℕ → ℕ)

def minpoly_coeff_height_bound_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)

def number_field_polynomial_log_estimate : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.Pol_100 g → (∀ l, Bounded_1 g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : Tow_100 X.K K₁ X.s) (x' : μ → K₁)
      (z : FieldValuedPoint K₁ F), DifferentialPointConfiguration X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, Alg_102 (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, Exceptional_1 (G e) (X.z.val ∘ X.y) ∨ point_complexity_bound e (algebraMap X.K K₁ ∘ X.y) z

def specialized_height_estimate : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : Tow_100 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.Pol_100 g → DifferentialPointConfiguration X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, Alg_102 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, Alg_102 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, der_108 aev_100 (u β) ≠ 0 ∧ Alg_102 g (algebraMap X.K K₁ ∘ X.y) (ι (der_108 aev_100 (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ Alg_102 g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, Alg_102 (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K₁ F), point_complexity_bound (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', adelic_height (fun β => z.val (ι (der_108 aev_100 (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          adelic_height (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))

def number_field_polynomial_log_condition : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.Wro_100 G g J →
  subgroup_growth_condition g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    rational_prime_weight_bound E (paired_integrals_eq_diagonal E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a

def has_bounded_coefficients : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → rational_prime_weight_bound E Λ f m →
    (∀ β k, weighted_moment_condition N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, adelic_height j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))

def finite_set_log_bound : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : Tow_100 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (aev_100 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.Wro_100 G g J →
  DifferentialPointConfiguration X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, Alg_102 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, Alg_102 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, der_108 aev_100 (u β) ≠ 0 ∧ Alg_102 g (algebraMap X.K K₁ ∘ X.y) (ι (der_108 aev_100 (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K₁ F), point_complexity_bound (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      adelic_height (fun β => z.val (ι (der_108 aev_100 (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))

def log_height_discriminant_estimate : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded_1 g (ρ i)) → (∀ k, Bounded_1 g (p k) ∧ Bounded_1 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent_1 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional_1 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, coordinate_minor u v' (a w) ≠ 0) → (∀ w, coordinate_minor u v' (b w) ≠ 0) →
        adelic_height (coordinate_minor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g

def finite_log_bound_arithmetic_polynomial_condition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), height_index_condition g P T → admissible_multi_index P T → card B ≤ g → (∀ β i, Quo_100 g P.x (u β i)) →
  (∀ β, P.der_117 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, subgroup_growth_condition (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional_1 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        adelic_height (fun β => z.val (P.der_117 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g

def has_rational_solution : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AffineRatioCover.SeparatingFormFamily P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), admissible_multi_index P T → height_index_condition g P T → invariant_family_height_bound g 𝒞 →
    (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, Specialises_1 P.x y →
      Exceptional_1 (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.projective_height_1 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g

def polynomial_evaluation_condition_6 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → section_frame_intermediate_field_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  alg_size_bound_of_polynomial_root G → number_field_polynomial_log_estimate G'
def num_104 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → has_negligible_height.weighted_eval_absolute_value_condition → ∀ G G', Lift G G' →
  Pol_100.EquivariantRadialContraction G → quot_of_size_height_bound G → number_field_condition_22 G → specialized_height_estimate G'
def number_field_polynomial_condition_of_contraction : Prop := wronskian_product_bounds_transfer → FieldExtensionData.absolute_value_valuation_condition_1 → weighted_order_bound.is_surjective_mod_prime.AbsoluteValueExtensionLaws → is_surjective_mod_prime.logarithmic_sum_condition →
  ∀ G G₁ H G', PadicSectionData G G₁ H G' → Pol_100.EquivariantRadialContraction G → ded_100 G → (admissible_degree_predicate G fun _ => True) → arithmetic_polynomial_condition G₁ H →
    number_field_polynomial_log_condition G'
def arithmetic_degree_condition_4 : Prop := tower_local_absolute_value_condition → det_rank_one_update_bound → ∀ G G', Lift G G' → has_bounded_coefficients G'
def finite_log_bound_of_estimate : Prop := wronskian_product_bounds_transfer → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → specialized_height_estimate G →
  number_field_norm_property G → number_field_polynomial_log_condition G → has_bounded_coefficients G → finite_set_log_bound G'
def polynomial_evaluation_of_finite_log_bound : Prop := wronskian_product_bounds_transfer → exists_section_with_wronskian_product_bounds → minpoly_coeff_height_bound_1 → uniform_polynomial_condition → ∀ G G₁ H G', PadicSectionData G G₁ H G' →
  Pol_100.EquivariantRadialContraction G → effective_growth_condition_2 G → number_field_polynomial_log_estimate G → finite_set_log_bound G → arithmetic_polynomial_condition G₁ H → height_discriminant_specialization_criterion G'
def algebraic_coordinate_condition_2 : Prop := has_negligible_height.height_approximation_condition_1 → ∀ G G', Lift G G' → quot_of_size_height_bound G → effective_growth_condition_2 G → height_discriminant_specialization_criterion G →
  degree_height_bound_condition G' G'
def finite_log_arithmetic_polynomial_condition : Prop := ∀ G G', Lift G G' → quot_of_size_height_bound G → degree_height_bound_condition G G → log_height_discriminant_estimate G'
def uniform_growth_of_polynomial_lift : Prop := ∀ G G', Lift G G' → log_height_discriminant_estimate G → uniform_growth_condition_3 G' G'
def bounded_extension_condition_1 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → sized_number_field_absolute_value_condition G → degree_height_bound_condition G G →
  finite_log_bound_arithmetic_polynomial_condition G'
def arithmetic_coordinate_property : Prop := AffineRatioCover.number_field_polynomial_bound_10 → AffineRatioCover.arithmetic_mv_polynomial_condition_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  log_height_bound_of_nonvanishing G → algebraic_point_condition_1 G → finite_log_bound_arithmetic_polynomial_condition G → has_rational_solution G'
def arithmetic_specialization_condition_2 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → ∀ G, has_rational_solution G → degree_height_condition_1 G G

end w_arith.V.EffectiveHeightBounds.Moc_101
