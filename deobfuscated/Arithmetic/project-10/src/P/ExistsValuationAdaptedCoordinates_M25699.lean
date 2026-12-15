module
public import P.PrimeFieldCondition_M93139

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith w_arith.exists_symplectic_action_with_shift.Core MvPolynomial NumberField IsDedekindDomain

def coefficient_height {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def projective_point_field_condition (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ coefficient_height P ≤ X ^ b

def bounded_integral_polynomial (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, projective_point_field_condition X b (q.coeff k)

def projective_model_bound (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : ProjectiveImageCriterion Empty s Φ B) : Prop :=
  projective_point_field_condition X b 𝓜.dl ∧ bounded_integral_polynomial X b 𝓜.W ∧ (∀ f, bounded_integral_polynomial X b (𝓜.el f) ∧ bounded_integral_polynomial X b (𝓜.mp f)) ∧ ∀ β, projective_point_field_condition X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def coordinate_transform_triple : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def triple_transform : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure TensorDensityOperator (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  eventual_galois_of_transcendence_basis : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def TensorDensityOperator.valuation_weight_bound (b : TensorDensityOperator d) : Prop := b.shift = true → (b.eventual_galois_of_transcendence_basis : ℕ) = 0

def TensorDensityOperator.exists_valuation_adapted_coordinates (b : TensorDensityOperator d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * coordinate_transform_triple b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def TensorDensityOperator.val (b : TensorDensityOperator d) : L := b.exists_valuation_adapted_coordinates ζ x ^ d.factorial

def TensorDensityOperator.prime_factors_at_chart (b : TensorDensityOperator d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * triple_transform b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def complement_jacobian (H : Fin s → TensorDensityOperator d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).exists_valuation_adapted_coordinates ζ x) • (H a).prime_factors_at_chart ζ x g).det

structure DifferentialCoordinateSystem : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  adapted_coordinates_ne_zero : ∀ b : TensorDensityOperator d, b.prime_factors_at_chart ζ x g ≠ 0 → b.exists_valuation_adapted_coordinates ζ x ≠ 0

def ContinuousAutomorphismLift [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop := γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section MarkedSubalgebraFamily
variable {L : Type} [Field L] [NumberField L]

def local_tensor_height {d s : ℕ} (ζ : L) (x : Fin d → L) (w : IntegralFieldRealization L) (H : Fin s → TensorDensityOperator d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).exists_valuation_adapted_coordinates ζ x) = 1 then 0 else 1

def place_automorphism_condition (w : IntegralFieldRealization L) (γ : L ≃ₐ[ℚ] L) : Prop := preserves_valuation_subring w γ ∧ ∀ h, preserves_valuation_subring w h → h ∈ Subgroup.zpowers γ

def local_value (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end MarkedSubalgebraFamily

def complement_jacobian_log_estimate : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → DifferentialCoordinateSystem ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → IntegralFieldRealization L) (H : Nat.Primes → Fin s → TensorDensityOperator d) (τ : L →+* ℂ) (reduction_parameter_condition : Fin s → TensorDensityOperator d),
      (∀ q : Nat.Primes, Over (w q) q ∧ complement_jacobian ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧ (∀ a, (H q a).valuation_weight_bound) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, place_automorphism_condition (w q) γ ∧ ContinuousAutomorphismLift ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H q a).perm = π)) ∧
      complement_jacobian ζ (fun i => σ i x₀) g reduction_parameter_condition ≠ 0 ∧ (∀ a, (reduction_parameter_condition a).perm = 1 ∧ (reduction_parameter_condition a).valuation_weight_bound) ∧
      s * (AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-exists_invariant_of_bounded_degree (w q) q (complement_jacobian ζ (fun i => σ i x₀) g (H q)) -
          local_tensor_height ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (complement_jacobian ζ (fun i => σ i x₀) g reduction_parameter_condition)‖

def tensor_value_fixed_by_lift : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (b : TensorDensityOperator d),
    IsPrimitiveRoot ζ d.factorial → b.valuation_weight_bound → ContinuousAutomorphismLift ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (TensorDensityOperator d)

abbrev frame_family_type (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ TensorDensityOperator d ⊕ TensorDensityOperator d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure SeparatingTraceRealization {s : ℕ} {Φ B : Type} (𝓜 : ProjectiveImageCriterion Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  statement_proved_2 : 𝓜.PolynomialTraceRealization Empty.elim
  ne : normalized_residue_map Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (normalized_residue_map Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (normalized_residue_map Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (normalized_residue_map Empty.elim fun i => (t i : L))).Splits
  root : residue_weighted_subobject Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def uniform_arithmetic_bounds_1 (d : ℕ) (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : ProjectiveImageCriterion Empty s (frame_family_type d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → IntegralFieldRealization L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → projective_model_bound X b 𝓜 → intertwining_operator_comparison b m * Real.log X ≤ J → SeparatingTraceRealization 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (exists_invariant_of_bounded_degree (w q) q (𝓜.val Empty.elim t ϑ (𝓜.normalized_coordinate_ratio (β q))) -
        𝓜.exi_112 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.normalized_coordinate_ratio βi))‖ →
    Bou_100 (exists_integral_lift_of_integer b) m J t

def dedekind_number_field_condition_50 : Prop :=
  arithmetic_dedekind_domain_condition → ∀ d, ∃ (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ), ∀ G : ℕ → ℕ, (∀ b, exists_integral_lift_of_integer b ≤ G b) → uniform_arithmetic_bounds_1 d G intertwining_operator_comparison

def projective_coefficient_polynomial {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def bounded_field_coordinates (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ projective_point_field_condition X κ H ∧ aeval t H = 0

structure RationalShadowApproximation (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scale_ne_zero_and_abs_le : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  equation_spec : ∀ i, (eqn i).Monic ∧ bounded_integral_polynomial X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def RationalShadowApproximation.exists_embedding_tensor_retraction {X b s r d : ℕ} {a : Fin d → ℚ} (S : RationalShadowApproximation X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def sequence_predicate_principle (P : (ℕ → ℕ) → Prop) : Prop := ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def is_number_ring_bound (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : RationalShadowApproximation X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    bounded_field_coordinates X b S.exists_embedding_tensor_retraction → Nonempty (RationalShadowApproximation X (G b) s (r + 1) a)

def growth_function_condition_1 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    RationalShadowApproximation X b 0 d (projective_coefficient_polynomial d x₀) → AbcStatement_1.ht x₀ < G b * Real.log X

def prime_ideal_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement_1.ht x₀ →
    ∀ i, Height.logHeight₁ (S.exists_embedding_tensor_retraction i) ≤ G b * AbcStatement_1.ht x₀

def growth_majorant_condition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S₀ : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    bounded_field_coordinates X (G b) S₀.exists_embedding_tensor_retraction ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s)) (𝓜 : ProjectiveImageCriterion Empty s (frame_family_type d s S) S),
      projective_model_bound X (G b) 𝓜 ∧ SeparatingTraceRealization 𝓜 (G b) S₀.exists_embedding_tensor_retraction L ϑ ∧ DifferentialCoordinateSystem ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → TensorDensityOperator d, complement_jacobian ζ (fun i => σ i x₀) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.exists_embedding_tensor_retraction ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.exists_embedding_tensor_retraction ϑ (𝓜.normalized_coordinate_ratio β) * complement_jacobian ζ (fun i => σ i x₀) g H) ^ 2 = 1

def shadow_and_coordinate_bounds_mono : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : RationalShadowApproximation X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : RationalShadowApproximation X' b' s r a, S'.exists_embedding_tensor_retraction = S.exists_embedding_tensor_retraction) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → bounded_field_coordinates X κ t → bounded_field_coordinates X' κ' t

def recursive_bound_with_fourfold_iterate (G : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => intertwining_operator_comparison (G b) (2 * recursive_bound_with_fourfold_iterate G intertwining_operator_comparison s (G^[4] b)) + 4 * recursive_bound_with_fourfold_iterate G intertwining_operator_comparison s (G^[4] b) +
      2 * G (G b)

def iterated_degree_bound_2 (G : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := recursive_bound_with_fourfold_iterate G intertwining_operator_comparison d (d + 2 * n + 5)

def uniform_growth_estimate : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    is_number_ring_bound G → growth_function_condition_1 G → prime_ideal_growth_condition G → growth_majorant_condition G → uniform_arithmetic_bounds_1 d G intertwining_operator_comparison → complement_jacobian_log_estimate → tensor_value_fixed_by_lift → shadow_and_coordinate_bounds_mono →
    ∀ n : ℕ, AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (iterated_degree_bound_2 G intertwining_operator_comparison d n)

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
