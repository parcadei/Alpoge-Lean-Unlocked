import P.WittCoordinateLift_M74841
import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith w_arith.exists_symplectic_action_with_shift.Core MvPolynomial NumberField IsDedekindDomain

def coefficient_height {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def projective_point_field_condition (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ coefficient_height P ≤ X ^ b

def bounded_integral_polynomial (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, projective_point_field_condition X b (q.coeff k)

def projective_model_bound (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : ProjectiveImageCriterion Empty s Φ B) : Prop :=
  projective_point_field_condition X b 𝓜.dl ∧ bounded_integral_polynomial X b 𝓜.W ∧ (∀ f, bounded_integral_polynomial X b (𝓜.el f) ∧ bounded_integral_polynomial X b (𝓜.mp f)) ∧ ∀ β,
      projective_point_field_condition X b (𝓜.P β)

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
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * coordinate_transform_triple b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def TensorDensityOperator.val (b : TensorDensityOperator d) : L := b.exists_valuation_adapted_coordinates ζ x ^ d.factorial

def TensorDensityOperator.prime_factors_at_chart (b : TensorDensityOperator d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.eventual_galois_of_transcendence_basis : ℕ)) * triple_transform b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)

def complement_jacobian (H : Fin s → TensorDensityOperator d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).exists_valuation_adapted_coordinates ζ x) • (H a).prime_factors_at_chart ζ x g).det

structure DifferentialCoordinateSystem : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  adapted_coordinates_ne_zero : ∀ b : TensorDensityOperator d, b.prime_factors_at_chart ζ x g ≠ 0 → b.exists_valuation_adapted_coordinates ζ x ≠ 0

def ContinuousAutomorphismLift [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section MarkedSubalgebraFamily
variable {L : Type} [Field L] [NumberField L]

def local_tensor_height {d s : ℕ} (ζ : L) (x : Fin d → L) (w : IntegralFieldRealization L) (H : Fin s → TensorDensityOperator d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).exists_valuation_adapted_coordinates ζ x) = 1 then 0 else 1

def place_automorphism_condition (w : IntegralFieldRealization L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  preserves_valuation_subring w γ ∧ ∀ h, preserves_valuation_subring w h → h ∈ Subgroup.zpowers γ

end MarkedSubalgebraFamily

def complement_jacobian_log_estimate : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → DifferentialCoordinateSystem ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → IntegralFieldRealization L) (H : Nat.Primes → Fin s → TensorDensityOperator d) (τ : L →+* ℂ)
        (reduction_parameter_condition : Fin s → TensorDensityOperator d),
      (∀ q : Nat.Primes, Over (w q) q ∧ complement_jacobian ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).valuation_weight_bound) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, place_automorphism_condition (w q) γ ∧ ContinuousAutomorphismLift ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      complement_jacobian ζ (fun i => σ i x₀) g reduction_parameter_condition ≠ 0 ∧ (∀ a, (reduction_parameter_condition a).perm = 1 ∧ (reduction_parameter_condition a).valuation_weight_bound) ∧
      s * (AbcStatement_1.ht x₀ - AbcStatement_1.logarithmicRadical_1 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-exists_invariant_of_bounded_degree (w q) q (complement_jacobian ζ (fun i => σ i x₀) g (H q)) -
          local_tensor_height ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (complement_jacobian ζ (fun i => σ i x₀) g reduction_parameter_condition)‖

def tensor_value_fixed_by_lift : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : TensorDensityOperator d),
    IsPrimitiveRoot ζ d.factorial → b.valuation_weight_bound → ContinuousAutomorphismLift ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (TensorDensityOperator d)

abbrev frame_family_type (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ TensorDensityOperator d ⊕ TensorDensityOperator d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure SeparatingTraceRealization {s : ℕ} {Φ B : Type} (𝓜 : ProjectiveImageCriterion Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  statement_proved_2 : 𝓜.PolynomialTraceRealization Empty.elim
  ne : normalized_residue_map Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (normalized_residue_map Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (normalized_residue_map Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (normalized_residue_map Empty.elim fun i => (t i : L))).Splits
  root : residue_weighted_subobject Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def uniform_arithmetic_bounds_1 (d : ℕ) (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : ProjectiveImageCriterion Empty s (frame_family_type d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → IntegralFieldRealization L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → projective_model_bound X b 𝓜 → intertwining_operator_comparison b m * Real.log X ≤ J →
        SeparatingTraceRealization 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        mem_and_fixed_by_compatible_automorphisms (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (exists_invariant_of_bounded_degree (w q) q (𝓜.val Empty.elim t ϑ (𝓜.normalized_coordinate_ratio (β q))) -
        𝓜.exi_112 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.normalized_coordinate_ratio βi))‖ →
    Bou_100 (exists_integral_lift_of_integer b) m J t

def projective_coefficient_polynomial {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def bounded_field_coordinates (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ projective_point_field_condition X κ H ∧ aeval t H = 0

structure RationalShadowApproximation (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scale_ne_zero_and_abs_le : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  equation_spec : ∀ i, (eqn i).Monic ∧ bounded_integral_polynomial X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def RationalShadowApproximation.exists_embedding_tensor_retraction {X b s r d : ℕ} {a : Fin d → ℚ} (S : RationalShadowApproximation X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def prime_ideal_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement_1.ht x₀ →
    ∀ i, Height.logHeight₁ (S.exists_embedding_tensor_retraction i) ≤ G b * AbcStatement_1.ht x₀

def growth_majorant_condition (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : RationalShadowApproximation X b s r (projective_coefficient_polynomial d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    bounded_field_coordinates X (G b) S₀.exists_embedding_tensor_retraction ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : ProjectiveImageCriterion Empty s (frame_family_type d s S) S),
      projective_model_bound X (G b) 𝓜 ∧ SeparatingTraceRealization 𝓜 (G b) S₀.exists_embedding_tensor_retraction L ϑ ∧ DifferentialCoordinateSystem ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → TensorDensityOperator d, complement_jacobian ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.exists_embedding_tensor_retraction ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.exists_embedding_tensor_retraction ϑ (𝓜.normalized_coordinate_ratio β) * complement_jacobian ζ (fun i => σ i x₀) g H) ^ 2 = 1

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

end

end

section

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem nat_pow_le_pow_of_le {X X' b b' : ℕ} (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_loc_12064 b')

theorem projective_point_field_condition.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : projective_point_field_condition X b P) (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X') (hb : b ≤ b') : projective_point_field_condition X' b' P :=
  ⟨h.1.trans hb, h.2.trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩

theorem bounded_integral_polynomial.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : bounded_integral_polynomial X b q) (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hb : b ≤ b') : bounded_integral_polynomial X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_loc_12064 hb⟩

def RationalShadowApproximation.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : RationalShadowApproximation X b s r a) (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X')
    (hb : b ≤ b') : RationalShadowApproximation X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (nat_pow_le_pow_of_le hX h_loc_12064 hb),
    fun i j => (S.inv.2.2.2 i j).trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩
  scale := S.scale
  scale_ne_zero_and_abs_le := ⟨S.scale_ne_zero_and_abs_le.1, S.scale_ne_zero_and_abs_le.2.trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩
  eqn := S.eqn
  equation_spec := fun i => ⟨(S.equation_spec i).1, (S.equation_spec i).2.1.mono hX h_loc_12064 hb, (S.equation_spec i).2.2⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial IntermediateField

abbrev integral_parameter_space (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev extension_index_2 (s : ℕ) := FractionRing (integral_parameter_space s)
abbrev integral_index_type (s : ℕ) := AlgebraicClosure (extension_index_2 s)
abbrev extension_index (s : ℕ) := IntermediateField (extension_index_2 s) (integral_index_type s)

def extension_index_element {s : ℕ} (K : extension_index s) (i : Fin s) : K :=
  algebraMap (extension_index_2 s) K (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X i))

structure CoordinateDerivations {s : ℕ} (K : extension_index s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (extension_index_element K j) = if i = j then 1 else 0

def CoordinateDerivations.det {s : ℕ} {K : extension_index s} (𝒟 : CoordinateDerivations K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial

variable {σ : Type}

theorem coefficient_height_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coefficient_height P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  rw [coefficient_height_eq_sum_of_support_subset (support_add (p := P) (q := Q)),
    coefficient_height_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    coefficient_height_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem coefficient_height_neg (P : MvPolynomial σ ℤ) : coefficient_height (-P) = coefficient_height P := by
  simp [coefficient_height, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem coefficient_height_monomial_le (m : σ →₀ ℕ) (c : ℤ) : coefficient_height (monomial m c) = c.natAbs := by
  classical
  unfold coefficient_height
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem coefficient_height_zero : coefficient_height (0 : MvPolynomial σ ℤ) = 0 := by simp [coefficient_height]

theorem coefficient_height_one : coefficient_height (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coefficient_height_monomial_le]; rfl

theorem coefficient_height_sum_le_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_height (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coefficient_height (f j) := by
  classical
  refine Finset.induction_on s (by simp [coefficient_height_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coefficient_height_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_height_mul_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P * Q) ≤ coefficient_height P * coefficient_height Q := by
  calc coefficient_height (P * Q)
      = coefficient_height (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, coefficient_height (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        coefficient_height_sum_le_2 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coefficient_height_sum_le_2 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => coefficient_height_monomial_le _ _))
    _ = coefficient_height P * coefficient_height Q := by
        unfold coefficient_height
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem coefficient_height_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : coefficient_height (P ^ k) ≤ coefficient_height P ^ k := by
  induction k with
  | zero => simp [coefficient_height_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coefficient_height_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_height (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coefficient_height (f j) := by
  classical
  refine Finset.induction_on s (by simp [coefficient_height_one]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem monomial_substitution_degree_and_height {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, projective_point_field_condition X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      coefficient_height (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have height_bound_prod : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have exists_weighted_homogeneous_monic_relation : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [height_bound_prod, exists_weighted_homogeneous_monic_relation]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (coefficient_height_mul_le _ _).trans ?_
    rw [C_apply, coefficient_height_monomial_le]
    refine Nat.mul_le_mul_left _ ((coefficient_height_prod_le _ _).trans ?_)
    calc ∏ i ∈ m.support, coefficient_height (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (coefficient_height_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition

def exists_finsupp_finite_place_exponents {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def ParameterFamilyControl : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      derivation_finset_prod (u f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (A f) ≤ derivation_finset_prod (a f) ∧ derivation_finset_prod (B f) ≤ derivation_finset_prod b ∧ derivation_finset_prod (lam f) ≤ derivation_finset_prod (a f) ∧
               derivation_finset_prod (mu f) ≤ derivation_finset_prod b + derivation_finset_prod (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, derivation_finset_prod (u f)
abbrev IndependentTriple (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def compare_compatible_matrix_images (σ ν : Type) (T : Finset φ) : MvPolynomial (IndependentTriple σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

end

end
