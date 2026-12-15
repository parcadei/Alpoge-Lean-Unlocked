import P.ArithmeticBoundConditionAckermann_M34430
import P.DifferentialMembershipIff_M04459
import P.OfIntegerRingCondition_M45062

namespace AbelianSetting_1

open NumberField Module AbelianVariety_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.Neron_1 CategoryTheory AlgebraicGeometry

def AbelianVariety_1.local_reduction_of_derivative_bound {K : Type} [Field K] (A : AbelianVariety_1 K) : w_arith.AbelianHeights_1.AbelianVariety_1 K :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

def abelian_height_model_condition (c : ℕ → ℕ → ℕ) (p : ∀ (K : Type) [Field K] [NumberField K] (A : w_arith.AbelianHeights_1.AbelianVariety_1 K),
    w_arith.AbelianHeights_1.AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim → ℝ → Prop) : Prop :=
  field_family_relation_condition c fun {K _ A} P q C => A.relative_dimension_eq_one ≠ 0 → IsDense (hom_polynomial_submodule P) →
    ∀ m : w_arith.AbelianHeights_1.AffineFunctionFieldModel K A.local_reduction_of_derivative_bound.coordinate_field_of_two_families A.local_reduction_of_derivative_bound.dim, m.Regular_1 →
      ∃ H ≤ C * (1 + Real.log |(discr K : ℝ)|) * q, p K A.local_reduction_of_derivative_bound m H

theorem AbelianVariety_1.iterated_derivative_bound.local_reduction_of_derivative_bound {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {w} (h : A.iterated_derivative_bound w) :
    A.local_reduction_of_derivative_bound.local_reduction_condition_2 w := fun γ hγ ⟨p, _, e, a, b⟩ n P hn o =>
  Additive.toMul.injective (Over.OverMorphism.ext
    ((((differential_membership_iff.1 K).2 A).2.1 w).1 h p e { γ with commutes' := hγ } n P.toMul a b hn o))

theorem log_bound_of_rescaled_constant {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} {p} (reduction_of_canonical_height_hypotheses : binary_growth_condition c) (h : uniform_height_conjecture C p)
    {c' : ℕ → ℕ → ℕ} (e : ∀ g d, c' g d = (g + 1 + C g 0 d) * c g d) : abelian_height_model_condition c' p := by
  obtain rfl : c' = _ := funext₂ e
  intro K _ A m X P q hq g₀ dense f hf
  obtain ⟨S, good, sum⟩ := reduction_of_canonical_height_hypotheses K A m X P q hq g₀ dense
  refine ⟨_, ?_, h 0 K A.local_reduction_of_derivative_bound S (fun w hw => (good w hw).local_reduction_of_derivative_bound) f hf⟩
  change (A.relative_dimension_eq_one / 2 + _ : ℝ) * _ + C A.relative_dimension_eq_one 0 _ ≤ _
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self (add_nonneg s₀ D₀) d₁
  have low := div_nonneg (add_nonneg s₀ D₀) (zero_le_one.trans d₁)
  push_cast
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize ∑ w ∈ S, Real.log _ = s at s₀ sum le
  generalize Real.log _ = D at D₀ le
  have g₁ := Nat.cast_nonneg (α := ℝ) A.relative_dimension_eq_one
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.relative_dimension_eq_one 0 (finrank ℚ K))
  have key : 1 + t ≤ (1 + D) * (c A.relative_dimension_eq_one (finrank ℚ K) * q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg (add_nonneg g₁ zero_le_one) C₀)]

def combined_degree_bound_4 (g d : ℕ) : ℕ := (g + 1 + _root_.ack 28 (g + d + 5)) * _root_.ack 9 (g + d + 5)

def number_field_geometric_condition : Prop := abelian_height_model_condition combined_degree_bound_4 fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : w_arith.AbelianHeights_1.AbelianVariety_1 L') [Algebra A.coordinate_field_of_two_families A'.coordinate_field_of_two_families],
    w_arith.AbelianHeights_1.IsCompositum_1 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.coordinate_field_of_two_families A'.coordinate_field_of_two_families) →
      ∀ 𝒩 : SmoothSeparatedModel A' (𝓞 L'), 𝒩.lang_silverman_conjecture ∨ IsProper 𝒩.hom →
        model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form L' A'.coordinate_field_of_two_families)) H

def arithmetic_geometry_transfer : Prop :=
  abelian_height_model_condition combined_degree_bound_4 fun K _ _ _ m H => m.lang_silverman_constant ≤ ((finrank ℚ K * H : ℝ) : EReal)

theorem lang_silverman_ackermann_bounds.der_100 (h : lang_silverman_ackermann_bounds) : number_field_geometric_condition ∧ arithmetic_geometry_transfer :=
  ⟨log_bound_of_rescaled_constant h.2.2.1 w_arith.NatBounds.NaturalBounds.uniform_degree_condition_ackermann fun _ _ => by rw [combined_degree_bound_4, add_zero],
    log_bound_of_rescaled_constant h.2.2.1 w_arith.NatBounds.NaturalBounds.height_bound_condition_ackermann fun _ _ => by rw [combined_degree_bound_4, add_zero]⟩

end AbelianSetting_1
