module
public import P.FiniteArithmeticCondition_M47823
public import P.EffectiveResolutionBounds_M80188

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
def iterated_degree_bound_2 : ℕ → ℕ := V.EffectiveForm_1.jump_1^[2] V.EffectiveHeightBounds.field_computation_bound
def field_computation_bound_1 : ℕ → ℕ := V.EffectiveForm_1.jump_1^[2] V.EffectiveHeightBounds.field_computation_bound_1
def counting_profile_condition_factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end w_arith.MonotoneChainCompleteness

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open NumberField Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

namespace ProperIntegralVariety
variable {k : Type} [Field k] [NumberField k] (V : ProperIntegralVariety k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure PolynomialReconstructionConditions (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  exists_derivation_test_family : ∀ i, HomogeneousVanishingPoint (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  local_ratio_and_ne_zero : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def PolynomialReconstructionConditions.τ (𝒜 : V.PolynomialReconstructionConditions q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def PolynomialReconstructionConditions.Pol_100 (𝒜 : V.PolynomialReconstructionConditions q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, Alg_102 g 𝒜.τ (𝒜.t i j)

def PolynomialReconstructionConditions.IntegralMonicRelation (𝒜 : V.PolynomialReconstructionConditions q s) (g : ℕ) (D : V.CartierDivisor) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.regular_on_affine (𝒜.U i) f ∧ Alg_102 g 𝒜.τ f

def PolynomialReconstructionConditions.local_reconstruction_condition (𝒜 : V.PolynomialReconstructionConditions q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.value_1 (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ B

def CartierDivisor.divisor_coordinate_condition (A : V.CartierDivisor) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.Wei_100 m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end ProperIntegralVariety

def uniform_error_condition (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s) (K A : V.CartierDivisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Pol_100 g →
    K.is_admissible_volume_form (φ • ProperIntegralVariety.plucker_coordinates 𝒜.τ) → Alg_102 g 𝒜.τ φ → (∀ i, 𝒜.IntegralMonicRelation g K i (κ i)) →
    A.divisor_coordinate_condition m σ → m ≤ g → (∀ l, Alg_102 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IntegralMonicRelation g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional_1 (e g (finrank ℚ F)) (P.value_1 ∘ 𝒜.τ) ∨
    ∀ (c : Place_1 F → Fin (q + 1)) (T : Finset (Place_1 F)) (D : T → V.CartierDivisor) (h : T → V.K),
      (∀ w, 𝒜.local_reconstruction_condition P w (c w)) → (∀ w, (D w).vojta_conjecture_for_places ∧ 𝒜.IntegralMonicRelation g (D w) (c w) (h w)) →
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value_1 (h w))) - w.1.log_residue_norm) ≤
        1 / (g + 1) * (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def vojta_bound_condition_2 : Prop := uniform_error_condition (faltings_coset_bound G) fun g d L => L + G (g + d)
def vojta_height_condition : Prop := uniform_error_condition (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def vojta_conjecture : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s), 𝒜.Pol_100 g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional_1 (G g) (P.value_1 ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.local_reconstruction_condition P w i → ∀ j, w.norm (P.value_1 (𝒜.t i j)) ≤ w.bound (counting_profile_condition_factorial (G g))

def ExplicitInequalities_1 : Prop := (Computable iterated_degree_bound_2 ∧ vojta_bound_condition_2 iterated_degree_bound_2) ∧
  Computable field_computation_bound_1 ∧ vojta_height_condition field_computation_bound_1 ∧ vojta_conjecture field_computation_bound_1

end w_arith.MonotoneChainCompleteness
