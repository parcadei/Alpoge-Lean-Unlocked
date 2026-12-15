module
public import P.PolynomialSizeBounds_M88090
public import P.Tower_M26075

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness

def effective_vojta_conjecture (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s) (K A : V.CartierDivisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Pol_100 g →
    K.is_admissible_volume_form (φ • ProperIntegralVariety.plucker_coordinates 𝒜.τ) → Alg_102 g 𝒜.τ φ → (∀ i, 𝒜.IntegralMonicRelation g K i (κ i)) →
    A.divisor_coordinate_condition m σ → m ≤ g → (∀ l, Alg_102 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IntegralMonicRelation g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional_1 (e g j (finrank ℚ F)) (P.value_1 ∘ 𝒜.τ) ∨
    ∀ (c : Place_1 F → Fin (q + 1)) (T : Finset (Place_1 F)) (D : T → V.CartierDivisor) (h : T → V.K),
      (∀ w, 𝒜.local_reconstruction_condition P w (c w)) → (∀ w, (D w).vojta_conjecture_for_places ∧ 𝒜.IntegralMonicRelation g (D w) (c w) (h w)) →
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value_1 (h w))) - w.1.log_residue_norm) ≤
        1 / (j + 1) * (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

theorem effective_vojta_conjecture.vojta_bounds_diagonal {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h : effective_vojta_conjecture e err) :
    uniform_error_condition (fun g => e g g) fun g => err g g := fun g => h g g

def vojta_index_bound (b j : ℕ) : ℕ := AbcStatement_1.tower_1 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

def effective_vojta_with_index_bound : Prop := effective_vojta_conjecture (fun g j d => vojta_index_bound (g + d) j) fun g j d L => L + vojta_index_bound (g + d) j

end w_arith.V.number_field_polynomial_2
