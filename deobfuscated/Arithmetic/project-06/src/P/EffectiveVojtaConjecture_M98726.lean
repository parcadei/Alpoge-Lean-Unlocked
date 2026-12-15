module
public import P.ExplicitInequalities_M21140
public import P.Tower_M26075

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldNorms
open AbcStatement_1 AlgebraicGeometry NumberField Module TopologicalSpace w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ArithmeticValuations ProperIntegralVariety

def algebraic_iteration_bound (a j : ℕ) : ℕ := tower_1 3 ((j + 2) ^ tower_1 2 (10 ^ 11 * (a + 1) ^ 2))

def genus_tower_bound (g : ℕ) : ℕ := tower_1 6 (10 ^ 12 * (g + 1) ^ 2)

def effective_vojta_conjecture (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s) (K A : V.CartierDivisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Pol_100 g →
    K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ) → Alg_102 g 𝒜.τ φ → (∀ i, 𝒜.IntegralMonicRelation g K i (κ i)) →
    A.divisor_coordinate_condition m σ → m ≤ g → (∀ l, Alg_102 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IntegralMonicRelation g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional_1 (e g n (finrank ℚ F)) (P.value_1 ∘ 𝒜.τ) ∨
    ∀ (b : Place_1 F → Fin (q + 1)) (T : Finset (Place_1 F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.local_reconstruction_condition P w (b w)) → (∀ w, complex_curve_relation (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ regular_on_affine_open (Y w) (𝒜.U (b w)) (h w) ∧ regular_on_affine_open (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, Alg_102 g 𝒜.τ (h w i) ∧ Alg_102 g 𝒜.τ (j w i)) →
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value_1 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value_1 (j w i))) - w.1.log_residue_norm) ≤
        1 / (n + 1) * (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (a (b w))))) +
          err g n (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def effective_vojta_with_index_bound : Prop := effective_vojta_conjecture (fun g n d => algebraic_iteration_bound (g + d) n) fun g n d L => L + algebraic_iteration_bound (g + d) n

def effective_vojta_with_iteration_bound : Prop := effective_vojta_conjecture (fun g n _ => algebraic_iteration_bound g n) fun g n d L =>
  algebraic_iteration_bound g n * (d * (1 + Real.log d) ^ algebraic_iteration_bound g n + L)

def effective_vojta_height_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.ExponentialIntegrabilityBounds → A.projective_measure_condition → (∀ i, complex_curve_relation (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (h_loc_24946 legendre_parameter : V.local_model) (prime_exponent has_lift : Fin p → V.local_model),
    K.divisor_place_condition h_loc_24946 → A.divisor_place_condition legendre_parameter → (∀ i, divisor_place_condition (Y i) (prime_exponent i)) →
    (∀ i, divisor_place_condition (W i) (has_lift i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Z →
    ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
      h_loc_24946.height_1 P + (∑ w : T, ((c (j w) : ℝ) * prime_exponent (j w) F P w - has_lift (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤
        ε * legendre_parameter.height_1 P + C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

end w_arith.NumberFieldNorms
