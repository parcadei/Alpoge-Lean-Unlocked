import P.PlaceEstimateOfExtensionLaws_M95354

noncomputable section
namespace w_arith.HeightOneArithmetic
open NumberField Module TopologicalSpace w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

section
variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k}

structure Data_1 (K D A : V.CartierDivisor) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.PolynomialReconstructionConditions q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.Pol_100 g
  form : K.is_admissible_volume_form (φ • plucker_coordinates atlas.τ) ∧ Alg_102 g atlas.τ φ
  equations : ∀ i, atlas.IntegralMonicRelation g K i (κ i) ∧ atlas.IntegralMonicRelation g D i (h i) ∧ atlas.IntegralMonicRelation g A i (a i)
  sections : A.divisor_coordinate_condition m σ ∧ m ≤ g ∧ ∀ l, Alg_102 g atlas.τ (σ l)

variable {K D A : V.CartierDivisor} {g : ℕ}

def Data_1.exists_nonzero_poly_vanishing_on_exceptional (Δ : Data_1 K D A g) (e : ℕ) : Set V.X :=
  K.log_has_finite_support_of_finite_ne_one ∪ D.log_has_finite_support_of_finite_ne_one ∪ A.log_has_finite_support_of_finite_ne_one ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ is_unit_at x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ Bounded_1 e H ∧ ¬ is_unit_at x (MvPolynomial.aeval Δ.atlas.τ H)})

def Data_1.vojta_estimate_condition (Δ : Data_1 K D A g) (e : ℕ) (ε : ℝ) (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model) (N : ℕ+) : Prop :=
  local_divisor_section_condition Δ.atlas K Δ.κ h_loc_24946 (counting_profile_condition_factorial e) N ∧ local_divisor_section_condition Δ.atlas D Δ.h number_field_log_bound (counting_profile_condition_factorial e) N ∧
    local_divisor_section_condition Δ.atlas A Δ.a legendre_parameter (counting_profile_condition_factorial e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Δ.exists_nonzero_poly_vanishing_on_exceptional e →
      -Real.log (N : ℕ) ≤ legendre_parameter.height_1 P / finrank ℚ k)

def vojta_point_inequality (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model) (S : Finset (Place_1 k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.FieldValuedPoint F) (err : ℝ) : Prop :=
  h_loc_24946.height_1 P / finrank ℚ k + number_field_log_bound.height_1 P / finrank ℚ k ≤
    number_field_log_bound.ideal_sheaf_height P S / finrank ℚ k + ε * (legendre_parameter.height_1 P / finrank ℚ k) + err

def vojta_place_constant (S : Finset (Place_1 k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.log_residue_norm)
end

def vojta_field_constant (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def vojta_bound_condition_1 (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K D A : V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → D.vojta_conjecture_for_places → A.projective_measure_condition → (∃ g, Nonempty (Data_1 K D A g)) ∧ ∀ (g : ℕ) (Δ : Data_1 K D A g),
  (∀ e, IsClosed (Δ.exists_nonzero_poly_vanishing_on_exceptional e) ∧ Δ.exists_nonzero_poly_vanishing_on_exceptional e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ h_loc_24946 number_field_log_bound legendre_parameter : V.local_model,
    (K.divisor_place_condition h_loc_24946 → D.divisor_place_condition number_field_log_bound → A.divisor_place_condition legendre_parameter → ∃ N, Δ.vojta_estimate_condition (G g) ε h_loc_24946 number_field_log_bound legendre_parameter N) ∧
  ∀ N, Δ.vojta_estimate_condition (G g) ε h_loc_24946 number_field_log_bound legendre_parameter N →
    ∀ (S : Finset (Place_1 k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (B : ℕ),
      P.pt ∉ Δ.exists_nonzero_poly_vanishing_on_exceptional (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        vojta_point_inequality h_loc_24946 number_field_log_bound legendre_parameter S ε P (vojta_field_constant F + (B + vojta_place_constant S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → vojta_point_inequality h_loc_24946 number_field_log_bound legendre_parameter S ε P
        (2 ^ B * (B + vojta_place_constant S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + vojta_field_constant F)))

def vojta_conjecture_1 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K D A : V.CartierDivisor),
    K.ExponentialIntegrabilityBounds → D.vojta_conjecture_for_places → A.projective_measure_condition → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.log_has_finite_support_of_finite_ne_one ∪ D.log_has_finite_support_of_finite_ne_one ∪ A.log_has_finite_support_of_finite_ne_one ⊆ Z ∧
    ∀ (S : Finset (Place_1 k)) (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model),
      K.divisor_place_condition h_loc_24946 → D.divisor_place_condition number_field_log_bound → A.divisor_place_condition legendre_parameter → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
      vojta_point_inequality h_loc_24946 number_field_log_bound legendre_parameter S ε P (vojta_field_constant F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.log_has_finite_support_of_finite_ne_one ∪ D.log_has_finite_support_of_finite_ne_one ∪ A.log_has_finite_support_of_finite_ne_one ⊆ Z ∧
    ∀ (S : Finset (Place_1 k)) (h_loc_24946 number_field_log_bound legendre_parameter : V.local_model),
      K.divisor_place_condition h_loc_24946 → D.divisor_place_condition number_field_log_bound → A.divisor_place_condition legendre_parameter → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Z →
      vojta_point_inequality h_loc_24946 number_field_log_bound legendre_parameter S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + vojta_field_constant F))

end w_arith.HeightOneArithmetic
