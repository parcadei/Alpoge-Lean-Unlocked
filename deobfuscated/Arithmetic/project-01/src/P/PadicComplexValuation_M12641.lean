import P.FieldRangeLeOfRatiosGenerate_M91080
import P.FieldRangeLeOfRatiosGenerate_M73263
import P.ExistsCongruentLiftOfSmallCoordinates_M95189
import P.ExistsUniformValuationBoundOfIsAlgebra_M87700
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1 RationalUltrascale)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition polynomial_system_over_subfield intermediate_field_polynomial_condition_5 analytic_derivative_condition_10)
noncomputable section

structure ModularDivisibilityData (δ n : ℕ) : Type 1 where
  K : Type
  [exists_bounded_conjugate_fields : Field K]
  [exists_extension_matrix_data : NumberField K]
  f : ProjectiveEndomorphismData K δ
  σ : K →+* base_field
  (D J : ℕ)
  C : DifferentialEliminationSequence f σ n D (n * (finrank ℚ K * D) ^ n) (3 * J)
  g : GL (Fin 3) base_field
  (U τ : ℝ)
  exi_138 : n * D ^ n ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : Flat f σ g U
  low : ∀ j ≤ 3 * J, wit_100 τ (C.X j)
  reduction_of_canonical_height_hypotheses : ¬ ∃ g', Flat f σ g' (n * (D : ℝ) ^ n * (τ + U / (δ : ℝ) ^ J))
attribute [instance] ModularDivisibilityData.exists_bounded_conjugate_fields ModularDivisibilityData.exists_extension_matrix_data
structure UltrafilterSpecialization (δ : ℕ) : Type 1 where
  two : 2 ≤ δ
  d : ∀ n, ModularDivisibilityData δ n
  j₀ : ℕ → ℕ
  exists_group_factorization : ∀ i, ∀ᶠ n in root_coroot_span, i ≤ j₀ n ∧ j₀ n + i ≤ 2 * (d n).J ∧ (d n).C.m (j₀ n + i) ≤ δ * (d n).C.m (j₀ n)

abbrev scaled_from_cols_weight_le : RationalUltrascale := ⟨ℕ, hyperfilter ℕ, fun n => n,
  tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)⟩
abbrev Q : Type := scaled_from_cols_weight_le.Q
instance : Algebra base_field Q := (fun σ : RationalUltrascale => (inferInstance : Algebra base_field σ.Q)) scaled_from_cols_weight_le
def has_bounded_valuation_representation (D : ℕ → ℕ) (w : ℕ → ℝ) (a : Q) : Prop := ∃ c : ℕ, ∀ᶠ n in root_coroot_span, affineHeight_1 ![1, exists_finite_level_representatives a n] ≤ c * (D n : ℝ) ^ c * w n
def weighted_product_bound (D : ℕ → ℕ) (w : ℕ → ℝ) : Subfield Q := Subfield.closure {a | has_bounded_valuation_representation D w a}
abbrev scaled_corrections_mem_valuation_subring : Type := Projectivization base_field (Fin 2 → base_field)
abbrev PadicComplexValuation : Type := Germ root_coroot_span scaled_corrections_mem_valuation_subring
def PadicComplexValuation.at (a : PadicComplexValuation) (n : ℕ) : scaled_corrections_mem_valuation_subring := exists_finite_level_representatives a n
def parameter_pair_condition (G : GeneratedDegreeBound base_field 1) (t : Fin 2 → base_field) : Prop := eval t G = 0 ∧ ∀ i, eval t (pderiv i G) = 0

namespace UltrafilterSpecialization
variable {δ : ℕ} (S : UltrafilterSpecialization δ)
def norm_kronecker_eq_mul (n : ℕ) (j : ℤ) : ℕ := (S.j₀ n + j).toNat
def m (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.m (S.norm_kronecker_eq_mul n j)
def ι (n : ℕ) (j : ℤ) (i : Fin 3) : GeneratedDegreeBound base_field 1 := map (S.d n).σ (((S.d n).C.C (S.norm_kronecker_eq_mul n j)).ι i)
def com_109 : Subfield Q := Subfield.closure {a | ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n ∈ (S.d n).σ.range}
abbrev extended_coordinate_values : Type := algebraicClosure S.com_109 Q
instance : IsAlgClosed S.extended_coordinate_values := (algebraicClosure.isAlgClosure S.com_109 Q).isAlgClosed
def exists_adic_lifting_threshold : Subfield S.extended_coordinate_values :=
  (weighted_product_bound (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J).comap (algebraMap S.extended_coordinate_values Q)
def smooth_mollifier_commutator_deriv_bound {τ : Type} (n : ℕ) (A : MvPolynomial τ S.extended_coordinate_values) : MvPolynomial τ base_field := power_series_map_of_derivations n (map (algebraMap S.extended_coordinate_values Q) A)
def differential_comparison_condition (f : E291425.DifferentialLieComparison S.extended_coordinate_values 2) : Prop := f.d = δ ∧ ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (f.F i) = map (S.d n).σ ((S.d n).f.F i)
def Y (j : ℤ) : Set (polynomial_jacobian_condition_1 → S.extended_coordinate_values) := {z | ∀ᶠ n in root_coroot_span, ∃ t ∈ (S.d n).C.X (S.norm_kronecker_eq_mul n j),
  exi_110 n (fun i => (z i : Q)) = Sum.elim (field_range_le_of_ratios_generate (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)}
def p (j : ℤ) (a : PadicComplexValuation) (i : Fin 3) : Q := ((fun n => field_range_le_of_ratios_generate (S.ι n j) (a.at n).rep i : ℕ → base_field) : Q)
def φ (j : ℤ) (a : PadicComplexValuation) : PadicComplexValuation := ((fun n => Projectivization.mk base_field _
  ((((S.d n).C.φ (S.norm_kronecker_eq_mul n j)).map (S.d n).σ).arithmetic_action_ne_zero (a.at n).rep_nonzero) : ℕ → scaled_corrections_mem_valuation_subring) : PadicComplexValuation)
def N (j : ℤ) (s : Set PadicComplexValuation) : Prop :=
  ∀ c : ℕ, ∃ T : ℕ → Finset scaled_corrections_mem_valuation_subring, (∀ᶠ n in root_coroot_span, c * (T n).card ≤ S.m n j) ∧ ∀ a ∈ s, ∀ᶠ n in root_coroot_span, a.at n ∈ T n
def Z₂ (j : ℤ) (A : GeneratedDegreeBound S.extended_coordinate_values 2) : Set PadicComplexValuation := {a | ∀ᶠ n in root_coroot_span, parameter_pair_condition (bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n A)) (a.at n).rep}
def field_extension_condition_6 : Prop := Tendsto (fun n => S.m n 0) root_coroot_span atTop
end UltrafilterSpecialization

def holds_for_admissible_forms (P : ∀ {δ : ℕ} (S : UltrafilterSpecialization δ), E291425.DifferentialLieComparison S.extended_coordinate_values 2 → Prop) : Prop := ∀ δ (S : UltrafilterSpecialization δ) f, S.differential_comparison_condition f → P S f

def arithmetic_polynomial_system_2 : Prop := ∀ δ, 2 ≤ δ → (∀ n, Nonempty (ModularDivisibilityData δ n)) → ∃ (S : UltrafilterSpecialization δ) (f : E291425.DifferentialLieComparison S.extended_coordinate_values 2), S.differential_comparison_condition f
def number_field_polynomial_height_condition_6 : Prop := holds_for_admissible_forms fun S f => filtered_span_condition S.exists_adic_lifting_threshold ∧ ¬ polynomial_system_over_subfield S.exists_adic_lifting_threshold f.d f.F
def algebraic_height_condition_2 : Prop := holds_for_admissible_forms fun S f => ∀ j, differential_locus_condition f (S.Y j)
def rational_trace : Prop := ∀ δ b, 2 ≤ δ → ∃ c : ℕ, ∀ n (d : ModularDivisibilityData δ n), c ≤ n → ∀ (q : GeneratedDegreeBound base_field 2) (H : ℝ) (j r : ℕ) (t : finite_coordinate_space base_field 1),
  CommonFormallyEtaleHypersurfaceChart q → q.totalDegree ≤ b → (∀ y, eval (d.g.1 *ᵥ y) q = 0 → eval (d.g.1 *ᵥ d.f.up d.σ y) q = 0) →
  affineHeight_1 (fun α : q.support => q.coeff α) ≤ H → r ≤ b → j + b ≤ 2 * d.J →
  eval (d.g.1 *ᵥ (d.f.up d.σ)^[r] ((d.C.C j).field_range_le_of_ratios_generate t)) q = 0 → affineHeight_1 t ≤ c * (d.D : ℝ) ^ c * (d.τ + (d.U + H) / (δ : ℝ) ^ d.J)
def number_field_coordinate_condition_1 : Prop := holds_for_admissible_forms fun S f => cross_ratios_in_subfield f S.exists_adic_lifting_threshold (S.Y 0)
def admissible_form_differential_comparison_cases : Prop := holds_for_admissible_forms fun S f => (S.field_extension_condition_6 → LieGeneratingWeights (S.Y 0)) ∧ (¬ S.field_extension_condition_6 → ∃ b m ι q φ, DifferentialComparisonFamily f S.exists_adic_lifting_threshold b m ι q φ fun j => S.Y j)
def arithmetic_approximation_condition_1 : Prop := ∀ s : Finset Q, ∃ C : ℕ, ∀ (m : ℕ → ℕ) (ι : ℕ → Fin 3 → GeneratedDegreeBound base_field 1) (q : ℕ → GeneratedDegreeBound base_field 2),
  (∀ n, IntegralFieldRealization (m n) (ι n) (q n)) → Tendsto m root_coroot_span atTop → ∀ A : GeneratedDegreeBound Q 2, CommonFormallyEtaleHypersurfaceChart A → GeneratedFunctionAlgebra (Subfield.closure s) A →
  (∀ B, CommonFormallyEtaleHypersurfaceChart B → GeneratedFunctionAlgebra (Subfield.closure s) B → IsRelPrime A B → ∀ᶠ n in root_coroot_span, ∃ T : Finset scaled_corrections_mem_valuation_subring, T.card ≤ C * m n ∧
    ∀ a : scaled_corrections_mem_valuation_subring, eval (field_range_le_of_ratios_generate (ι n) a.rep) (power_series_map_of_derivations n A) = 0 → eval (field_range_le_of_ratios_generate (ι n) a.rep) (power_series_map_of_derivations n B) = 0 → a ∈ T) ∧
  (Squarefree A → ∀ᶠ n in root_coroot_span, ∃ T : Finset scaled_corrections_mem_valuation_subring, T.card ≤ C * m n ∧ ∀ a : scaled_corrections_mem_valuation_subring, parameter_pair_condition (bind₁ (ι n) (power_series_map_of_derivations n A)) a.rep → a ∈ T)
def arithmetic_polynomial_compatibility : Prop := holds_for_admissible_forms fun S f => S.field_extension_condition_6 → ∃ e, ProjectiveOrbitConditions f S.p S.φ e S.N S.Z₂
def field_complexity_condition : Prop := holds_for_admissible_forms fun S f => S.field_extension_condition_6 → ∃ O, RelativelyClosedPullbackField f {A | ∀ j, S.N j {a | aeval (S.p j a) A = 0}} O

def number_field_polynomial_condition_214 : Prop := ArithmeticPolynomial_2.binary_map_point_card_bound → algebraic_height_condition_2
def polynomial_height_estimate_5 : Prop := ratio_multiplier_intermediate_valuation_condition → rational_trace
def coefficient_height_condition_2 : Prop := polynomial_field_relation_condition_1 → intermediate_field_polynomial_condition_5 → analytic_derivative_condition_10 → rational_trace → number_field_coordinate_condition_1
def evaluation_height_condition : Prop := ratio_multiplier_intermediate_valuation_condition → algebraic_height_condition_2 → admissible_form_differential_comparison_cases
def polynomial_degree_bound_condition_4 : Prop := number_field_extension_condition_16 → ratio_multiplier_intermediate_valuation_condition → arithmetic_approximation_condition_1
def arithmetic_specialization_condition_19 : Prop := polynomial_field_relation_condition_1 → ratio_multiplier_intermediate_valuation_condition → arithmetic_approximation_condition_1 → arithmetic_polynomial_compatibility
def number_field_elimination_condition_5 : Prop := ratio_multiplier_intermediate_valuation_condition → field_complexity_condition

theorem polynomial_field_bound_of_height (w : arithmetic_polynomial_system_2) (e : number_field_polynomial_height_condition_6) (fx : algebraic_height_condition_2) (t : number_field_coordinate_condition_1) (b : admissible_form_differential_comparison_cases) (n : arithmetic_polynomial_compatibility) (s : field_complexity_condition) (h7 : no_independent_triple) (g : product_locus_dimension_bound_1) (p : differential_span_height_comparison)
    (abv_100 : not_weighted_action_of_rational_exponent) : rationality_condition := fun δ h2 => by
  by_contra h
  push Not at h
  obtain ⟨S, f, hf⟩ := w δ h2 fun n => by
    obtain ⟨K, _, _, f, σ, D, J, C, g, U, τ, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h n n
    exact ⟨⟨K, f, σ, D, J, C, g, U, τ, a1, ⟨a2, a3⟩, le_one_sub_inv_mul, iterate_two_pow_le_ack, fun ⟨g', h⟩ => iterate_ack_le_higher_ack g' h⟩⟩
  have d2 : 2 ≤ f.d := h2.trans_eq hf.1.symm
  obtain ⟨c, e⟩ := e δ S f hf
  by_cases u : S.field_extension_condition_6
  · obtain ⟨_, n⟩ := n δ S f hf u
    obtain ⟨_, s⟩ := s δ S f hf u
    exact e (h7 _ _ f d2 _ _ _ _ _ _ _ _ _ n s c ((b δ S f hf).1 u) (t δ S f hf) (fx δ S f hf 0))
  · obtain ⟨_, _, _, _, _, b⟩ := (b δ S f hf).2 u
    obtain ⟨Ω, _, _, _, _, _, _, _, _, g⟩ := g _ f d2 _ _ _ _ _ _ _ c b
    obtain ⟨_, p⟩ := p _ Ω f d2 _ _ _ _ _ _ _ g
    exact e (abv_100 _ Ω f d2 _ _ _ _ _ _ _ _ c g p)

end
end AlgebraicCoordinates_1.admissible_local_sections
