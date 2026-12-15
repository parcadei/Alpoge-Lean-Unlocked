import P.IterateCompLinearMap_M24064
import P.TowerConstants_M92445
import P.ValuationLevelCondition_M83698
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

def valuation_intermediate_condition_1 : Prop := ∀ (S : DerivationEmbeddingInvariance base_field) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (T : CompatibleThetaTower S Ω),
  (∀ β, operator_compatibility {u | ¬ T.FilteredValuationUnit u β}) ∨ ∃ s E m β, T.CentralizerChartConditions s E m β
def theta_tower_recursive_weight_bound : Prop := ∀ t, ∃ C : ℕ, ∀ (S : DerivationEmbeddingInvariance base_field) (x) (σ : RationalUltrascale) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω]
  (T : Tow_100 S x σ Ω), S.point_set_condition x → T.t = t → ∀ (u n : ℕ) (ι : Type) [Fintype ι] (a : ι → Ω), (∀ i, a i ∈ T.A u n) →
    σ.recursive_weight_bound (T.e.val ∘ a) ≤ C * n * σ.recursive_weight_bound (T.e.val ∘ T.w u)
def PowerSeriesFrobeniusLift : Prop := ∀ (S : DerivationEmbeddingInvariance base_field) (x) (σ : RationalUltrascale) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω]
  (T : Tow_100 S x σ Ω), S.point_set_condition x → (∀ β, operator_compatibility {u | ¬ T.FilteredValuationUnit u β}) → ∀ (l : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
    operator_compatibility {u | ¬ σ.auxiliary_quartic_bounds.mass {q | ∃ τ : Ω ≃ₐ[base_field] Ω, (∀ a ∈ T.bilinear_indexed_matrix u, τ a = a) ∧ ∃ a ∈ exists_intermediate_field_with_indep_generators (τ ∘ T.w (u + l)),
      T.e.val a ∉ σ.auxiliary_quartic_bounds.PeriodIsogenyData q} ≤ ε * σ.recursive_weight_bound (T.e.val ∘ T.w u)}
def theta_iterate_valuation_mass_lower_bound : Prop := ∀ (S : DerivationEmbeddingInvariance base_field) (x) (D), S.point_set_condition x → S.is_metric_interpolant D → Hom D → ¬ S.embedded_point_condition D → ∃ (i₁ : ℕ) (c : ℝ≥0∞), c ≠ 0 ∧
  ∀ (σ : RationalUltrascale) (n : σ.I → ℕ), σ.separates_subsets S.d n →
    (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.mem_of_iterate_smul_relation S x n) P = 0 → P ∈ S.I) → c * σ.recursive_weight_bound (σ.mem_of_iterate_smul_relation S x n) ≤
      σ.auxiliary_quartic_bounds.mass {q | ∃ i ≤ i₁, ∀ P ∈ D, (σ.auxiliary_quartic_bounds.O q).valuation (aeval (S.cont_diff_at_complex_linear_apply^[i] (σ.mem_of_iterate_smul_relation S x n)) P) < 1}
def theta_graded_operator_expansion_condition : Prop := ∀ (S : DerivationEmbeddingInvariance base_field) (x) (σ : RationalUltrascale) (n : σ.I → ℕ) (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω]
  (e : σ.WittCoordinateLift Ω) (y y' : ℤ → S.ι → Ω), S.point_set_condition x → σ.separates_subsets S.d n → S.valuation_sequence_condition y → S.valuation_sequence_condition y' → (∃ a, y a = y' a) →
  (∀ b i, y b i ∈ e.O ∧ e.val (y b i) = σ.mem_of_iterate_smul_relation S x (fun j => (n j - b).toNat) i) →
  (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.mem_of_iterate_smul_relation S x n) P = 0 → P ∈ S.I) →
  (∀ b, ∀ a ∈ exists_intermediate_field_with_indep_generators (y' b), σ.projective_point_field_condition (e.val a)) → S.GradedOperatorExpansion y y'
def block_normal_form_eq_of_periodic_reduction : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : BigradedVariableIdeal k), S.SublatticeShiftAndTailConditions → ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (z : ℤ → S.ι → k) (π : ℕ), S.BlockNormalForm y y' → Over k O →
  0 < π → (∀ b, z (b + π) = z b) → S.admissible_coordinates (z 0) →
  (∀ b i, O.valuation (y b i - algebraMap k Ω (z b i)) < 1 ∧ O.valuation (y' b i - algebraMap k Ω (z b i)) < 1) → y = y'
def CompatibleValuationFamily : Prop := ∀ (S : DerivationEmbeddingInvariance base_field) (x), S.point_set_condition x → ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω]
  (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (p : ℕ), p.Prime → ¬ p ∣ m → O.valuation (p : Ω) < 1 → S.BlockNormalForm y y' →
  (∀ b, ∃ n, ∀ i, O.valuation (y b i - algebraMap base_field Ω (S.cont_diff_at_complex_linear_apply^[n] x i)) < 1 ∧
    O.valuation (y' b i - algebraMap base_field Ω (S.cont_diff_at_complex_linear_apply^[n] x i)) < 1) → y = y'
def infinite_zeros_contain_arithmetic_progression : Prop := ∀ (K : IntermediateField ℚ base_field) [FiniteDimensional ℚ K] (O : ValuationSubring base_field), O ≠ ⊤ →
  ∀ (ι : Type) [Fintype ι] (G : ι → MvPolynomial ι base_field) (ζ : ℤ → ι → base_field) (N : ℕ → ℕ),
  (∀ i α, (G i).coeff α ∈ K ∧ (G i).coeff α ∈ O) → (∀ b i, eval (ζ b) (G i) = ζ (b + 1) i) →
  (∀ i, ζ 0 i ∈ K ∧ ζ 0 i ∈ O) → (∀ b i, O.valuation (ζ b i - ζ 0 i) < 1) →
  (∀ b : ℕ, {z | ∃ ρ : base_field ≃ₐ[K] base_field, (∀ a ∈ O, O.valuation (ρ a - a) < 1) ∧ z = ρ ∘ ζ (-b)}.ncard ≤ N b) →
  (∀ c r : ℕ, ∃ b, c * N (r * b) < 2 ^ b) → ∀ H : MvPolynomial ι base_field, {j : ℕ | eval (ζ j) H = 0}.Infinite →
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, eval (ζ (a + b * j : ℕ)) H = 0

def intermediate_field_valuation_hypothesis_2 : Prop := arithmetic_valuation_hypothesis_3 → theta_tower_recursive_weight_bound → valuation_level_condition → PowerSeriesFrobeniusLift
def valuation_extension_property_23 : Prop := arithmetic_valuation_hypothesis_3 → theta_tower_recursive_weight_bound
def valuation_restriction_property_4 : Prop := arithmetic_valuation_hypothesis_3 → theta_iterate_valuation_mass_lower_bound
def intermediate_valuation_compatibility_5 : Prop := arithmetic_valuation_hypothesis_3 → valuation_intermediate_condition_1 → PowerSeriesFrobeniusLift → theta_iterate_valuation_mass_lower_bound → theta_graded_operator_expansion_condition
def relative_valuation_hypothesis : Prop := block_normal_form_eq_of_periodic_reduction → CompatibleValuationFamily
def valued_field_descent_condition_1 : Prop := valuation_intermediate_condition_1 → PowerSeriesFrobeniusLift → theta_graded_operator_expansion_condition → CompatibleValuationFamily → infinite_zeros_contain_arithmetic_progression → ∀ S : DerivationEmbeddingInvariance base_field, S.binary_value_condition_1
def full_of_binary_value_condition : Prop := (∀ S : DerivationEmbeddingInvariance base_field, S.binary_value_condition_1) → Full_1

theorem full_smul_of_valuation_multiple (hV : arithmetic_valuation_hypothesis_3) (c : valuation_intermediate_condition_1) (s : valuation_level_condition) (a : valuation_extension_property_23) (p : intermediate_field_valuation_hypothesis_2) (w : valuation_restriction_property_4) (x : intermediate_valuation_compatibility_5) (z : block_normal_form_eq_of_periodic_reduction)
    (r : relative_valuation_hypothesis) (l : infinite_zeros_contain_arithmetic_progression) (t : valued_field_descent_condition_1) (f : full_of_binary_value_condition) : Full_1 :=
  f (t c (p hV (a hV) s) (x hV c (p hV (a hV) s) (w hV)) (r z) l)

end
end ValuedFieldExtensions_6
