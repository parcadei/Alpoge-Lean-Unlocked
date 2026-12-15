import P.WittVectorRing_M16209
import P.SquareCornerBounds_M21747

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open Module
open scoped NNReal Classical

set_option linter.unusedVariables false

def local_expansion_and_residue_laws : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (P : Place_1 k F) (z : F), P.valuation_pow_degree_le_of_total_degree_le z = 1 →
  (∀ i f g, P.exists_nonzero_coeff_expansion z i (f + g) = P.exists_nonzero_coeff_expansion z i f + P.exists_nonzero_coeff_expansion z i g) ∧
  (∀ i (c : k) f, P.exists_nonzero_coeff_expansion z i (c • f) = c * P.exists_nonzero_coeff_expansion z i f) ∧
  (∀ (i j : ℤ) f, P.exists_nonzero_coeff_expansion z i (z ^ j * f) = P.exists_nonzero_coeff_expansion z (i - j) f) ∧
  (∀ i c, P.exists_nonzero_coeff_expansion z i (algebraMap k F c) = if i = 0 then c else 0) ∧
  (∀ i f, P.finrank_le_sum_local_contributions i f ↔ ∀ l < i, P.exists_nonzero_coeff_expansion z l f = 0) ∧
  (∀ i f, P.exists_nonzero_coeff_expansion z i (X.D f / X.D z) = ((i + 1 : ℤ) : k) * P.exists_nonzero_coeff_expansion z (i + 1) f) ∧
  (∀ f, P.finrank_le_sum_local_contributions 0 f → P.val f = P.exists_nonzero_coeff_expansion z 0 f) ∧
  (∀ i j f g, P.finrank_le_sum_local_contributions i f → P.finrank_le_sum_local_contributions j g → P.exists_nonzero_coeff_expansion z (i + j) (f * g) = P.exists_nonzero_coeff_expansion z i f * P.exists_nonzero_coeff_expansion z j g) ∧
  (∀ (n i : ℤ) q, P.finrank_le_sum_local_contributions (i - n * X.K P) q ↔ P.finrank_le_sum_local_contributions i (q / X.D z ^ n)) ∧
  ∀ f, X.exists_residue_specialization P f = P.exists_nonzero_coeff_expansion z (-1) (f / X.D z)

def matrix_integrality_condition_2 : Prop := tower_pairing_criterion fun k F _ _ _ _ X =>
  (∀ (d : Derivation ℤ k k) (f : F), ∃! a : Derivation ℤ F F, CompatibleReductionLift d a ∧ a X.x = f) ∧
  (∀ f, CompatibleReductionLift (0 : Derivation ℤ k k) (exists_finite_valuation_test X f) ∧ ∀ h, exists_finite_valuation_test X f h = f * X.D h) ∧
  (∀ n f g q, exists_simple_lie_retract X n (exists_finite_valuation_test X f) (exists_simple_lie_retract X n (exists_finite_valuation_test X g) q) - exists_simple_lie_retract X n (exists_finite_valuation_test X g) (exists_simple_lie_retract X n (exists_finite_valuation_test X f) q) =
    exists_simple_lie_retract X n (exists_finite_valuation_test X (f * X.D g - g * X.D f)) q) ∧
  ∀ (d : Derivation ℤ k k) a, CompatibleReductionLift d a → (∀ a', CompatibleReductionLift d a' → a' = a + exists_finite_valuation_test X (a' X.x - a X.x)) ∧
    ∀ (n : ℤ) z q, X.D z ≠ 0 →
      exists_simple_lie_retract X n a q / X.D z ^ n = a (q / X.D z ^ n) + n * (X.D (a z) / X.D z) * (q / X.D z ^ n)

def integral_matrix_condition_1 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), CompatibleReductionLift d a →
  (∃ D N, derivation_place_condition a D (fun P : Place_1 k F => P.exists_bounded_homogeneous_reduction) N) ∧ ∀ (P : Place_1 k F) z, P.valuation_pow_degree_le_of_total_degree_le z = 1 →
    (∀ N : ℕ, P.finrank_le_sum_local_contributions (1 - N) (a z) → ∀ i h, P.finrank_le_sum_local_contributions i h → P.finrank_le_sum_local_contributions (i - N) (a h) ∧ ∀ n, P.finrank_le_sum_local_contributions (i - N) (exists_simple_lie_retract X n a h)) ∧
    (P.finrank_le_sum_local_contributions 0 (a z) → ∀ h, (P.finrank_le_sum_local_contributions 0 h → P.finrank_le_sum_local_contributions 0 (a h)) ∧
      ∀ n, P.finrank_le_sum_local_contributions (-(n * X.K P)) h → P.finrank_le_sum_local_contributions (-(n * X.K P)) (exists_simple_lie_retract X n a h)) ∧
    (∀ z', P.valuation_pow_degree_le_of_total_degree_le z' = 1 → P.finrank_le_sum_local_contributions (X.K P) (a z' / X.D z' - a z / X.D z)) ∧
    ∀ n j l : ℤ, eval_two_relation_of_algebraic_coefficients X n z P j (exists_simple_lie_retract X n a (z ^ l * X.D z ^ n)) =
      P.exists_nonzero_coeff_expansion z (j - l + 1) (a z) * ((l + n * (j - l + 1) : ℤ) : k)

def integral_extension_condition_40 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (n : ℤ) (z : Place_1 k F → F),
  (∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) → ∃ Y : DerivationEmbeddingInvariance k F (Place_1 k F), (∀ P i q, Y.c P i q = eval_two_relation_of_algebraic_coefficients X n (z P) P i q) ∧
    (∀ P i q, Y.G P i q ↔ P.finrank_le_sum_local_contributions (i - n * X.K P) q) ∧
    (∀ (Q : Place_1 k F) (v : Place_1 k F × ℕ →₀ k), ∃ q, ∀ y : Place_1 k F × ℕ, y.1 ≠ Q → Y.cont_diff_and_polynomial_of_linear_generators q y = v y) ∧
    ∀ f, ∃ T : End k F, (∀ q, T q = exists_simple_lie_retract X n (exists_finite_valuation_test X f) q) ∧ Y.TensorDensityOperator n T fun P i => P.exists_nonzero_coeff_expansion (z P) i (f * X.D (z P))

def integral_matrix_rank_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ f (D : Finset (Place_1 k F)) z N, D.Nonempty →
  derivation_place_condition (exists_finite_valuation_test X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, independent_mod_submodule k q (X.R n 0) →
    BaseChangeCompatibility X n (exists_finite_valuation_test X f) D z N q τ → τ = (integer_index_transform n : k) * σ

def exists_local_approximation_of_spanning_family : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ n : ℤ,
  (2 ≤ prime_matrix_condition_of_siegel_geometry k F → 2 ≤ n → ∀ (P : Place_1 k F) z, P.valuation_pow_degree_le_of_total_degree_le z = 1 → ∃ e, LocalGermData X n P z e) ∧
  ∀ (d : Derivation ℤ k k) a (D : Finset (Place_1 k F)) z N (e : Place_1 k F → ℕ → F) (r : ℕ) (q : Fin r → F),
    CompatibleReductionLift d a → derivation_place_condition a D z N → (∀ P ∈ D, LocalGermData X n P (z P) (e P)) → Submodule.span k (Set.range q) = X.R n 0 →
      ∃ τ, local_approximation_condition_2 X n a D z N e q τ

def local_approximation_data_transfer : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (Place_1 k F)) z z'
  (N N' : ℕ), CompatibleReductionLift d a → derivation_place_condition a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.valuation_pow_degree_le_of_total_degree_le (z' P) = 1) →
    derivation_place_condition a D' z' N' ∧ ∀ n (e e' : Place_1 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', LocalGermData X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → local_approximation_condition_2 X n a D z N e q τ →
        local_approximation_condition_2 X n a D' z' N' e' q τ

def operator_matrix_transport_and_adjoint : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (Place_1 k F)) z z' N N', CompatibleReductionLift d a → CompatibleReductionLift (u • d) a' → derivation_place_condition a D z N → derivation_place_condition a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', independent_mod_submodule k q (X.R n 0) →
      BaseChangeCompatibility X n a D z N q τ → BaseChangeCompatibility X n a' D' z' N' q τ' → τ' = u * τ + (integer_index_transform n : k) * σ

def Sub_100 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place_1 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, CompatibleReductionLift d a → (∀ P ∈ D, P.valuation_pow_degree_le_of_total_degree_le (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → BaseChangeCompatibility X n a D z N q τ →
      BaseChangeCompatibility X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

def matrix_integrality_condition_1 : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place_1 k F)) z N,
  CompatibleReductionLift d a → derivation_place_condition a D z N → ∀ q ∈ X.R 2 0, translated_coordinate_estimate X a q = ∑ P ∈ D, P.exists_nonzero_coeff_expansion (z P) (-1) (q / X.D (z P) ^ 2 * a (z P))

def exists_bilinear_derivation_pairing : Prop := tower_pairing_criterion fun k F _ _ _ _ X =>
  ∃ θ : Derivation ℤ k k →ₗ[k] X.R 2 0 →ₗ[k] k, ∀ d a, CompatibleReductionLift d a → ∀ q : X.R 2 0, translated_coordinate_estimate X a q = θ d q

def integral_matrix_minor_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (y : Place_1 k F) (c : k),
  CompatibleReductionLift d a → (∀ q ∈ X.R 2 0, translated_coordinate_estimate X a q = c * eval_two_relation_of_algebraic_coefficients X 2 y.exists_bounded_homogeneous_reduction y 0 q) → ∃ a', CompatibleReductionLift d a' ∧
    y.finrank_le_sum_local_contributions 0 (a' y.exists_bounded_homogeneous_reduction - c • y.exists_bounded_homogeneous_reduction⁻¹) ∧ ∀ P : Place_1 k F, P ≠ y → P.finrank_le_sum_local_contributions 0 (a' P.exists_bounded_homogeneous_reduction)

def integral_matrix_determinant_condition : Prop := tower_pairing_criterion fun k F _ _ _ _ X => ∀ (j : SemilinearFieldEquiv k F F) (d d' : Derivation ℤ k k) a,
  (∀ c, d' (j.τ c) = j.τ (d c)) → CompatibleReductionLift d a → ∃ a', CompatibleReductionLift d' a' ∧ ∀ q ∈ X.R 2 0,
    j.σ q * X.D (j.σ X.x) ^ 2 ∈ X.R 2 0 → translated_coordinate_estimate X a' (j.σ q * X.D (j.σ X.x) ^ 2) = j.τ (translated_coordinate_estimate X a q)

def integral_matrix_extension : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (n : ℤ) (z : ∀ β : S.monodromy_comparison_condition, S.K β.1),
  (∀ β : S.monodromy_comparison_condition, β.2.valuation_pow_degree_le_of_total_degree_le (z β) = 1) → ∃ Y : DerivationEmbeddingInvariance L (∀ i, S.K i) S.monodromy_comparison_condition, (∀ β i q, Y.c β i q = residue_family_value S n z β i q) ∧
    (∀ β i q, Y.G β i q ↔ β.2.finrank_le_sum_local_contributions (i - n * (S.X β.1).K β.2) (q β.1)) ∧
    (∀ (Q : ∀ i, Place_1 L (S.K i)) (v : S.monodromy_comparison_condition × ℕ →₀ L), ∃ q, ∀ y : S.monodromy_comparison_condition × ℕ, y.1.2 ≠ Q y.1.1 → Y.cont_diff_and_polynomial_of_linear_generators q y = v y) ∧
    ∀ f, ∃ T : End L (∀ i, S.K i), (∀ q, T q = coordinate_power_transform S n f q) ∧
      Y.TensorDensityOperator n T fun β i => β.2.exists_nonzero_coeff_expansion (z β) i (f β.1 * (S.X β.1).D (z β))

def integral_matrix_reduction : Prop := ∀ (L ι : Type) [Field L] (S : FiniteFieldFamily L) (n : ℤ) z (Y : DerivationEmbeddingInvariance L (∀ i, S.K i) S.monodromy_comparison_condition) (π : ι → S.monodromy_comparison_condition)
  (D : Finset ι) (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i), 1 ≤ n →
  (∀ β i f, Y.c β i f = residue_family_value S n z β i f) → (∀ β i f, Y.G β i f ↔ β.2.finrank_le_sum_local_contributions (i - n * (S.X β.1).K β.2) (f β.1)) →
  (∀ (Q : ∀ i, Place_1 L (S.K i)) (v : S.monodromy_comparison_condition × ℕ →₀ L), ∃ f, ∀ y : S.monodromy_comparison_condition × ℕ, y.1.2 ≠ Q y.1.1 → Y.cont_diff_and_polynomial_of_linear_generators f y = v y) →
  valuation_classification_condition S π D → (∀ x ∈ D, residue_sequence_condition_1 S n (π x) z (e x)) → independent_mod_submodule L q (S.FilteredRationalSection n 0) → ∃ Γ, Y.PoleBoundData n S.filtration_data_of_injective_cast Γ π D e q

def integral_matrix_trace_condition : Prop := ∀ (L ι : Type) [Field L] (S : FiniteFieldFamily L) f (π : ι → S.monodromy_comparison_condition) (D : Finset ι) z N, valuation_classification_condition S π D →
  marked_fiber_condition S f π D z N → ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
    independent_mod_submodule L q (S.FilteredRationalSection n 0) → (∀ x ∈ D, residue_sequence_condition_1 S n (π x) z (e x)) → monodromy_family_condition S n f π D z N e q τ →
      2 * τ = (integer_index_transform n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.filtration_data_of_injective_cast, comparison_value S f z β

def prime_distribution_condition_1 : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ c, b c ≤ 1 ↔ ∃ l : L, SquareCornerBounds b c l) ∧ (∀ c (l l' : L), SquareCornerBounds b c l → SquareCornerBounds b c l' → l = l') ∧
  (∀ c c' (l l' : L), SquareCornerBounds b c l → SquareCornerBounds b c' l' → SquareCornerBounds b (c + c') (l + l') ∧ SquareCornerBounds b (c * c') (l * l')) ∧
  (∀ i c (l : L) f, SquareCornerBounds b c l → M.v i f ≤ 1 → M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f) ∧
  (∀ i f g (n : ℤ), M.v i f ≤ 1 → M.v i g = 1 → M.red i (f * g ^ n) = M.red i f * M.red i g ^ n) ∧
  (∀ i (κ : Type) (s : Finset κ) (f : κ → F), (∀ x ∈ s, M.v i (f x) ≤ 1) →
    M.v i (∑ x ∈ s, f x) ≤ 1 ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x)) ∧
  (∀ (β : S.monodromy_comparison_condition) (n : ℤ) q, M.v β.1 (q / X.D (M.par β) ^ n) = M.complex_differentiable_iff_antilinear_zero X n β.1 q ∧ (M.complex_differentiable_iff_antilinear_zero X n β.1 q ≤ 1 →
    M.red β.1 (q / X.D (M.par β) ^ n) = M.cusp_norm_bounds X n q β.1 / (S.X β.1).D (monodromy_field_element M β) ^ n)) ∧
  (∀ E E', M.push (E + E') = M.push E + M.push E') ∧
  (∀ x j, M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j)) ∧
  ∀ D₀ : Finset (Place_1 Ω F), ∃ D, valuation_classification_condition S M.sp D ∧ Disjoint D₀ D

def integral_matrix_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.filtration_data_of_injective_cast →
  x.valuation_pow_degree_le_of_total_degree_le (exists_common_valuation_denominator M x) = 1 ∧ X.D (exists_common_valuation_denominator M x) = X.D (M.par (M.sp x)) ∧ M.v (M.sp x).1 (exists_common_valuation_denominator M x) = 1 ∧
  M.red (M.sp x).1 (exists_common_valuation_denominator M x) = monodromy_field_element M (M.sp x) ∧
  (∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.finrank_le_sum_local_contributions 0 h) →
    ∀ i, SquareCornerBounds b (x.exists_nonzero_coeff_expansion (exists_common_valuation_denominator M x) i h) ((M.sp x).2.exists_nonzero_coeff_expansion (monodromy_field_element M (M.sp x)) i (M.red (M.sp x).1 h))) ∧
  ∀ (n : ℤ) q, M.complex_differentiable_iff_antilinear_zero X n (M.sp x).1 q ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.finrank_le_sum_local_contributions (-(n * X.K y)) q) →
    ∀ i, SquareCornerBounds b (eval_two_relation_of_algebraic_coefficients X n (exists_common_valuation_denominator M x) x i q) (residue_family_value S n (monodromy_field_element M) (M.sp x) i (M.cusp_norm_bounds X n q))

def submodule_generation_bound_1 : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) a i, valuation_derivation_compatible b d →
  Flat L b d → CompatibleReductionLift d a → M.v i (a (M.z i)) ≤ 1 →
    (∀ h, M.v i h ≤ 1 → M.red i (a h) = derivation_component M a i * (S.X i).D (M.red i h)) ∧
    ∀ n q, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1 → M.complex_differentiable_iff_antilinear_zero X n i (exists_simple_lie_retract X n a q) ≤ 1 ∧
      M.cusp_norm_bounds X n (exists_simple_lie_retract X n a q) i = coordinate_power_transform S n (derivation_component M a) (M.cusp_norm_bounds X n q) i

def matrix_integrality_property : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  marked_fiber_condition S (derivation_component M a) M.sp D (monodromy_field_element M) N ∧
  (∀ x ∈ D, SquareCornerBounds b (x.exists_nonzero_coeff_expansion (exists_common_valuation_denominator M x) 1 (a (exists_common_valuation_denominator M x))) (comparison_value S (derivation_component M a) (monodromy_field_element M) (M.sp x))) ∧
  ∀ β ∈ S.filtration_data_of_injective_cast, ∀ c, comparison_at_constant M β c →
    SquareCornerBounds b (d c / c) (comparison_value S (derivation_component M a) (monodromy_field_element M) β + comparison_value S (derivation_component M a) (monodromy_field_element M) (S.adj_100 β))

def period_witness_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ (W : Submodule Ω F) (h s : S.ι → F),
  Module.Finite Ω W → ∃ w₀ ∈ W, ∀ w ∈ W,
    (Finset.univ.sup fun i => M.v i (h i - w₀ * s i)) ≤ Finset.univ.sup fun i => M.v i (h i - w * s i)

def integral_matrix_kernel_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ D, valuation_classification_condition S M.sp D → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ f, marked_fiber_condition S f M.sp D (monodromy_field_element M) N → (∀ β ∈ S.filtration_data_of_injective_cast, comparison_value S f (monodromy_field_element M) β + comparison_value S f (monodromy_field_element M) (S.adj_100 β) = 0) →
    ∃ w, derivation_place_condition (exists_finite_valuation_test X w) D (exists_common_valuation_denominator M) N ∧ (∀ i, M.v i (exists_finite_valuation_test X w (M.z i)) ≤ 1) ∧ derivation_component M (exists_finite_valuation_test X w) = f

def prime_parameter_condition_2 : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ d D, valuation_derivation_compatible b d → valuation_classification_condition S M.sp D →
  ∃ a N, Integral M b d a D N

def integral_matrix_image_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ n ≥ (2 : ℤ), ∀ x, M.sp x ∉ S.filtration_data_of_injective_cast →
  ∃ e, LocalGermData X n x (exists_common_valuation_denominator M x) e ∧ (∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (e j) ≤ 1) ∧
    residue_sequence_condition_1 S n (M.sp x) (monodromy_field_element M) fun j => M.cusp_norm_bounds X n (e j)

def modular_residue_family_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R n 0 → valued_family_condition b (frame_valuation X n b) q → independent_mod_submodule L (fun j => M.cusp_norm_bounds X n (q j)) (S.FilteredRationalSection n 0)

def integral_matrix_basis_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : Place_1 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    valued_family_condition b (frame_valuation X n b) q → (∀ x ∈ D, LocalGermData X n x (exists_common_valuation_denominator M x) (e x) ∧ ∀ j i, M.complex_differentiable_iff_antilinear_zero X n i (e x j) ≤ 1) →
    local_approximation_condition_2 X n a D (exists_common_valuation_denominator M) N e q τ → ∃ l, SquareCornerBounds b τ l ∧
      monodromy_family_condition S n (derivation_component M a) M.sp D (monodromy_field_element M) N (fun x j => M.cusp_norm_bounds X n (e x j)) (fun j => M.cusp_norm_bounds X n (q j)) l

def integral_matrix_span_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ d (D₀ : Finset (Place_1 Ω F))
  (ρ : S.monodromy_comparison_condition → L), valuation_derivation_compatible b d → Flat L b d → (∀ β ∈ S.filtration_data_of_injective_cast, ∃ c, comparison_at_constant M β c ∧ SquareCornerBounds b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (Place_1 Ω F)) (N : ℕ) (σ : L), CompatibleReductionLift d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      derivation_place_condition a D (exists_common_valuation_denominator M) N ∧ ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        valued_family_condition b (frame_valuation X n b) q → ∃ τ, BaseChangeCompatibility X n a D (exists_common_valuation_denominator M) N q τ ∧
          SquareCornerBounds b (4 * τ) ((integer_index_transform n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.filtration_data_of_injective_cast, ρ β)

def integral_matrix_reduction_condition : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a, valuation_derivation_compatible b d → CompatibleReductionLift d a → ∀ q ∈ X.R 2 0,
  b (translated_coordinate_estimate X a q) ≤ frame_valuation X 2 b q ∧ (Flat L b d → S.filtration_data_of_injective_cast = ∅ → frame_valuation X 2 b q ≤ 1 → b (translated_coordinate_estimate X a q) < 1)

def integral_matrix_lifting_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ b, C.Num_100 b → ∃ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = C.X.R 2 0 ∧ valued_family_condition b.1 (C.ν 2 b) q ∧ ∀ γ i, C.ρ γ (q i) = q i

def integral_matrix_factorization_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (τ : Ω) (φ : AbsoluteValueExtensionPoint L t → ℚ), (∀ b, weighted_value_condition_1 b τ (φ b)) →
    (∀ (b : AbsoluteValueExtensionPoint L t) ρ, weighted_value_condition_1 b τ ρ → ρ = φ b) ∧ Isn_100 (fun b => (φ b : ℝ)) ∧ mul_volume_ball_le_lintegral_of_circle_average (fun b => (φ b : ℝ)) = 0

def ThetaRelationEmbedding : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ b : AbsoluteValueExtensionPoint L t, ∃ u : Ω, valuation_derivation_compatible b.1 (u • d) ∧
    (∀ c, c ≠ 0 → ∃ ρ : ℚ, eta_100 (b.1 c) = ρ ∧ b.1 (u * d c / c - ρ) < 1) ∧
    ∀ τ (ρ : ℚ), b.1 (u * τ - ρ) < 1 → weighted_value_condition_1 b τ ρ

def GradedCoefficientSystem : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (2 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), independent_mod_submodule Ω e (C.X.R n 0) → independent_mod_submodule Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L)
    (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M → S.valuative_submodule_condition → ∃ ρ : ℚ, weighted_value_condition_1 b τ ρ ∧
      (ρ : ℝ) = 13 * eta_100 (compact_chart_density_gluing Ω (C.ν n b) e) - integer_index_transform n * eta_100 (compact_chart_density_gluing Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - integer_index_transform n) * M.lie_word_functional_of_graph_condition

def integral_matrix_condition_31 : Prop := Bou_101 → local_expansion_and_residue_laws
def integral_dependence_condition_2 : Prop := Bou_101 → matrix_integrality_condition_2
def integral_closure_condition_1 : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → integral_matrix_condition_1
def integral_matrix_invertibility_condition : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → integral_matrix_condition_1 → integral_extension_condition_40
def matrix_integrality_condition_3 : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → polynomial_direction_condition_2 → integral_extension_condition_40 → integral_matrix_rank_condition
def integral_matrix_normal_form_condition : Prop := Bou_101 → local_expansion_and_residue_laws → integral_matrix_condition_1 → exists_local_approximation_of_spanning_family
def integrality_condition_4 : Prop := Bou_101 → local_expansion_and_residue_laws → integral_matrix_condition_1 → local_approximation_data_transfer
def admissibility_hypothesis : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → local_approximation_data_transfer → integral_matrix_rank_condition → operator_matrix_transport_and_adjoint
def integral_matrix_condition_2 : Prop := Bou_101 → local_expansion_and_residue_laws → pos_def_congruence_reduction → Sub_100
def integral_matrix_condition_of_interpolation : Prop := Bou_101 → local_expansion_and_residue_laws → integral_matrix_condition_1 → matrix_integrality_condition_1
def derivation_pairing_of_matrix_conditions : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → integral_matrix_condition_1 → matrix_integrality_condition_1 → exists_bilinear_derivation_pairing
def integral_matrix_lifting : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → integral_matrix_condition_1 → matrix_integrality_condition_1 → integral_matrix_minor_condition
def integral_matrix_factorization : Prop := Bou_101 → local_expansion_and_residue_laws → integral_matrix_condition_1 → matrix_integrality_condition_1 → integral_matrix_determinant_condition
def binary_value_condition_of_matrix_bounds : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → matrix_integrality_condition_1 → exists_bilinear_derivation_pairing → integral_matrix_minor_condition → integral_matrix_determinant_condition → binary_polynomial_value_condition
def integral_matrix_entry_bound : Prop := integral_extension_condition_40 → integral_matrix_extension
def integral_matrix_norm_bound : Prop := Bou_101 → GaussSumFactorizationData → integral_matrix_reduction
def integral_matrix_criterion_7 : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → polynomial_direction_condition_2 → integral_matrix_extension → integral_matrix_reduction → integral_matrix_trace_condition
def integral_matrix_comparison : Prop := Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → DifferentialExactness → prime_distribution_condition_1
def integral_matrix_condition_22 : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → local_expansion_and_residue_laws → prime_distribution_condition_1 → integral_matrix_condition
def finite_submodule_hypothesis : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → matrix_integrality_condition_2 → prime_distribution_condition_1 → submodule_generation_bound_1
def integral_matrix_condition_3 : Prop := Bou_101 → GaussSumFactorizationData → local_expansion_and_residue_laws → integral_matrix_condition_1 → prime_distribution_condition_1 → integral_matrix_condition → submodule_generation_bound_1 → matrix_integrality_property
def period_witness_of_valuation_norm_mean : Prop := ValuationNormMeanHypotheses → period_witness_condition
def integral_matrix_condition_7 : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → intermediate_valuation_condition_4 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → integral_matrix_condition_1 → prime_distribution_condition_1 →
  integral_matrix_condition → integral_matrix_kernel_condition
def integral_matrix_condition_29 : Prop := Bou_101 → local_expansion_and_residue_laws → matrix_integrality_condition_2 → integral_matrix_condition_1 → prime_distribution_condition_1 → integral_matrix_condition → matrix_integrality_property → period_witness_condition → integral_matrix_kernel_condition →
  prime_parameter_condition_2
def integral_matrix_height_bound : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → intermediate_valuation_condition_4 → local_expansion_and_residue_laws → prime_distribution_condition_1 → integral_matrix_condition → integral_matrix_image_condition
def modular_basis_lifting_condition : Prop := GaussSumFactorizationData → DifferentialExactness → prime_distribution_condition_1 → modular_residue_family_condition
def integral_matrix_degree_bound : Prop := Bou_101 → DifferentialExactness → local_expansion_and_residue_laws → integral_matrix_condition_1 → prime_distribution_condition_1 → integral_matrix_condition → submodule_generation_bound_1 → matrix_integrality_property → integral_matrix_basis_condition
def integral_matrix_coefficient_bound_1 : Prop := exists_local_approximation_of_spanning_family → integral_matrix_trace_condition → prime_distribution_condition_1 → matrix_integrality_property → prime_parameter_condition_2 → integral_matrix_image_condition → modular_residue_family_condition → integral_matrix_basis_condition →
  integral_matrix_span_condition
def integral_matrix_condition_16 : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → local_expansion_and_residue_laws → integral_matrix_condition_1 → matrix_integrality_condition_1 → exists_bilinear_derivation_pairing → prime_distribution_condition_1 → integral_matrix_condition →
  submodule_generation_bound_1 → matrix_integrality_property → prime_parameter_condition_2 → integral_matrix_reduction_condition
def integral_matrix_bound_3 : Prop := Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → DifferentialExactness → differential_exactness_valuation_condition → integral_matrix_lifting_condition
def integral_matrix_condition_21 : Prop := Bou_101 → ValuationNormMeanHypotheses → polynomial_pair_condition_1
def boundary_flag_growth_of_matrix_lifting : Prop := ValuationNormMeanHypotheses → simultaneous_model_existence_condition → binary_polynomial_value_condition → polynomial_pair_condition_1 → integral_matrix_reduction_condition → integral_matrix_lifting_condition → boundary_flag_growth_condition
def integral_matrix_size_bound : Prop := Bou_101 → ValuationNormMeanHypotheses → integral_matrix_factorization_condition
def theta_embedding_of_polynomial_pair : Prop := Bou_101 → polynomial_pair_condition_1 → ThetaRelationEmbedding
def modular_independence_condition_2 : Prop := Bou_101 → ValuationNormMeanHypotheses → GaussSumFactorizationData → differential_exactness_valuation_condition → matrix_integrality_condition_2 → integral_matrix_condition_1 → exists_local_approximation_of_spanning_family → operator_matrix_transport_and_adjoint →
  Sub_100 → integral_matrix_span_condition → ThetaRelationEmbedding → GradedCoefficientSystem
def integral_matrix_uniform_bound : Prop := ValuationNormMeanHypotheses → exists_integral_projective_local_section → differential_exactness_valuation_condition → integral_matrix_factorization_condition → GradedCoefficientSystem → differential_exactness_valuation_condition_1

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
