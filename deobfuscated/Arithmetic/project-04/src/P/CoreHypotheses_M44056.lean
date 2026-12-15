module

public import P.ExistsNonzeroGeneratorsWithOne_M76981
public import P.PadicComplexValuation_M36468

@[expose] public section

namespace Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : FiniteAdditiveEncoding}

lemma card_adjoint_orbit_approximation : card 𝓛.Adj_101 = 2 ^ (card 𝓛.integer_index * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_convex_parametrization : card 𝓛.ConvexEquivariantParametrization = 2 ^ ((𝓛.k₀ + card 𝓛.finite_family_3 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma indexed_height_card_le {D monodromy_sup : ℕ} {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} (hE : ∀ z, isi_100 D (E z) ≤ 2 ^ monodromy_sup) (x : modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) :
    isi_100 D (𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) x) ≤ 2 ^ (card 𝓛.complex_parameter_condition_1 * (card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1) + monodromy_sup) * 2 ^ 𝓛.T) := by
  have hc : card (modular_matrix_space 𝓛.T → (𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities) × modular_matrix_space (𝓛.l + 1) → F) ≤
      2 ^ (card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T) := by simp [pow_mul]
  refine height_pow_bound_mono (height_sum_le_pow hc fun sl => height_mul_le_pow_add (a := 0) (admissible_scalar_height_bound (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))
    (height_mul_le_pow_add (a := 0) (admissible_scalar_height_bound (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))
      (product_bound_le_pow_card_mul fun g => product_bound_le_pow_card_mul fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring

lemma indexed_height_support_projector {i : ℕ} {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} (hE : ∀ z, LieSupportProjector 0 i (E z)) (x : modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) :
    LieSupportProjector 0 i (𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) x) :=
  LieSupportProjector.pol_100 fun _ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun _ _ => LieSupportProjector.witt_filtration_finset_prod fun _ _ => hE _))

abbrev CoreHypotheses (𝓛 : FiniteAdditiveEncoding) :=
  Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) → (modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F) → (modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData

variable {x : ℕ} (P : AdmissibleIndexSplitting 𝓛 x) (w : modular_matrix_space 𝓛.T × Fin 𝓛.skew_adjoint_of_hermitian_contraction → BoundedLatticePairs (𝓛.l + 1)) (h : ℕ)

def orbit_height_scalar (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : DifferentialHeightData := exists_nonzero_generators_with_one h * (algebraic_independent_of_adjoin_eq_top (P.good fun g k => γ g (.inl k)) *
  ((P.exists_bounded_multiplicities fun g k => γ g (.inl k)).differential_height_data_of_convex_param γ w * (P.exists_bounded_multiplicities fun g k => γ g (.inl k)).orbit_height_data 0 γ x s))
def orbit_pair_weight_1 (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : DifferentialHeightData := (P.exists_bounded_multiplicities fun g k => γ g (.inl k)).orbit_height_data 1 γ x s

lemma polynomial_system_specialization (ind_102 : CoreHypotheses 𝓛) (xl real_coordinates : 𝓛.Adj_101) : exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates =
    exists_branched_fibers_and_pullback 𝓛.orbit_approximation_equiv_prod (orbit_height_scalar P w h) (orbit_pair_weight_1 P) (fun c z => ind_102 c ((P.exists_bounded_multiplicities fun g k => z.1 g (.inl k)).commuting_span_involution_bound c z)) xl real_coordinates :=
  pullback_smul_left ..

lemma orbit_height_scalar_admissible (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : is_admissible_scalar (orbit_pair_weight_1 P γ x s) := is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _

lemma residue_sum_support_projector {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : LieSupportProjector 0 i (orbit_height_scalar P w h γ x s) :=
  ((generator_lie_support h).mono le_rfl hi).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))).f670928

lemma residue_sum_local_test_le {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) :
    isi_100 D (orbit_height_scalar P w h γ x s) ≤ 2 ^ m :=
  admissible_product_le_pow (height_pow_bound_mono (generator_norm_le hD h) hm) ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)))

variable {DifferentialGeneratingSystem : Frame} {i k c m g r : ℕ} {ind_102 h_arg_2887 : CoreHypotheses 𝓛}

lemma frame_kernel_iterate (H : ∀ j, frame_kernel_comparison DifferentialGeneratingSystem h (i + j.1 * k) k c (ind_102 j) (h_arg_2887 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, LieSupportProjector 0 i (ind_102 j z a b)) (e' : ∀ j z a b, LieSupportProjector 0 (i + j.1 * k + k) (h_arg_2887 j z a b))
    (n : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (ind_102 j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (h_arg_2887 j z a b) ≤ 2 ^ m)
    (hm : h / DifferentialGeneratingSystem.D + 1 ≤ m) (hΓ : card 𝓛.ConvexEquivariantParametrization ≤ 2 ^ g) (hS : card 𝓛.Adj_101 ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    SquareCornerBounds DifferentialGeneratingSystem.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (DifferentialGeneratingSystem.ρ h r * card 𝓛.ConvexEquivariantParametrization * card 𝓛.Adj_101 / 2 ^ DifferentialGeneratingSystem.Δ))
      (fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H i (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates))
      fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H (i + (𝓛.H + 1) * k) (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w h_arg_2887 xl real_coordinates) := by
  simp only [polynomial_system_specialization]
  obtain ⟨auxiliary_matrix_minor, d1, d2⟩ := orbit_kernel_product_bound 𝓛.orbit_approximation_equiv_prod (orbit_height_scalar P w h) (orbit_pair_weight_1 P) _ _
    (fun j => frame_kernel_comparison_comp (H j) fun z : 𝓛.ConvexEquivariantParametrization × 𝓛.finite_family_index_2 × 𝓛.finite_family_index_2 => (P.exists_bounded_multiplicities fun g k => z.1 g (.inl k)).commuting_span_involution_bound j z)
    (residue_sum_support_projector P w h hi) (fun _ _ _ => (orbit_height_scalar_admissible ..).f670928) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (residue_sum_local_test_le P w h DifferentialGeneratingSystem.chain_degree_pos hm)
    (fun _ _ _ => admissible_scalar_height_bound (orbit_height_scalar_admissible ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨auxiliary_matrix_minor, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact adjoint_generation_mono DifferentialGeneratingSystem h hr

lemma orbit_parameter_card_bound (hi : 1 ≤ i) (e : ∀ j z a b, LieSupportProjector 0 i (ind_102 j z a b)) (n : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (ind_102 j z a b) ≤ 2 ^ m)
    (hm : h / DifferentialGeneratingSystem.D + 1 ≤ m) (hΓ : card 𝓛.ConvexEquivariantParametrization ≤ 2 ^ g) (hS : card 𝓛.Adj_101 ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + DifferentialGeneratingSystem.s ≤ DifferentialGeneratingSystem.H i) (xl real_coordinates : 𝓛.Adj_101) :
    congruent_at_prime (1 / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H i (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates))
      (local_derivation_defect_le DifferentialGeneratingSystem.H (i + 1) (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates)) := by
  rw [polynomial_system_specialization]
  exact trunc ((lie_support_projector_pullback _ (residue_sum_support_projector P w h hi) (fun _ _ _ => (orbit_height_scalar_admissible ..).f670928) (fun _ _ _ _ => e _ _ _ _)
    xl real_coordinates).mono le_rfl i.le_succ) (pullback_height_bound _ (residue_sum_local_test_le P w h DifferentialGeneratingSystem.chain_degree_pos hm)
    (fun _ _ _ => admissible_scalar_height_bound (orbit_height_scalar_admissible ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl real_coordinates) hc

end
end Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
