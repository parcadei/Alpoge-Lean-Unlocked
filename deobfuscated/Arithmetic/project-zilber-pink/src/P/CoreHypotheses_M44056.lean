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
  simp [FiniteAdditiveEncoding.Adj_101, pow_mul]

lemma card_convex_parametrization : card 𝓛.ConvexEquivariantParametrization = 2 ^ ((𝓛.k₀ + card 𝓛.finite_family_3 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [FiniteAdditiveEncoding.ConvexEquivariantParametrization, pow_mul]

lemma indexed_height_card_le {D monodromy_sup : ℕ} {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} (hE : ∀ z, isi_100 D (E z) ≤ 2 ^ monodromy_sup) (x : modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) :
    isi_100 D (𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) x) ≤ 2 ^ (card 𝓛.complex_parameter_condition_1 * (card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1) + monodromy_sup) * 2 ^ 𝓛.T) := by
  have hB : card (modular_matrix_space 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.complex_parameter_condition_1 * (card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1) + monodromy_sup) * 2 ^ 𝓛.T =
      card 𝓛.complex_parameter_condition_1 * card 𝓛.EvenHeightInequalities * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (modular_matrix_space 𝓛.T) * (card 𝓛.complex_parameter_condition_1 * monodromy_sup) := by
    rw [hB]; ring
  rw [e]
  unfold FiniteAdditiveEncoding.one_le_valuation_of_integral_ratios
  refine height_sum_le_pow (by simp [pow_mul]) fun sl => ?_
  rw [← mul_assoc, mul_comm]
  unfold indexed_height_data
  refine admissible_product_le_pow (product_bound_le_pow_card_mul fun g => product_bound_le_pow_card_mul fun j => hE _) ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ?_)
  unfold indexed_differential_height_data IntegralFieldRealization
  exact is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _

lemma indexed_height_support_projector {i : ℕ} {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} (hE : ∀ z, LieSupportProjector 0 i (E z)) (x : modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) :
    LieSupportProjector 0 i (𝓛.one_le_valuation_of_integral_ratios (indexed_height_data E) x) := by
  refine LieSupportProjector.pol_100 fun sl _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul ?_)
  exact LieSupportProjector.witt_filtration_finset_prod fun g _ => LieSupportProjector.witt_filtration_finset_prod fun j _ => hE _

abbrev CoreHypotheses (𝓛 : FiniteAdditiveEncoding) :=
  Fin (𝓛.H + 1) → (modular_matrix_space 𝓛.T → 𝓛.IterateGrowthBounds → F) → (modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F) → (modular_matrix_space 𝓛.T → 𝓛.AuxiliaryHypotheses → F) → DifferentialHeightData

variable {x : ℕ} (P : AdmissibleIndexSplitting 𝓛 x) (w : modular_matrix_space 𝓛.T × Fin 𝓛.skew_adjoint_of_hermitian_contraction → BoundedLatticePairs (𝓛.l + 1)) (h : ℕ)

def orbit_height_scalar (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : DifferentialHeightData := exists_nonzero_generators_with_one h * (algebraic_independent_of_adjoin_eq_top (P.good fun g k => γ g (.inl k)) *
  ((P.exists_bounded_multiplicities fun g k => γ g (.inl k)).differential_height_data_of_convex_param γ w * (P.exists_bounded_multiplicities fun g k => γ g (.inl k)).orbit_height_data 0 γ x s))
def orbit_pair_weight_1 (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : DifferentialHeightData := (P.exists_bounded_multiplicities fun g k => γ g (.inl k)).orbit_height_data 1 γ x s

lemma polynomial_system_specialization (ind_102 : CoreHypotheses 𝓛) (xl real_coordinates : 𝓛.Adj_101) : exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates =
    exists_branched_fibers_and_pullback 𝓛.orbit_approximation_equiv_prod (orbit_height_scalar P w h) (orbit_pair_weight_1 P) (fun c z => ind_102 c ((P.exists_bounded_multiplicities fun g k => z.1 g (.inl k)).commuting_span_involution_bound c z)) xl real_coordinates :=
  pullback_smul_left _ _ _ _

lemma orbit_height_scalar_admissible (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : is_admissible_scalar (orbit_pair_weight_1 P γ x s) := is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _

lemma residue_sum_support_projector {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) : LieSupportProjector 0 i (orbit_height_scalar P w h γ x s) :=
  ((generator_lie_support h).mono le_rfl hi).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _))).f670928

lemma residue_sum_local_test_le {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.ConvexEquivariantParametrization) (x s : 𝓛.Adj_101) :
    isi_100 D (orbit_height_scalar P w h γ x s) ≤ 2 ^ m :=
  height_pow_bound_mono (admissible_product_le_pow (generator_norm_le hD h) ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul ((is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _)))) hm

variable {DifferentialGeneratingSystem : Frame} {i k c m g r : ℕ} {ind_102 h_arg_2887 : CoreHypotheses 𝓛}

lemma frame_kernel_iterate (H : ∀ j, frame_kernel_comparison DifferentialGeneratingSystem h (i + j.1 * k) k c (ind_102 j) (h_arg_2887 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, LieSupportProjector 0 i (ind_102 j z a b)) (e' : ∀ j z a b, LieSupportProjector 0 (i + j.1 * k + k) (h_arg_2887 j z a b))
    (n : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (ind_102 j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (h_arg_2887 j z a b) ≤ 2 ^ m)
    (hm : h / DifferentialGeneratingSystem.D + 1 ≤ m) (hΓ : card 𝓛.ConvexEquivariantParametrization ≤ 2 ^ g) (hS : card 𝓛.Adj_101 ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    SquareCornerBounds DifferentialGeneratingSystem.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (DifferentialGeneratingSystem.ρ h r * card 𝓛.ConvexEquivariantParametrization * card 𝓛.Adj_101 / 2 ^ DifferentialGeneratingSystem.Δ))
      (fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H i (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates))
      fun xl real_coordinates => local_derivation_defect_le DifferentialGeneratingSystem.H (i + (𝓛.H + 1) * k) (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w h_arg_2887 xl real_coordinates) := by
  have L := orbit_kernel_product_bound (DifferentialGeneratingSystem := DifferentialGeneratingSystem) (h := h) (i := i) (k := k) (c := c) (m := m) (g := g) (Γ := 𝓛.ConvexEquivariantParametrization) (normalization_eq := 𝓛.Adj_101)
    (tower_specialization_condition := 𝓛.Adj_101) 𝓛.orbit_approximation_equiv_prod (orbit_height_scalar P w h) (orbit_pair_weight_1 P)
    (fun j (z : 𝓛.ConvexEquivariantParametrization × 𝓛.finite_family_index_2 × 𝓛.finite_family_index_2) => ind_102 j ((P.exists_bounded_multiplicities fun g' k' => z.1 g' (.inl k')).commuting_span_involution_bound j z))
    (fun j (z : 𝓛.ConvexEquivariantParametrization × 𝓛.finite_family_index_2 × 𝓛.finite_family_index_2) => h_arg_2887 j ((P.exists_bounded_multiplicities fun g' k' => z.1 g' (.inl k')).commuting_span_involution_bound j z))
    (fun j => frame_kernel_comparison_comp (Z' := 𝓛.ConvexEquivariantParametrization × 𝓛.finite_family_index_2 × 𝓛.finite_family_index_2) (H j) fun z => (P.exists_bounded_multiplicities fun g' k' => z.1 g' (.inl k')).commuting_span_involution_bound j z)
    (residue_sum_support_projector P w h hi) (fun γ x s => (orbit_height_scalar_admissible P γ x s).f670928) (fun j z a b => e j _ a b)
    (fun j z a b => by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (residue_sum_local_test_le P w h DifferentialGeneratingSystem.chain_degree_pos hm) (fun γ x s => admissible_scalar_height_bound (orbit_height_scalar_admissible P γ x s))
    (fun j z a b => n j _ a b) (fun j z a b => n' j _ a b) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun xl real_coordinates => by rw [polynomial_system_specialization]) fun xl real_coordinates => by rw [polynomial_system_specialization]).mono ?_
  have hρ := adjoint_generation_mono DifferentialGeneratingSystem h (show i + (𝓛.H + 1) * k ≤ r from hr)
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

lemma orbit_parameter_card_bound (hi : 1 ≤ i) (e : ∀ j z a b, LieSupportProjector 0 i (ind_102 j z a b)) (n : ∀ j z a b, isi_100 DifferentialGeneratingSystem.D (ind_102 j z a b) ≤ 2 ^ m)
    (hm : h / DifferentialGeneratingSystem.D + 1 ≤ m) (hΓ : card 𝓛.ConvexEquivariantParametrization ≤ 2 ^ g) (hS : card 𝓛.Adj_101 ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + DifferentialGeneratingSystem.s ≤ DifferentialGeneratingSystem.H i) (xl real_coordinates : 𝓛.Adj_101) :
    congruent_at_prime (1 / 2 ^ DifferentialGeneratingSystem.s) (local_derivation_defect_le DifferentialGeneratingSystem.H i (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates))
      (local_derivation_defect_le DifferentialGeneratingSystem.H (i + 1) (exists_nonzero_generators_with_one h * P.gram_form_eq_quadratic_of_sum w ind_102 xl real_coordinates)) := by
  rw [polynomial_system_specialization]
  have ce : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.ConvexEquivariantParametrization × 𝓛.finite_family_index_2 × 𝓛.finite_family_index_2) a b,
      LieSupportProjector 0 (i + 1) (ind_102 j ((P.exists_bounded_multiplicities fun g' k' => z.1 g' (.inl k')).commuting_span_involution_bound j z) a b) :=
    fun j z a b => (e j _ a b).mono le_rfl (by omega)
  have cn : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.ConvexEquivariantParametrization × 𝓛.finite_family_index_2 × 𝓛.finite_family_index_2) a b,
      isi_100 DifferentialGeneratingSystem.D (ind_102 j ((P.exists_bounded_multiplicities fun g' k' => z.1 g' (.inl k')).commuting_span_involution_bound j z) a b) ≤ 2 ^ m :=
    fun j z a b => n j _ a b
  exact trunc (lie_support_projector_pullback 𝓛.orbit_approximation_equiv_prod (residue_sum_support_projector P w h (by omega)) (fun γ x s => (orbit_height_scalar_admissible P γ x s).f670928) ce _ _)
    (pullback_height_bound 𝓛.orbit_approximation_equiv_prod (residue_sum_local_test_le P w h DifferentialGeneratingSystem.chain_degree_pos hm) (fun γ x s => admissible_scalar_height_bound (orbit_height_scalar_admissible P γ x s))
      cn hΓ hS _ _) (le_trans (le_of_eq (by ring)) hc)

end
end Ari_102.PolynomialEliminationData.is_polynomial_degree_bound
