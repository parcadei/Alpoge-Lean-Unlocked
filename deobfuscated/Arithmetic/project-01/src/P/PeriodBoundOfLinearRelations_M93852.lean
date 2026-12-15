module
public import P.GaussianLeGeometric_M35354
public import P.ExistsNormalizedPeriodPreimage_M34237
public import P.TriangularWeightAdd_M80273
public import P.FiniteThetaWeightSublevel_M32868
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem degree_bounds_of_mem_monomial_span {M d : ℕ} (hM : 0 < M) {G : polynomial_index_space_1 g}
    (hG : G ∈ bounded_monomial_span g M d) : defined_over_with_bound ⊤ M G ∧ period_degree_condition d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(defined_over_of_mem_alg_fin hM (rational_polynomial_subalgebra_le g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using defined_over_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem _),
      period_degree_zero d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem period_bound_of_linear_relations {g M : ℕ} {c C : ℝ} (hL : finite_size_condition g c M) (analytic_geometry : 0 ≤ C)
    (hC₁ : ∀ (H : polynomial_index_space_1 g) (B e : ℕ) (S : ℝ) (x₀ : complex_coordinate_domain g), defined_over_with_bound ⊤ M H →
      (∀ d m, triangular_index_weight_1 m < B → fourier_coefficient_linear_map M d m H = 0) → x₀.1 none = 1 →
      period_matrix_bound_1 c (matrix_of_coordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : extended_coordinate_tuple (fun p => x₀.1 (some p)) s ∈ complex_coordinate_domain g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_constant M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : polynomial_index_space_1 g) (hF : F ∈ bounded_monomial_span g M d)
    (h_mem_816 : ∀ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g), G ∈ bounded_monomial_span g M d → Γ.torus_approximation_of_linear_maps G = F →
      ∀ m, (triangular_index_weight_1 m : ℝ) ≤ C * (d + 1) → fourier_coefficient_linear_map M d m G = 0) : F = 0 := by
  have hsup := exists_normalized_period_preimage hL
  have first_period_eq : 0 < M := hL.localized_indicator_weight_sub_eq
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, hne_106, hei_109, height_linear_forms_le⟩ := hsup d F hF hF0
  obtain ⟨h_loc_7428, h_loc_19712⟩ := degree_bounds_of_mem_monomial_span first_period_eq hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg analytic_geometry (by positivity)
  have h_loc_16179 : ∀ d' m, triangular_index_weight_1 m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      fourier_coefficient_linear_map M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine h_mem_816 Γ G hG hΓ m ?_
      have hle : triangular_index_weight_1 m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (triangular_index_weight_1 m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact fourier_coeff_zero_of_degree_ne first_period_eq h_loc_7428 h_loc_19712 hd m
  have hB := hC₁ G _ d S x₀ h_loc_7428 h_loc_16179 hx1 hS hne_106 hei_109 fun s hs => height_linear_forms_le _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem fourier_coefficient_vanishing_criterion {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : polynomial_index_space_1 g), F ∈ bounded_monomial_span g M d →
      (∀ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g), G ∈ bounded_monomial_span g M d → Γ.torus_approximation_of_linear_maps G = F →
        ∀ m, (triangular_index_weight_1 m : ℝ) ≤ C * (d + 1) → fourier_coefficient_linear_map M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := uniform_fourier_vanishing_estimate hL.pos_of_finite_size hL.localized_indicator_weight_sub_eq hL.matrix_bound_of_finite_size
  refine ⟨max C₁ 0, period_bound_of_linear_relations hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS eva_108 hei_109 height_linear_forms_le => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS eva_108 hei_109 height_linear_forms_le).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem triangular_weight_differential_bound {g M : ℕ} (hL : finite_size_condition g (1 / genus_matrix_size g) M) (d : ℕ) (F : polynomial_index_space_1 g)
    (hF : F ∈ bounded_monomial_span g M d)
    (h : ∀ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g), G ∈ bounded_monomial_span g M d → Γ.torus_approximation_of_linear_maps G = F →
      ∀ m, triangular_index_weight_1 m ≤ (matrix_differential_bound g M : ℤ) * (d + 1) → fourier_coefficient_linear_map M d m G = 0) : F = 0 :=
  period_bound_of_linear_relations hL (Nat.cast_nonneg _) (normalized_period_matrix_bound hL.localized_indicator_weight_sub_eq hL.matrix_bound_of_finite_size) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem torus_approximation_weight_bound (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : polynomial_index_space_1 g), F ∈ bounded_monomial_span g M d →
      (∀ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g), G ∈ bounded_monomial_span g M d → Γ.torus_approximation_of_linear_maps G = F →
        ∀ m, (triangular_index_weight_1 m : ℝ) ≤ C * (d + 1) → fourier_coefficient_linear_map M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => fourier_coefficient_vanishing_criterion (hL M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
