module
public import P.TorusApproximationOfLinearMaps_M92482
public import P.TruncatedPolynomialDegree_M78228
public import P.PeriodCoordinatesMemDomain_M13119

@[expose] public section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open MvPolynomial

def Bounded_1 (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def ideal_pair_compatibility (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded_1 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def matrix_function_level_condition (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  ideal_pair_compatibility s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | Siegel_1 d.2} fun (o : Option (Option (upper_triangular_indices g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * theta_value_at_level M d.2 (f i)

def bombieri_lang_height_condition (g M s : ℕ) : Prop := (∀ a : Der_100 g M, matrix_function_level_condition s M 1 fun τ => theta_value_at_level M τ a) ∧
  (∀ f : Frame g M, matrix_function_level_condition s M (matrix_size_bound_3 g) fun τ => derivation_divergence M τ f) ∧
  (∀ E : Fin g → Der_100 g M, matrix_function_level_condition s M (g + 2) fun τ => theta_matrix_value M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → Der_100 g M),
    ideal_pair_compatibility s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel_1 d.2.1}
      (Sum.elim (fun i d => d.1.1 * theta_value_at_level M d.2.1 (f i)) fun j d => d.1.2 * the_102 M d.2.1 d.2.2 (c j))

def growth_comparison_1 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → bombieri_lang_height_condition g M (G (g + M))

def fourier_vanishing_criterion_1 (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : polynomial_index_space_1 g), F ∈ bounded_monomial_span g M d →
    (∀ (Γ : SmoothDomainSurjection g M) (G : polynomial_index_space_1 g), G ∈ bounded_monomial_span g M d → Γ.torus_approximation_of_linear_maps G = F →
      ∀ m, triangular_index_weight_1 m ≤ (C : ℤ) * (d + 1) → fourier_coefficient_linear_map M d m G = 0) → F = 0

def level_slope_condition (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → fourier_vanishing_criterion_1 g M (slope g M)

abbrev height_frame_type (g M : ℕ) : Type :=
  Equiv.Perm (Der_100 g M) × (Der_100 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def lattice_pair_comparison (g : ℕ) : ℕ := g * (g + 1) / 2

def bombieri_lang_height_bound_8 (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def height_parameter_bound_1 (g M r k C : ℕ) : ℕ := 2 * bombieri_lang_height_bound_8 g M * (8 * M ^ 2) * (3 * C * k * r) ^ lattice_pair_comparison g

def height_parameter_bound (g M r k C : ℕ) : ℕ := r * k * (height_parameter_bound_1 g M r k C - 1)

def lattice_pair_height_parameter_bound (g M r k H E C : ℕ) : ℕ :=
  2 ^ (lattice_pair_comparison g * r) * (2 ^ lattice_pair_comparison g * H) ^ height_parameter_bound g M r k C *
    (C * (height_parameter_bound g M r k C + 1) + 1) ^ ((E + lattice_pair_comparison g) * height_parameter_bound g M r k C + lattice_pair_comparison g * r)

def absolute_value_ackermann_bound (g M r k H E C : ℕ) : ℕ :=
  height_parameter_bound_1 g M r k C ^ (r - 1) * height_parameter_bound_1 g M r k C ^ (r - 1) * (lattice_pair_height_parameter_bound g M r k H E C + 1)

def polynomial_complexity_bound_of_functions (g M k H E C δ : ℕ) : ℕ :=
  height_parameter_bound g M (lattice_pair_comparison g + 2) k C +
    absolute_value_ackermann_bound g M (lattice_pair_comparison g + 2) k H E C * δ ^ height_parameter_bound g M (lattice_pair_comparison g + 2) k C

def genus_degree_cutoff (g : ℕ) : ℕ := g.factorial * 2 ^ ((lattice_pair_comparison g + g + 1) * (2 * g + 4))

def bombieri_dimension_constant (g : ℕ) : ℕ := (lattice_pair_comparison g + 1) * (2 * g + 4)

def height_exponent (g : ℕ) : ℕ := lattice_pair_comparison g + 1 + 2 * (g + 1)

def genus_height_cutoff (g : ℕ) : ℕ := (lattice_pair_comparison g + 1).factorial * 2 ^ ((lattice_pair_comparison g + g + 1) * (2 * height_exponent g + 2 * lattice_pair_comparison g + 4))

def bombieri_height_bound (g : ℕ) : ℕ := (lattice_pair_comparison g + 1) * (2 * height_exponent g + 2 * lattice_pair_comparison g + 4)

def quadratic_growth_sequence (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  polynomial_complexity_bound_of_functions g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    polynomial_complexity_bound_of_functions g M (height_exponent g) (genus_height_cutoff g) (bombieri_height_bound g) (max 1 (slope g M)) (M ^ (2 * lattice_pair_comparison g)) +
    polynomial_complexity_bound_of_functions g M (g + 2) (genus_degree_cutoff g) (bombieri_dimension_constant g) (max 1 (slope g M)) (M ^ g) +
    polynomial_complexity_bound_of_functions (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def genus_level_bound (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def height_slope_bound (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), quadratic_growth_sequence slope g M

end w_arith.AbelianHeights_1.RankOneRootRelations
