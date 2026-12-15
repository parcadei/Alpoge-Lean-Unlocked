import P.TendstoOfFlatValuationTransfer_M73757

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n : ℕ}

def commuting_span_involution_bound {R ι : Type} [Zero R] (n : ℕ) (v : ι → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun i => Fin.cons (v i) 0
def eta_100 (y : Fin n → ℂ) : WittCoordinateLift (n + 1) := diagonal (Fin.cons 0 fun j => log (y j) / (Real.pi * I))
def exists_combined_theta_data (p : height_parameters_1 g n) : WittCoordinateLift (g + (n + 1)) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 (commuting_span_involution_bound n p.2.1) (commuting_span_involution_bound n p.2.1)ᵀ (eta_100 p.2.2))
def successor_subspace (n : ℕ) : Sub (n + 1) := Submodule.span ℚ {single 0 0 1}
def exists_limit_polynomial_system (𝔥 : Lie g) (B : Submodule ℚ (power_series_order_ideal g → ℚ)) (v₀ : power_series_order_ideal g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (height_parameters_1 g n) := {p | p.1 ∈ exists_uniform_specialization_bounds 𝔥 ∧
      (∃ v ∈ rational_span ℝ (B : Set (power_series_order_ideal g → ℚ)), p.2.1 = eve_101 p.1 fun i => (v₀ i : ℝ) + v i) ∧
      ∃ w ∈ rational_span ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => eval_product_coeff_relation ((w₀ j : ℂ) + w j)}
def orbit_image_characterization_and_dimension : Prop := ∀ g n M c 𝒯, Num_100 g M c 𝒯 → ∀ D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n),
  (∀ S', (S' ⊆ up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (exists_etale_algebra_of_polynomials g n) ∧ D.is_subalgebra_orbit_image S') ↔ ∃ 𝔥 B v₀ L w₀, (exists_uniform_specialization_bounds 𝔥).Nonempty ∧
    (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧ S' = up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (exists_limit_polynomial_system 𝔥 B v₀ L w₀)) ∧
  ∃ 𝔥 T, SmallRangeSequence 𝔥 T ∧ bounded_doubled_coordinates g (successor_subspace n) ≤ 𝔥 ∧ up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (exists_etale_algebra_of_polynomials g n) = mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g (n + 1) M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) ∧
    dyadic_quadratic_valuation_bound 𝔥 T = g * (g + 1) / 2 + g + n + 1
def mem_of_automorphic_norm_identity (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) : ℂ := (fun j => (v (.inr j) : ℂ)) ⬝ᵥ eve_101 τ v
def transform_germ_unique (m : ℕ) (f : WittCoordinateLift g → (Fin g → ℂ) → ℂ) (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) : ℂ := f τ (eve_101 τ v) * eval_product_coeff_relation (-(m * mem_of_automorphic_norm_identity τ v))
def jacobi_transformation_law (Γ : Subgroup (GermExpressionBound g)) (k m : ℕ) (u : WittCoordinateLift g → (power_series_order_ideal g → ℝ) → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ τ ∈ exi_130 g, ∀ v, u (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v) = (den γ.1 τ).det ^ k * u τ v) ∧
  (∀ τ ∈ exi_130 g, ∀ v, ∀ l : power_series_order_ideal g → ℤ, u τ (v + fun i => (l i : ℝ)) =
    eval_product_coeff_relation (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ)) * u τ v) ∧
  ∀ (γ : GermExpressionBound g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ exi_130 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ v, ‖u (arithmeticAction_1 γ.1 τ) v‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k
def polynomial_differential_condition_6 : Prop := ∀ g, (∀ τ ∈ exi_130 g, Function.Surjective (eve_101 τ) ∧ ∀ (γ : GermExpressionBound g) v,
    transform_period_vector γ.1 τ (eve_101 τ v) = eve_101 (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v)) ∧
  ∀ (Γ : Subgroup (GermExpressionBound g)) k m f, HolomorphicJacobiData Γ k m f ↔
    DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ exi_130 g} ∧ jacobi_transformation_law Γ k m (transform_germ_unique m f)

theorem transpose_mul_eq_dot_single {R ι : Type} [CommRing R] [Fintype ι] (p q : ι → R) :
    (commuting_span_involution_bound n q)ᵀ * commuting_span_involution_bound n p = (q ⬝ᵥ p) • single 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [commuting_span_involution_bound, Matrix.mul_apply, dotProduct, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem mul_column_eq_column_mul_vec_1 {R ι κ : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (p : ι → R) : A * commuting_span_involution_bound n p = commuting_span_involution_bound n (A *ᵥ p) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [commuting_span_involution_bound, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem commuting_span_bound_add {R ι : Type} [AddZeroClass R] (p q : ι → R) : commuting_span_involution_bound n (p + q) = commuting_span_involution_bound n p + commuting_span_involution_bound n q := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [commuting_span_involution_bound]
theorem map_span_matrix {R S ι : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (p : ι → R) :
    (commuting_span_involution_bound n p).map f = commuting_span_involution_bound n fun i => f (p i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [commuting_span_involution_bound, h]
theorem combined_theta_data_apply (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) (y : Fin n → ℂ) :
    exists_combined_theta_data (τ, eve_101 τ v, y) = field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (eta_100 y + mem_of_automorphic_norm_identity τ v • single 0 0 1) := by
  have a : derivation_to_triples τ * exists_nonzero_twisted_power_sum (commuting_span_involution_bound n v) = commuting_span_involution_bound n (eve_101 τ v) := by rw [exists_nonzero_twisted_power_sum, map_span_matrix _ ofReal_zero, mul_column_eq_column_mul_vec_1]; rfl
  have b : exists_nonzero_twisted_power_sum (commuting_span_involution_bound n v).toRows₂ = commuting_span_involution_bound n fun j => (v (.inr j) : ℂ) := map_span_matrix _ ofReal_zero fun j => v (.inr j)
  rw [field_range_le_of_ratios_generate, a, b, transpose_mul_eq_dot_single, transpose_mul_eq_dot_single, dotProduct_comm (eve_101 τ v), exists_combined_theta_data, mem_of_automorphic_norm_identity]
  congr 2
  module

end is_admissible_matrix.subfield_descent
