import P.TrdegOfIndependentCoordinatePolynomial_M34713
import P.PadicComplexValuation_M67588

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.H.G
open finite_scale_index finite_scale_index.H finite_scale_index.lie_matrix_subgroup Matrix PolynomialMethods.K
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data)
variable {s : Sc} {i j n : ℕ} {D : IsHypersurfacePresentation}
def determinant_product_equations (s : Sc) (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c, ScaleDominates s c j ∧ P c
def presentation_matrix_norm (D : IsHypersurfacePresentation) := NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : modular_matrix_condition_3 => h D
def presentation_matrix (D : IsHypersurfacePresentation) := NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : finite_variable_polynomial_degree_condition => h D
def presentation_norm (D : IsHypersurfacePresentation) := NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : H.minimal_prime_count_and_generator_bounds => h D
def domain_scale_data (D : IsHypersurfacePresentation) := NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : differentiability_condition_2 => h D
def hypersurface_norm_data (D : IsHypersurfacePresentation) := NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : differential_reduction_polynomial_criterion => h D
def matrix_norm_scale_1 (n : ℕ) := NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : SiegelGeometry.weighted_degree_sequence_condition.polynomial_expansion_property_2 => h (Fin n × Fin n)
theorem exists_factorial_unit_bound (s : Sc) (K : ℝ) (a k : ℕ) [h : ScaleDominates s (a + k) i] (e : K ≤ a := by push_cast; rfl) :
    determinant_product_equations s i fun c => ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := ⟨_, h, map_pow_and_aeval_of_map_mul_right e k⟩
structure Z (s : Sc) (D : IsHypersurfacePresentation) : Prop extends ReductionBounds D s.R where
  exists_bounded_integer_kernel_generators : has_normalized_inverse_data s.R (scaled_mul_mem_filtration D.L ℝ) ∧ has_normalized_inverse_data s.R (scaled_mul_mem_filtration D.L ℝ)⁻¹
  dot_product_ad_eq : has_normalized_inverse_data s.R (scaled_mul_mem_filtration D.L ℂ) ∧ has_normalized_inverse_data s.R (scaled_mul_mem_filtration D.L ℂ)⁻¹
  w : has_normalized_inverse_data s.R (etale_solution_span_pow ((scaled_mul_mem_filtration D.L ℤ).det • (scaled_mul_mem_filtration D.L ℤ).adjugate))
  dt : ScaleDominates s (scaled_mul_mem_filtration D.L ℤ).det.natAbs 0
theorem Z.o153732 (z : Z s D) : ScaleDominates s D.n 0 := ⟨z.sz.1⟩
theorem matrix_submodule_bound_combined {a b c : ℕ} (p : a ≤ s.arithmetic_function_family_of_intertwining j) (q : b ≤ s.arithmetic_function_family_of_intertwining j) (r : c ≤ s.arithmetic_function_family_of_intertwining j) : a + (b + c) ≤ s.arithmetic_function_family_of_intertwining (j + 1) :=
  le_trans (by omega) (o097893 s (3 * s.arithmetic_function_family_of_intertwining j) _)
section
variable {X K : Type} [NormedField K] {w : X → ℝ → Prop} {m : X → ℝ} {M M' : X → transform_compatible n K}
variable (s w m) in
def uniform_transform_bound_at_index (j : ℕ) (M : X → transform_compatible n K) : Prop := uniform_transform_bound_3 w m (s.arithmetic_function_family_of_intertwining j) M
theorem uniform_transform_bound_at_index.up (h : uniform_transform_bound_at_index s w m i M) (j : ℕ) (l : i ≤ j := by omega) : uniform_transform_bound_at_index s w m j M := uniform_transform_bound_3.up h (s.up l)
theorem uniform_transform_bound_at_index.matrix_evaluations_eq_on_domain [ScaleDominates s n 0] (h : uniform_transform_bound_at_index s w 1 i M) (k : uniform_transform_bound_at_index s w m j M') : uniform_transform_bound_at_index s w m (max i j + 1) fun x => M x * M' x :=
  (uniform_transform_bound_3.matrix_evaluations_eq_on_domain h k).up (matrix_submodule_bound_combined (o097893 s n _) s.up s.up)
theorem uniform_transform_bound_at_index.r [ScaleDominates s n 0] (h : uniform_transform_bound_at_index s w m i M) (k : uniform_transform_bound_at_index s w 1 j M') : uniform_transform_bound_at_index s w m (max i j + 1) fun x => M x * M' x :=
  (uniform_transform_bound_3.r h k).up (matrix_submodule_bound_combined (o097893 s n _) s.up s.up)
theorem uniform_transform_bound_at_index.add (h : uniform_transform_bound_at_index s w m i M) (k : uniform_transform_bound_at_index s w m j M') : uniform_transform_bound_at_index s w m (max i j + 1) fun x => M x + M' x :=
  (uniform_transform_bound_3.add h k).up (matrix_submodule_bound_combined (o097893 s 2 _) s.up s.up)
theorem uniform_transform_bound_at_index.fg_adjoin_and_is_transcendence_basis (h : uniform_transform_bound_at_index s w m i M) (k : uniform_transform_bound_at_index s w m j M') : uniform_transform_bound_at_index s w m (max i j + 1) fun x => M x - M' x :=
  (uniform_transform_bound_3.fg_adjoin_and_is_transcendence_basis h k).up (matrix_submodule_bound_combined (o097893 s 2 _) s.up s.up)
theorem uniform_transform_bound_at_index.exi_106 (h : uniform_transform_bound_at_index s w m i M) : uniform_transform_bound_at_index s w m i fun x => -M x := uniform_transform_bound_3.exi_106 h
theorem uniform_transform_bound_at_index.trdeg_of_independent_coordinate_polynomials (h : uniform_transform_bound_at_index s w m i M) : uniform_transform_bound_at_index s w m i fun x => (M x)ᵀ := uniform_transform_bound_3.trdeg_of_independent_coordinate_polynomials h
theorem uniform_transform_bound_at_index.smul (h : uniform_transform_bound_at_index s w m i M) (r : K) (e : ‖r‖ ≤ (2 : ℕ) := by norm_num) : uniform_transform_bound_at_index s w m (i + 1) fun x => r • M x :=
  (uniform_transform_bound_3.smul r e h).up (o097893 s _ _)
theorem uniform_transform_bound_at_index.const {C : transform_compatible n K} (h : has_normalized_inverse_data s.R C) : uniform_transform_bound_at_index s w 1 0 fun _ => C := uniform_transform_bound_3.const h
theorem uniform_transform_bound_at_index.tendsto_of_flat_valuation_transfer : uniform_transform_bound_at_index s w 1 0 fun _ => (1 : transform_compatible n K) := uniform_transform_bound_3.tendsto_of_flat_valuation_transfer.up (Nat.zero_le _)
theorem uniform_transform_bound_at_index.exists_complex_lattice_realization (h : ∀ x B, w x B → has_normalized_inverse_data B (M x)) : uniform_transform_bound_at_index s w 1 0 M := (uniform_transform_bound_3.exists_complex_lattice_realization h).up (o097893 s 1 _)
theorem uniform_transform_bound_at_index.wt (h : ∀ x B, w x B → has_normalized_inverse_data (m x) (M x)) : uniform_transform_bound_at_index s w m 0 M := (uniform_transform_bound_3.wt h).up (Nat.zero_le _)
theorem uniform_transform_bound_at_index.exists_spanning_families_of_power_bound (z : Z s D) {v : X → complex_coordinate_condition D.n K} (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ s.R ∨ ‖v x‖ ≤ B) :
    uniform_transform_bound_at_index s w 1 3 fun x => ad D.L K (v x) :=
  have := z.o153732
  have r : (1 : ℝ) ≤ s.R := Nat.one_le_cast.2 (o097893 s 1 0)
  (uniform_transform_bound_3.exists_spanning_families_of_power_bound z.sz s.R fun x B b p => (h x B b p).elim (·.trans (by nlinarith)) (·.trans (by nlinarith))).up
    (o097893 s (D.n * (s.arithmetic_function_family_of_intertwining 0 * s.arithmetic_function_family_of_intertwining 0) + 1) 3)
end
end PolynomialMethods.H.G
