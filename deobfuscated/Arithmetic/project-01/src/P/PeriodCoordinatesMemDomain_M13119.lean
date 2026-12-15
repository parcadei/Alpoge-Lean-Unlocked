module
public import P.TriangularIndexWeightNonneg_M26089

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def upper_triangular_weight_1 (g : ℕ) (p : upper_triangular_indices g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def period_coordinates_on_grid (v : ℝ × (upper_triangular_indices g → ℝ)) : polynomial_grid g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + upper_triangular_weight_1 g p * I

theorem period_coordinates_mem_domain (v : ℝ × (upper_triangular_indices g → ℝ)) : period_coordinates_on_grid v ∈ complex_coordinate_domain g := by
  change Siegel_1 (symmetric_matrix_of_upper fun p => period_coordinates_on_grid v (some p))
  refine ⟨symmetric_matrix_of_upper_is_symm _, ?_⟩
  have h1 : (symmetric_matrix_of_upper fun p => period_coordinates_on_grid v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, symmetric_matrix_of_upper_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [period_coordinates_on_grid, upper_triangular_weight_1, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, period_coordinates_on_grid, upper_triangular_weight_1, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [period_coordinates_on_grid, upper_triangular_weight_1, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def polynomial_phase (M d : ℕ) (m : upper_triangular_indices g → ℤ) (F : polynomial_index_space_1 g) (v : ℝ × (upper_triangular_indices g → ℝ)) : ℂ :=
  holomorphic_subalgebra.exists_countable_compatible_extension F (period_coordinates_on_grid v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + upper_triangular_weight_1 g p * I) / (M : ℂ) ^ 2))

private theorem continuous_lattice_polynomial (M d : ℕ) (m : upper_triangular_indices g → ℤ) (F : polynomial_index_space_1 g) :
    Continuous (polynomial_phase M d m F) := by
  have hP : Continuous (period_coordinates_on_grid (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => holomorphic_subalgebra.exists_countable_compatible_extension F (period_coordinates_on_grid v) :=
    (holomorphic_subalgebra.cont_diff_on_extension F).continuousOn.comp_continuous hP period_coordinates_mem_domain
  unfold polynomial_phase
  fun_prop

private theorem indexed_functional_add (M d : ℕ) (m : upper_triangular_indices g → ℤ) (F G : polynomial_index_space_1 g) (v) :
    polynomial_phase M d m (F + G) v = polynomial_phase M d m F v + polynomial_phase M d m G v := by
  have h := holomorphic_subalgebra.extend_apply_coe_1 (F + G) ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩
  simp only [polynomial_phase, h, holomorphic_subalgebra.extend_apply_coe_1 F ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩,
    holomorphic_subalgebra.extend_apply_coe_1 G ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩]
  change ((F : complex_coordinate_domain g → ℂ) _ + (G : complex_coordinate_domain g → ℂ) _) * _ * _ = _
  ring

private theorem indexed_functional_smul (M d : ℕ) (m : upper_triangular_indices g → ℤ) (c : ℂ) (F : polynomial_index_space_1 g) (v) :
    polynomial_phase M d m (c • F) v = c * polynomial_phase M d m F v := by
  have h := holomorphic_subalgebra.extend_apply_coe_1 (c • F) ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩
  simp only [polynomial_phase, h, holomorphic_subalgebra.extend_apply_coe_1 F ⟨period_coordinates_on_grid v, period_coordinates_mem_domain v⟩]
  change (c * (F : complex_coordinate_domain g → ℂ) _) * _ * _ = _
  ring

def fourier_coefficient_linear_map (M d : ℕ) (m : upper_triangular_indices g → ℤ) : polynomial_index_space_1 g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (upper_triangular_indices g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : upper_triangular_indices g → ℝ) (fun _ => (M : ℝ) ^ 2),
      polynomial_phase M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : upper_triangular_indices g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [indexed_functional_add]
    rw [MeasureTheory.integral_add ((continuous_lattice_polynomial M d m F).continuousOn.integrableOn_compact hK)
      ((continuous_lattice_polynomial M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [indexed_functional_smul, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end w_arith.AbelianHeights_1
