import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
import P.DirectionalDerivativeComp_M95539
import P.WeierstrassDedekindValuationCondition_M00724
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def exists_common_coordinate_indexing (i j : Fin g) : right_index_finset g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem sym_apply_2 (v : invariant_forms_submodule g) (i j : Fin g) : sym v i j = v (exists_common_coordinate_indexing i j) := by
  unfold sym exists_common_coordinate_indexing
  rw [of_apply]
  split_ifs <;> rfl
theorem coordinate_index_comm (i j : Fin g) : exists_common_coordinate_indexing i j = exists_common_coordinate_indexing j i := by
  unfold exists_common_coordinate_indexing
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem symmetrization_symmetric (v : invariant_forms_submodule g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, sym_apply_2, sym_apply_2, coordinate_index_comm]
theorem comparison_sym (v : invariant_forms_submodule g) : scalar_tower_polynomial_comparison (sym v) = v := by
  funext p
  unfold scalar_tower_polynomial_comparison
  rw [sym_apply_2, exists_common_coordinate_indexing, dif_pos p.2]
theorem sym_of_symmetric {A : WittCoordinateLift g} (h : Aᵀ = A) : sym (scalar_tower_polynomial_comparison A) = A := by
  ext i j
  unfold sym scalar_tower_polynomial_comparison
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem sym_injective_1 {v w : invariant_forms_submodule g} (h : sym v = sym w) : v = w := by rw [← comparison_sym v, h, comparison_sym]
def invariant_form_coordinates_1 : invariant_forms_submodule g →ₗ[ℂ] WittCoordinateLift g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [sym_apply_2, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [sym_apply_2, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def coordinates_to_invariant_forms : WittCoordinateLift g →ₗ[ℂ] invariant_forms_submodule g where
  toFun := scalar_tower_polynomial_comparison
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem sym_single_diagonal (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : right_index_finset g) (1 : ℂ)) = single a a 1 := by
  rw [← sym_of_symmetric (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [scalar_tower_polynomial_comparison, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem integral_matrix_preserves_symplectic_form_1 (R : Type) [CommRing R] (γ : GermExpressionBound g) : (integral_matrix_over_ring R γ)ᵀ * Matrix.J (Fin g) R * integral_matrix_over_ring R γ = Matrix.J (Fin g) R := by
  have blo_104 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, blo_104] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem analytic_at_sym_entry {φ : E → invariant_forms_submodule g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [sym_apply_2]
  exact analyticAt_pi_iff.1 h _
theorem directional_derivative_sym_1 {φ : E → invariant_forms_submodule g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    matrix_directional_derivative ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [matrix_directional_derivative, of_apply, sym_apply_2]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (exists_common_coordinate_indexing i j)).fderiv]
  rfl
theorem directional_derivative_const {m n : Type} (A : Matrix m n ℂ) (x z : E) : matrix_directional_derivative ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [matrix_directional_derivative]
theorem directional_derivative_from_rows {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    matrix_directional_derivative ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (matrix_directional_derivative ℂ f x z) (matrix_directional_derivative ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem analytic_at_from_rows {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem matrix_directional_derivative_const_mul {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : matrix_directional_derivative ℂ (fun y => A * f y) x z = A * matrix_directional_derivative ℂ f x z := by
  rw [matrix_directional_derivative_mul (f := fun _ => A) (fun _ _ => analyticAt_const) h, directional_derivative_const, Matrix.zero_mul, zero_add]
theorem directional_derivative_sum_smul {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    matrix_directional_derivative ℂ f x (∑ p, t p • z p) = ∑ p, t p • matrix_directional_derivative ℂ f x (z p) := by
  ext i j
  simp only [matrix_directional_derivative, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem directional_derivative_sym (v z : invariant_forms_submodule g) : matrix_directional_derivative ℂ (fun y => sym y) v z = sym z := by
  have h1 := directional_derivative_sym_1 (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem analytic_at_den_entry (γ : GermExpressionBound g) (v : invariant_forms_submodule g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (analytic_at_entry_mul (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (analytic_at_sym_entry analyticAt_id) i j).add analyticAt_const

theorem symplectic_block_pairing (τ a b : WittCoordinateLift g) : (fromRows τ (1 : WittCoordinateLift g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem analytic_independence_property : analytic_independence_of_valuation_continuity := by
  intro _ analytic_criterion g γ v z hd
  have exi_115 : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (analytic_at_det (analytic_at_den_entry γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (analytic_criterion g v).2 γ hd
  have h1 := directional_derivative_congr_2 (𝕜 := ℂ) (exi_115.mono fun y hy => ((analytic_criterion g y).2 γ hy).2.2.1) z
  rw [matrix_directional_derivative_const_mul (f := fun y => fromRows (sym y) (1 : WittCoordinateLift g)) _
      (analytic_at_from_rows (f' := fun _ => 1) (analytic_at_sym_entry analyticAt_id) fun _ _ => analyticAt_const),
    matrix_directional_derivative_mul (f := fun y => fromRows (sym (act_on_analytic_coordinates γ y)) (1 : WittCoordinateLift g))
      (analytic_at_from_rows (f' := fun _ => 1) (analytic_at_sym_entry han) fun _ _ => analyticAt_const) (analytic_at_den_entry γ v),
    directional_derivative_from_rows, directional_derivative_from_rows, directional_derivative_const, directional_derivative_sym_1 han.differentiableAt, directional_derivative_sym] at h1
  have h2 := congrArg (fun A => (integral_matrix_over_ring ℂ γ * fromRows (sym v) (1 : WittCoordinateLift g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (coordinate_linear_map_2 g) (Fin g) ℂ, (integral_matrix_over_ring ℂ γ * fromRows (sym v) (1 : WittCoordinateLift g))ᵀ * Matrix.J (Fin g) ℂ *
      (integral_matrix_over_ring ℂ γ * A) = (fromRows (sym v) (1 : WittCoordinateLift g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← integral_matrix_preserves_symplectic_form_1 ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (coordinate_linear_map_2 g) (Fin g) ℂ) (j k : WittCoordinateLift g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, symplectic_block_pairing, symplectic_block_pairing, symplectic_block_pairing, symmetrization_symmetric, symmetrization_symmetric] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def is_analytic_matrix {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem sum_mem_function_space {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem finset_prod_mem {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem constant_mem_function_space (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem is_analytic_matrix.const {m n : Type} (A : Matrix m n ℂ) : is_analytic_matrix 𝓜 fun _ => A := fun _ _ => constant_mem_function_space _
theorem is_analytic_matrix.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : is_analytic_matrix 𝓜 f)
    (h' : is_analytic_matrix 𝓜 f') : is_analytic_matrix 𝓜 fun v => f v * f' v := fun i j =>
  sum_mem_function_space Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem is_analytic_matrix.trdeg_of_independent_coordinate_polynomials {m n : Type} {f : X → Matrix m n ℂ} (h : is_analytic_matrix 𝓜 f) : is_analytic_matrix 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem is_analytic_matrix.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : is_analytic_matrix 𝓜 f) :
    is_analytic_matrix 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem is_analytic_matrix.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : is_analytic_matrix 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sum_mem_function_space _ fun σ => 𝓜.mul_mem (constant_mem_function_space _) (finset_prod_mem _ fun i => h (σ i) i)
theorem is_analytic_matrix.exists_spanning_families_of_power_bound {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : is_analytic_matrix 𝓜 f) :
    is_analytic_matrix 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine is_analytic_matrix.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact constant_mem_function_space _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem is_analytic_matrix.exi_104 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : is_analytic_matrix 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : is_analytic_matrix 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.exists_spanning_families_of_power_bound.smul hd
end

end SiegelGeometry.holds_for_admissible_forms
