module
public import P.ThetaCoordinateProducts_M73951
public import P.ExistsEmbeddingTensorRetraction_M93004
public import P.ExistsUniformTraceBound_M96476

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open MvPolynomial Module w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem mem_subring_of_initial_coeffs (symmetric_lift_of_box : Fin N × Fin (S.r + 1)) : y symmetric_lift_of_box ∈ gen (theta_coordinate_products θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inr symmetric_lift_of_box), rfl⟩

theorem scalar_mem_theta_gen (ia : Fin p × Fin S.ω.g) : algebraMap S.E C (lam ia) ∈ gen (theta_coordinate_products θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inl ia), rfl⟩

theorem algebra_map_mem_of_abs_le_one (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (t : S.k) :
    algebraMap S.k C t ∈ gen (theta_coordinate_products θ lam y) := by
  have h_subset_118 : algebraMap S.k C θ ∈ gen (theta_coordinate_products θ lam y) := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have ht : t ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have is_unit_of_matrix_base_change : (IntermediateField.adjoin ℚ {θ}).map (IsScalarTower.toAlgHom ℚ S.k C) ≤ gen (theta_coordinate_products θ lam y) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h_subset_118)
  exact is_unit_of_matrix_base_change ⟨t, ht, rfl⟩

def exi_109 (j : Fin N) (l : Fin (S.r + 1)) : gen (theta_coordinate_products θ lam y) := ⟨y (j, l), mem_subring_of_initial_coeffs S θ lam y (j, l)⟩

def chart_coordinate_entry (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : C :=
  (n j : C)⁻¹ * ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m)) (S.ω.c a (o j) l)

theorem theta_product_mem_gen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : chart_coordinate_entry S lam y n o j i l ∈ gen (theta_coordinate_products θ lam y) := by
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (scalar_mem_theta_gen S θ lam y _) ?_)
  exact integer_integrality_condition_2.aeval_mem_of_integral_coeffs (gen (theta_coordinate_products θ lam y)).toSubalgebra (algebra_map_mem_of_abs_le_one S θ lam y hθ)
    (fun m => mem_subring_of_initial_coeffs S θ lam y (j, m)) _

def coeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N)
    (i : Fin p) (l : Fin (S.r + 1)) : gen (theta_coordinate_products θ lam y) :=
  ⟨chart_coordinate_entry S lam y n o j i l, theta_product_mem_gen S θ lam y hθ n o j i l⟩

def row_100 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j₀ : Fin N) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (J : Fin d → Fin p) : gen (theta_coordinate_products θ lam y) :=
  (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aev_100 t (exi_109 S θ lam y j₀ l)).det

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
