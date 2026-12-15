module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.ArithmeticBasis
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

theorem flat_model_function_field_bound {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
    {a : L →+* base_field} {ψ : K →+* F} {g : ℕ} (hL : additive_lattice_condition) (hB : integral_subgroup_condition) (hψ : ProperFlatModel a ψ)
    (m : AffineFunctionFieldModel L K g) (σ : base_field →+* ℂ) :
    m.archimedean_contribution (σ.comp a) = archimedean_height σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have eva_108 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis eva_108 σ).symm

theorem affine_model_of_proper_flat {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
    {a : L →+* base_field} {ψ : K →+* F} {g : ℕ} (hL : additive_lattice_condition) (hB : integral_subgroup_condition) (hψ : ProperFlatModel a ψ)
    (m : AffineFunctionFieldModel L K g) (hm : m.Regular_1) : plane_parametrization_condition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have eva_108 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr eva_108, fun σ => ?_⟩
  rw [← flat_model_function_field_bound hL hB hψ m σ]
  exact hm _

theorem exists_normal_closure_valuations (k : WittHomogeneityHypotheses) (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K)
    (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim) (hm : m.Regular_1) (hg : A.dim ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra base_field F) (ψ : A.coordinate_field_of_two_families →+* F),
      ProperFlatModel (algebraMap K base_field) ψ ∧ lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
      plane_parametrization_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ coordinate_field_hom_condition A (algebraMap K base_field) ψ A.dim := by
  have K₀ := k.toWittCoordinateRelations
  obtain ⟨R, C, int_109⟩ := k.dedekind_uniform_bounds_ackermann
  have hg' : 0 < A.dim := Nat.pos_of_ne_zero hg
  obtain ⟨_, τ, n, u, W, T, hn, hτ, -, hu, -⟩ := int_109 0 K A
  obtain ⟨M₀, h_arg_6128, hω⟩ := K₀.torsion_coordinate_value
  have hM : 0 < 2 * n * M₀ A.dim := by have := h_arg_6128 A.dim; positivity
  have leibniz_defect_le_1 : Even (2 * n * M₀ A.dim) := (even_two.mul_right n).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.dual_intermediate_polynomial_property _ _ hM τ leibniz_defect_le_1 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ leibniz_defect_le_1 hτ E x hx hg' (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := k.between _ _ hM τ leibniz_defect_le_1 hτ E x hx K A _ n u hu ((dvd_mul_left n 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dual_field_algebra_property E F a j _ φ₀ x₀ sp
  have r := affine_model_of_proper_flat K₀.dual_additive_lattice_condition K₀.dual_integral_subgroup_condition b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  exact ⟨F, _, _, ψ, b.closure, K₀.dual_polynomial_continuity_condition.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, r,
    k.arithmetic_lattice_condition_holds _ _ hM τ leibniz_defect_le_1 hτ E x hx K F A _ u ψ j hg' b⟩

end w_arith.AbelianHeights_1.RelativeForm_1.ArithmeticBasis
