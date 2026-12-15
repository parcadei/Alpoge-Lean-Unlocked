module
public import P.LocalizationRelationOfWeightedSumEqZer_M25304
public import P.PolynomialDegreeCondition_M13695

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable (B : Type) {K ι : Type} [CommRing B] [Field K] [Algebra B K]

def witt_transform_of_linear_independent (y : ι → K) : Subalgebra B K :=
  Algebra.adjoin B (Set.range fun p : ι × ι => y p.1 / y p.2)

theorem div_mem_coordinate_field (y : ι → K) (a c : ι) : y a / y c ∈ witt_transform_of_linear_independent B y :=
  Algebra.subset_adjoin ⟨(a, c), rfl⟩

theorem chart_coordinate_le_transform (y : ι → K) (c : ι) : exists_chart_for_parameter_fiber B y c ≤ witt_transform_of_linear_independent B y :=
  Algebra.adjoin_mono (by rintro _ ⟨a, rfl⟩; exact ⟨(a, c), rfl⟩)

def coordinate_ratio_unit {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (witt_transform_of_linear_independent B y)ˣ where
  val := ⟨y a / y o, div_mem_coordinate_field B y a o⟩
  inv := ⟨y o / y a, div_mem_coordinate_field B y o a⟩
  val_inv := Subtype.ext (by simp [div_mul_div_cancel₀ (hy o), hy a])
  inv_val := Subtype.ext (by simp [div_mul_div_cancel₀ (hy a), hy o])

def chart_base_change (y : ι → K) (c : ι) : exists_chart_for_parameter_fiber B y c →ₐ[B] witt_transform_of_linear_independent B y :=
  Subalgebra.inclusion (chart_coordinate_le_transform B y c)

def coordinate_estimate_map (y : ι → K) (o : ι) (m : ℕ) : local_sq_error_cutoff_estimate B y m →ₗ[B] witt_transform_of_linear_independent B y where
  toFun s := ⟨s / y o ^ m, chart_coordinate_le_transform B y o (normalized_aeval_mem_chart_1 s.2 o)⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' _ _ := Subtype.ext (smul_div_assoc _ _ _)

abbrev witt_constraint_polynomials (y : ι → K) : Ideal (MvPolynomial ι B) := RingHom.ker (aeval (R := B) y)

variable (T : Type) [CommRing T] [Algebra B T]

def tensor_coordinate_unit_1 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (T ⊗[B] witt_transform_of_linear_independent B y)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := B) (A := T) (B := witt_transform_of_linear_independent B y)).toMonoidHom
    (coordinate_ratio_unit B hy o a)

abbrev evaluation_ideal (y : ι → K) : Ideal (MvPolynomial ι T) :=
  (witt_constraint_polynomials B y).map (MvPolynomial.map (algebraMap B T))

def base_change_functional {M : Type} [AddCommGroup M] [Module B M] (l : M →ₗ[B] B) : T ⊗[B] M →ₗ[T] T :=
  (AlgebraTensorModule.rid B T T).toLinearMap ∘ₗ l.baseChange T

def chart_ratios_regular_after_base_change (y : ι → K) : Prop :=
  ∀ a c, (1 : T) ⊗ₜ[B] (⟨_, div_coordinate_mem_chart_1 y a c⟩ : exists_chart_for_parameter_fiber B y c) ∈
    nonZeroDivisors (T ⊗[B] exists_chart_for_parameter_fiber B y c)

def coordinate_tuple_condition (y : ι → K) : Prop :=
  ∀ c, Function.Injective (Algebra.TensorProduct.map (AlgHom.id T T) (chart_base_change B y c))

def coordinate_order_condition {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → Function.Injective ((coordinate_estimate_map B y o m).baseChange T) ∧
    ∀ z : T ⊗[B] witt_transform_of_linear_independent B y, (∀ c, (((tensor_coordinate_unit_1 B T hy o c)⁻¹ : (T ⊗[B] witt_transform_of_linear_independent B y)ˣ) :
      T ⊗[B] witt_transform_of_linear_independent B y) ^ m * z ∈ coordinate_subalgebra T (tensor_coordinate_unit_1 B T hy o) c) ↔
        z ∈ LinearMap.range ((coordinate_estimate_map B y o m).baseChange T)

def PointTransferHypotheses [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  Function.Injective (algebraMap T (T ⊗[B] witt_transform_of_linear_independent B y)) ∧ coordinate_tuple_condition B T y ∧
    HomogeneousVanishingPoint (evaluation_ideal B T y) (tensor_coordinate_unit_1 B T hy o) ∧
    (∀ q m, n ≤ m → quotient_homogeneous_piece_growth (evaluation_ideal B T y) q m) ∧ coordinate_order_condition B T hy o n

def coordinate_factor_2 {A : Type} [CommRing A] {g : ℕ} (u : A) (i : Fin g) : A :=
  if (i : ℕ) = 0 then 1 else u

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
