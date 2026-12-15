module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField ProperIntegralSchemeData

variable {k : Type} [Field k] [NumberField k] (V : ProperIntegralSchemeData k)

private theorem parameter_coordinate_eq_cast (θ : 𝓞 k) :
    V.exists_homogeneous_tensor_poly θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [exists_homogeneous_tensor_poly, integral_parameter_coordinate, div_self (V.diagonal_generator_ne_zero_1 0)]

private theorem tensor_coordinate_even (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.exists_homogeneous_tensor_poly θ ⟨2 * i.val, by have := i.isLt; omega⟩ = V.coord i / V.coord 0 := by
  have h₁ : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = i :=
    Fin.ext (by simp)
  have h₂ : 2 * i.val % 2 = 0 := by omega
  simp only [exists_homogeneous_tensor_poly, integral_parameter_coordinate, h₁, h₂, pow_zero, mul_one]

private theorem scalar_mem_adjoin_tensor_coordinates (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (c : k) :
    algebraMap k V.K c ∈ IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) := by
  let f : k →ₐ[ℚ] V.K := (algebraMap k V.K).toRatAlgHom
  have hθ : f (θ : k) ∈ IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) := by
    have : f (θ : k) = V.exists_homogeneous_tensor_poly θ ⟨1, by omega⟩ := (parameter_coordinate_eq_cast V θ).symm
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hc : f c ∈ (IntermediateField.adjoin ℚ {(θ : k)}).map f := by
    refine ⟨c, ?_, rfl⟩
    rw [hgen]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
  exact IntermediateField.adjoin_simple_le_iff.mpr hθ hc

private theorem mem_adjoin_tensor_coordinates (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (b : Fin (V.M + 1)) {z : V.K}
    (hz : z ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) :
    z ∈ IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) := by
  set L := IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ))
  have hmem : ∀ i : Fin (V.M + 1), V.coord i / V.coord 0 ∈ L := fun i => by
    rw [← tensor_coordinate_even V θ i]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    beta_reduce
    have h : V.coord i / V.coord b = (V.coord i / V.coord 0) / (V.coord b / V.coord 0) := by
      rw [div_div_div_cancel_right₀ (V.diagonal_generator_ne_zero_1 0)]
    rw [h]
    exact L.div_mem (hmem i) (hmem b)
  | algebraMap c => exact scalar_mem_adjoin_tensor_coordinates V θ hgen c
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

omit [NumberField k] in
private theorem chart_mem_adjoin_ratios (b : Fin (V.M + 1))
    [Nonempty (V.exists_chart_for_parameter_fiber b).1] (s : Γ(V.X, (V.exists_chart_for_parameter_fiber b).1)) :
    V.X.germToFunctionField (V.exists_chart_for_parameter_fiber b).1 s ∈
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b) := by
  rw [← V.chart_relation_iff b]
  intro x hx
  exact ⟨V.X.presheaf.germ (V.exists_chart_for_parameter_fiber b).1 x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField V.X hx s⟩

theorem intermediate_extension_height_bound : homogeneous_tensor_coordinates_generate_field := by
  intro k _ _ V θ _ hgen
  obtain ⟨b, hb⟩ := V.exists_chart_mem (Nonempty.some inferInstance)
  have : Nonempty (V.exists_chart_for_parameter_fiber b).1 := ⟨⟨_, hb⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X (V.exists_chart_for_parameter_fiber b).1 (V.exists_chart_for_parameter_fiber b).2
  have h_loc_2874 : ∀ s : Γ(V.X, (V.exists_chart_for_parameter_fiber b).1),
      algebraMap Γ(V.X, (V.exists_chart_for_parameter_fiber b).1) V.K s ∈
        IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) := fun s =>
    mem_adjoin_tensor_coordinates V θ hgen b (chart_mem_adjoin_ratios V b s)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V.X, (V.exists_chart_for_parameter_fiber b).1)) y
  show IsLocalization.mk' V.K a s ∈ _
  rw [IsFractionRing.mk'_eq_div]
  exact IntermediateField.div_mem _ (h_loc_2874 a) (h_loc_2874 s)

end w_arith.V.SchemeSetting_1
