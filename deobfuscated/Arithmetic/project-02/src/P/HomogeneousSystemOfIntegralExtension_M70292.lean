import P.ExistsValuationExtensionAdjoin_M04435
noncomputable section
namespace w_arith.EffectiveForm_1
namespace AdjoinedCoordinates
open MvPolynomial V.SchemeSetting_1 SearchHeights_1

def homogeneous_system_of_integral_extension (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem exists_primitive_residue_multiple (E : List Sea_100) (x y : ℕ → ℂ) (hy : ∀ c ∈ E, c.val (exists_iterate_close_to_constant x y) = 0)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)) :
    ∃ θ : ℂ, IsIntegral (IntermediateField.adjoin ℚ (Set.range x)) θ ∧
      ∃ q : ℕ → Polynomial (IntermediateField.adjoin ℚ (Set.range x)), ∀ θ' : ℂ,
        Polynomial.aeval θ' (minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ) = 0 →
          ∀ c ∈ E, c.val (exists_iterate_close_to_constant x fun i => if i < exists_uniform_lattice_bound_1 E then Polynomial.aeval θ' (q i) else 0) = 0 := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let S : Set ℂ := Set.range fun i : Fin (exists_uniform_lattice_bound_1 E) => y i
  have hint : ∀ s ∈ S, IsIntegral K s := by
    rintro _ ⟨i, rfl⟩
    exact (halg i).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K S) := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K S)
  have h_loc_5862 : IsIntegral K α := IsIntegral.of_finite K α
  have hθ : IsIntegral K (α : ℂ) := h_loc_5862.map (IntermediateField.val _)
  have hq : ∀ i, ∃ q : Polynomial K, i < exists_uniform_lattice_bound_1 E → Polynomial.aeval (α : ℂ) q = y i := by
    intro i
    by_cases hi : i < exists_uniform_lattice_bound_1 E
    · have hmem : (⟨y i, IntermediateField.subset_adjoin K S ⟨⟨i, hi⟩, rfl⟩⟩ : IntermediateField.adjoin K S) ∈
          (Algebra.adjoin K {α} : Subalgebra K (IntermediateField.adjoin K S)) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_5862.isAlgebraic, hα]
        exact Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨q, hq⟩ := hmem
      refine ⟨q, fun _ => ?_⟩
      have h1 : ((Polynomial.aeval α q : IntermediateField.adjoin K S) : ℂ) = y i := congrArg Subtype.val hq
      rw [← h1]
      exact Polynomial.aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin K S)) α q
    · exact ⟨0, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨α, hθ, q, fun θ' h_loc_10794 c hc => ?_⟩
  let F := IntermediateField.adjoin K {(α : ℂ)}
  let g : F := IntermediateField.AdjoinSimple.gen K (α : ℂ)
  let v : ℕ → F := homogeneous_relation_matrix (fun j => algebraMap K F (homogeneous_system_of_integral_extension x j)) fun i => if i < exists_uniform_lattice_bound_1 E then Polynomial.aeval g (q i) else 0
  have wed_100 : c.val v = 0 := by
    apply Subtype.ext
    have e := val_map_ring_hom (IntermediateField.val F) v c
    simp only [IntermediateField.coe_val] at e
    rw [ZeroMemClass.coe_zero, ← e, map_relation_matrix_2, ← hy c hc, different_bound]
    refine relation_value_eq E hc _ _ _ fun j hj => ?_
    · simp only [hj, ite_true]
      rw [← hq j hj]
      exact (Polynomial.aeval_algHom_apply (IntermediateField.val F) g (q j)).symm
  let σ : F →ₐ[K] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv K hθ).symm
    ⟨θ', (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero hθ, h_loc_10794⟩⟩
  have hσ : σ g = θ' := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hθ _
  have h1 := congrArg σ wed_100
  rw [map_zero, ← val_map_ring_hom σ, map_relation_matrix_2] at h1
  rw [different_bound]
  refine Eq.trans ?_ h1
  congr 1
  funext j
  unfold homogeneous_relation_matrix
  by_cases h2 : j % 2 = 0
  · simp [h2, homogeneous_system_of_integral_extension]
  · by_cases h3 : j / 2 < exists_uniform_lattice_bound_1 E
    · simp only [h2, h3, ite_true, ite_false]
      rw [← Polynomial.aeval_algHom_apply, hσ]
    · simp [h2, h3]

end AdjoinedCoordinates
end w_arith.EffectiveForm_1
