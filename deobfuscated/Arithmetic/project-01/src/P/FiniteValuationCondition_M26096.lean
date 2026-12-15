module
public import P.RootValuationBound_M07391

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.is_valuation_preserving
open Polynomial
open scoped NNReal

theorem finite_valuation_condition_29 : locally_scaled_valuation_of_power_basis := by
  intro E F _ _ _ _ _ _ s v p y β u hp hE hy hrep com_102
  classical
  refine ⟨fun c => ?_, fun S => ?_⟩
  · rw [IsScalarTower.algebraMap_apply base_field E F c]
    exact hE.const c
  choose a ha using hrep
  obtain ⟨K, π, hSK, h_loc_12275, uniformizer_ne_zero_1, h_loc_6046, h_loc_7200⟩ := hE.level
    (S.biUnion (fun x => Finset.univ.image (a x)) ∪ {u} ∪
      (Finset.range p).image (fun j => algebraMap base_field E (β j)))
  have haK : ∀ x ∈ S, ∀ j, a x j ∈ K := fun x hx j => hSK (Finset.mem_coe.2
    (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))))
  have hu : u ∈ K := hSK (Finset.mem_coe.2
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self u))))
  have hβ : ∀ j < p, algebraMap base_field E (β j) ∈ K := fun j hj => hSK (Finset.mem_coe.2
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj))))
  letI : Algebra K F := ((algebraMap E F).comp K.subtype).toAlgebra
  have halg : ∀ c : K, algebraMap K F c = algebraMap E F c := fun c => rfl
  obtain ⟨b, hb⟩ : ∃ b : ℕ → K, ∀ j < p, (b j : E) = algebraMap base_field E (β j) :=
    ⟨fun j => if h : j < p then ⟨_, hβ j h⟩ else 0, fun j hj => by simp [hj]⟩
  obtain ⟨h_loc_12387, h_monic_17, tangent_size_one_of_height_axioms, h_loc_14663, h_loc_14388⟩ :
      ∃ h_loc_12387 : K[X], h_loc_12387.Monic ∧ h_loc_12387 ≠ 1 ∧ h_loc_12387.natDegree = p ∧ aeval y h_loc_12387 = 0 := by
    have exists_weighted_homogeneous_monic_relation : degree (∑ j ∈ Finset.range p, C (b j) * X ^ j - C (⟨u, hu⟩ : K)) < p := by
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro j hj
        exact (degree_C_mul_X_pow_le j _).trans_lt (by exact_mod_cast Finset.mem_range.1 hj)
      · exact degree_C_le.trans_lt (by exact_mod_cast hp)
    have h_loc_3709 : (X ^ p + (∑ j ∈ Finset.range p, C (b j) * X ^ j - C (⟨u, hu⟩ : K))).degree = (p : WithBot ℕ) := by
      rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    have hnd := natDegree_eq_of_degree_eq_some h_loc_3709
    refine ⟨_, monic_X_pow_add exists_weighted_homogeneous_monic_relation, fun h => ?_, hnd, ?_⟩
    · rw [h, natDegree_one] at hnd
      omega
    · have hb' : ∀ j ∈ Finset.range p,
          algebraMap K F (b j) * y ^ j = algebraMap base_field F (β j) * y ^ j := fun j hj => by
        rw [halg, hb j (Finset.mem_range.1 hj), ← IsScalarTower.algebraMap_apply]
      simp only [map_add, map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C]
      rw [Finset.sum_congr rfl hb', halg, ← add_sub_assoc, hy]
      exact sub_self _
  have h_mem_1431 : ∀ x ∈ IntermediateField.adjoin K {y},
      ∃ c : Fin p → K, x = ∑ j, algebraMap E F (c j) * y ^ (j : ℕ) := by
    intro x hx
    have hint : IsIntegral K y := ⟨h_loc_12387, h_monic_17, by rwa [← aeval_def]⟩
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hx
    refine ⟨fun j => (P %ₘ h_loc_12387).coeff j, ?_⟩
    have h1 : aeval y P = aeval y (P %ₘ h_loc_12387) := by
      conv_lhs => rw [← modByMonic_add_div P h_loc_12387]
      simp [h_loc_14388]
    rw [h1, aeval_eq_sum_range' (h_loc_14663 ▸ natDegree_modByMonic_lt P h_monic_17 tangent_size_one_of_height_axioms),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  refine ⟨(IntermediateField.adjoin K {y}).toSubfield, π, ?_, ?_, uniformizer_ne_zero_1, h_loc_6046, ?_⟩
  · intro x hx
    refine (IntermediateField.mem_toSubfield _ _).2 ?_
    rw [ha x]
    refine sum_mem fun j _ => mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self K y) _)
    exact (IntermediateField.adjoin K {y}).algebraMap_mem ⟨a x j, haK x hx j⟩
  · refine (IntermediateField.mem_toSubfield _ _).2 ?_
    rw [IsScalarTower.algebraMap_apply base_field E F]
    exact (IntermediateField.adjoin K {y}).algebraMap_mem ⟨_, h_loc_12275⟩
  · intro x hx hx0
    obtain ⟨c, rfl⟩ := h_mem_1431 x ((IntermediateField.mem_toSubfield _ _).1 hx)
    have wed_100 := com_102 fun j => (c j : E)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      fun j => v (algebraMap E F (c j))
    rw [wed_100, hj]
    have hcj : (c j : E) ≠ 0 := by
      intro h0
      apply hx0
      rw [← v.zero_iff, wed_100, hj, h0, map_zero, map_zero]
    obtain ⟨n, hn⟩ := h_loc_7200 _ (c j).2 hcj
    exact ⟨n, by rw [Valuation.comap_apply] at hn; exact hn⟩

end w_arith.AbelianHeights_1.Dual.is_valuation_preserving
