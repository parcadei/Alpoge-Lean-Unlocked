module

public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

namespace w_arith.Roth_1.Subspace_1
open NumberField

private lemma sum_equiv_fin_erase {K : Type} [AddCommMonoid K] {r : ℕ} (I : Finset (Fin r))
    (j₀ : Fin r) (g : Fin r → K) :
    ∑ i, g ((I.erase j₀).equivFin.symm i) = ∑ j ∈ I.erase j₀, g j := by
  rw [Equiv.sum_comp (I.erase j₀).equivFin.symm (fun s => g s)]
  exact Finset.sum_coe_sort _ g

theorem finite_polynomial_height_bound : polynomial_uniformity_of_abc_and_size := by
  intro h_arg_6830 h_arg_13000 K _ _ T r a I j₀ degree_budget
  classical
  by_cases ha : a j₀ = 0
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, -, -, stable_subspace_of_commuting_span⟩
    exact stable_subspace_of_commuting_span.2.1 j₀ degree_budget (by simp [ha])
  let e : Fin (I.erase j₀).card ≃ {j // j ∈ I.erase j₀} := (I.erase j₀).equivFin.symm
  let a' : Fin (I.erase j₀).card → K := fun i => -a (e i) / a j₀
  obtain ⟨A, hA⟩ := h_arg_6830 (I.erase j₀).card (Module.finrank ℚ K)
  let C : ℝ := A * (1 + formHeight_1 a' + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T))
  let f : (Fin r → K) → (Fin (I.erase j₀).card → K) := fun x i => x (e i)
  have h_loc_17787 : ∀ i, ((e i : {j // j ∈ I.erase j₀}) : Fin r) ∈ I :=
    fun i => Finset.mem_of_mem_erase (e i).2
  refine Set.Finite.of_finite_image (f := f) ((h_arg_13000 K _ C).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx0, -, hxu, stable_subspace_of_commuting_span⟩, rfl⟩
    have h_le_3987 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
      have h := stable_subspace_of_commuting_span.2.2.1
      simp only at h
      rw [← Finset.add_sum_erase I _ degree_budget, hx0, mul_one] at h
      linear_combination h
    have eval_weighted_homogeneous_smul_1 : ∀ J : Finset (Fin (I.erase j₀).card),
        ∑ i ∈ J, a' i * f x i = -(a j₀)⁻¹ * ∑ i ∈ J, a (e i) * x (e i) := by
      intro J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a', f]
      ring
    refine hA K rfl T a' (f x) (fun i => hxu _ (h_loc_17787 i)) ?_ ?_
    · rw [eval_weighted_homogeneous_smul_1,
        sum_equiv_fin_erase I j₀ (fun j => a j * x j), h_le_3987, neg_mul_neg, inv_mul_cancel₀ ha]
    · intro J blo_104 h
      let emb : Fin (I.erase j₀).card ↪ Fin r :=
        e.toEmbedding.trans (Function.Embedding.subtype _)
      have h_subset_3 : J.map emb ⊂ I := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j₀, degree_budget, ?_⟩
        · intro j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
          exact h_loc_17787 i
        · intro hj
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
          exact Finset.ne_of_mem_erase (e i).2 hi
      have eva_108 := stable_subspace_of_commuting_span.2.2.2 _ h_subset_3 (blo_104.map)
      rw [Finset.sum_map] at eva_108
      rw [eval_weighted_homogeneous_smul_1] at h
      exact eva_108 ((mul_eq_zero.1 h).resolve_left (by simpa using ha))
  · rintro x ⟨hx0, hx1, -, -⟩ y ⟨hy0, hy1, -, -⟩ hxy
    funext j
    by_cases h_le_1637 : j ∈ I
    · by_cases hj : j = j₀
      · rw [hj, hx0, hy0]
      · have hm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hj, h_le_1637⟩
        have := congrFun hxy (e.symm ⟨j, hm⟩)
        simpa [f] using this
    · rw [hx1 j h_le_1637, hy1 j h_le_1637]

end w_arith.Roth_1.Subspace_1
