module
public import P.WittGrowthCondition_M00354

public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial

private theorem exists_finite_homogeneous_generators {ι B : Type u} [Finite ι] [CommRing B]
    [IsNoetherianRing B] (𝔞 : Ideal (MvPolynomial ι B))
    (depth_mul_dist_le : ∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) :
    ∃ (b : ℕ) (g : Fin b → MvPolynomial ι B) (t : Fin b → ℕ),
      (∀ l, (g l).IsHomogeneous (t l)) ∧ Ideal.span (Set.range g) = 𝔞 := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian 𝔞)
  let N := Finset.univ.sup fun i => (s i).totalDegree
  refine ⟨n * (N + 1), fun l => homogeneousComponent (finProdFinEquiv.symm l).2
    (s (finProdFinEquiv.symm l).1), fun l => (finProdFinEquiv.symm l).2,
    fun l => homogeneousComponent_isHomogeneous _ _, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact depth_mul_dist_le _ (hs ▸ Submodule.subset_span ⟨_, rfl⟩) _
  · rw [← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← sum_homogeneousComponent (s i)]
    refine Ideal.sum_mem _ fun m hm => Ideal.subset_span ⟨finProdFinEquiv (i, ⟨m, ?_⟩), by simp⟩
    exact Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans
      (Finset.le_sup (f := fun i => (s i).totalDegree) (Finset.mem_univ i)))

theorem homogeneous_ideal_presentation : polynomial_tensor_product_condition.{u} := by
  intro hR ι B _ _ _ 𝔞 depth_mul_dist_le
  obtain ⟨b, g, t, hg, hlo_136⟩ := exists_finite_homogeneous_generators 𝔞 depth_mul_dist_le
  obtain ⟨C, h₀, h₁, global_bound_of_local_estimates, -, hD, hex⟩ := hR ι B 1 b (fun _ l => g l) 0 (fun l => t l)
    fun _ l _ => ⟨t l, by simp, hg l⟩
  refine ⟨C, h₀, fun k => by simp [global_bound_of_local_estimates], fun v => ?_, hex⟩
  have hmul : ∀ u k, (C.diff 0).mulVec u k = ∑ l, g l * u (Fin.cast h₁.symm l) := by
    intro u k
    simp only [Matrix.mulVec, dotProduct, hD]
    exact Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp
  constructor
  · rintro ⟨u, rfl⟩ k
    rw [hmul, ← hlo_136]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro wed_100
    have : Subsingleton (Fin (C.rank 0)) := by rw [h₀]; infer_instance
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp
      (hlo_136 ▸ wed_100 (Fin.cast h₀.symm 0))
    refine ⟨fun l => c (Fin.cast h₁ l), funext fun k => ?_⟩
    rw [hmul, Subsingleton.elim k (Fin.cast h₀.symm 0), ← hc]
    simp [mul_comm]

end w_arith.AbelianHeights_1.curve_open_pair_data
