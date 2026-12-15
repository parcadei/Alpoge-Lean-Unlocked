import P.IndependentEvaluationCriterion_M37953

noncomputable section

open Matrix w_arith.Hyperbolic_1 w_arith.Hyperbolic_1.MonomialExpansion_1

namespace w_arith.Hyperbolic_1.Log_1.IndependentColumns_1

private lemma exists_independent_spanning_family_2 {c P : ℕ} (W : Submodule ℂ (Space_1 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → Space_1 P, LinearIndependent ℂ s ∧ (∀ i, s i ∈ W) ∧
      Submodule.span ℂ (Set.range s) = W := by
  let b := Module.finBasisOfFinrankEq ℂ W hW
  refine ⟨fun i => (b i : Space_1 P), b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun i => (b i).2, ?_⟩
  have h : Set.range (fun i => (b i : Space_1 P)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem exists_spanning_family {c P : ℕ} (W : Submodule ℂ (Space_1 P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → Space_1 P, Submodule.span ℂ (Set.range s) = W := by
  obtain ⟨s, -, -, hs⟩ := exists_independent_spanning_family_2 W hW
  exact ⟨s, hs⟩

theorem exists_nonzero_minor_1 {c R P : ℕ} (V : Fin R → Space_1 P)
    (hV : Module.finrank ℂ (Submodule.span ℂ (Set.range V)) = c + 1) :
    ∃ p : (Fin (c + 1) → Fin R) × (Fin (c + 1) → Fin P), (Matrix.of fun a b => V (p.1 a) (p.2 b)).det ≠ 0 := by
  obtain ⟨s, hli, h_ne_zero_245, -⟩ := exists_independent_spanning_family_2 _ hV
  choose lam homogeneous_pred using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_ne_zero_245 a)
  obtain ⟨β, hβ⟩ := independent_evaluation_criterion s hli
  by_contra szp_100
  simp only [not_exists, not_not] at szp_100
  apply hβ
  have hM : (Matrix.of fun a b => s a (β b)) = Matrix.of lam * Matrix.of (fun i b => V i (β b)) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← homogeneous_pred a]
    simp [Finset.sum_apply]
  rw [hM, ← Matrix.det_transpose, Matrix.transpose_mul, aeval_det_mul_eq_sum_update_row]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : (Matrix.of fun a b => (Matrix.of (fun i b => V i (β b)))ᵀ a (p b)) =
      (Matrix.of fun a b => V (p a) (β b))ᵀ := by
    ext a b; simp
  rw [h, Matrix.det_transpose, show (Matrix.of fun a b => V (p a) (β b)).det = 0 from szp_100 (p, β), mul_zero]

theorem exists_independent_orthogonal_family {c P : ℕ} (W : Submodule ℂ (Space_1 P)) (hW : Module.finrank ℂ W = c + 1)
    (a e : Space_1 P) (he : e ∈ W) (hae : a ⬝ᵥ e = 1) :
    ∃ f : Fin c → Space_1 P, LinearIndependent ℂ f ∧ ∀ j, f j ∈ W ∧ a ⬝ᵥ f j = 0 := by
  let φ : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => a ⬝ᵥ (w : Space_1 P)
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hrange : LinearMap.range φ = ⊤ := by
    refine eq_top_iff.2 fun t _ => ⟨t • ⟨e, he⟩, ?_⟩
    simp [φ, dotProduct_smul, hae]
  have hk : Module.finrank ℂ (LinearMap.ker φ) = c := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hW] at h
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker φ) hk
  refine ⟨fun j => ((b j : W) : Space_1 P), ?_, fun j => ⟨(b j : W).2, ?_⟩⟩
  · exact (b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)).map' W.subtype
      (Submodule.ker_subtype W)
  · have h := (b j).2
    rw [LinearMap.mem_ker] at h
    exact h

end w_arith.Hyperbolic_1.Log_1.IndependentColumns_1
