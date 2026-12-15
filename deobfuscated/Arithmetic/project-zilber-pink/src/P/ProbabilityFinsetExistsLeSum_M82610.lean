module
public import P.RealLinearOfComplexMatrix_M91282
public import P.UniformizationOfEncodingBounds_M64431

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.ResidueFinset_2
open Ari_102 PrimeLocalAnalysis

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem probability_finset_exists_le_sum {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, thi_100 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (ResidueSums.measure_eq_zero_of_forall_not_1 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ResidueSums.measure_le_add_of_cover (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem basis_lift_congruence (b : Module.Basis D ℤ O) {q : ℕ} (x : mem_of_coordinate_extension D q) (y : mem_of_coordinate_extension D m) (c : D → ℕ)
    (h : ∀ j, ((x j).val : ℤ) = ((y j).val : ℤ) + (m : ℤ) * (c j : ℤ)) :
    exists_uniform_adjoint_residual_bound b x = exists_uniform_adjoint_residual_bound b y + (m : ℤ) • ∑ j, ((c j : ℕ) : ℤ) • b j := by
  simp only [com_125.Field.exists_uniform_adjoint_residual_bound, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem uniform_coordinate_reduction_bound {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → characteristic_locus → mem_of_coordinate_extension D (q α)} (hX : siegel_uniformization_1 fun o α => X α o)
    {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → characteristic_locus → mem_of_coordinate_extension D m) (Q : (α : σ) → characteristic_locus → (D → Fin (q α / m))),
      siegel_uniformization_1 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, thi_100 (fun o => exists_uniform_adjoint_residual_bound (b α) (X α o) ≠
          exists_uniform_adjoint_residual_bound (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  haveI : ∀ p : σ × D, NeZero (q p.1) := fun p => inferInstance
  let X' : (p : σ × D) → characteristic_locus → ZMod (q p.1) := fun p o => X p.1 o p.2
  let e : ((α : σ) → mem_of_coordinate_extension D (q α)) ≃ ((p : σ × D) → ZMod (q p.1)) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g α j => g (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX' : siegel_uniformization_1 fun o p => X' p o := FiniteMeasureModels.siegel_uniformization_comp_equiv hX e
  have h_loc_25227 : Indep (fun o p => X' p o) Z := by
    refine ResidueSums.indep_of_observable_left hXZ ?_
    intro o o' h
    funext p
    exact congrFun (congrFun h p.1) p.2
  obtain ⟨E, Q, hU, hI, hE⟩ := uniformization_of_indep_local (q := fun p : σ × D => q p.1) hX' int_109 h_loc_25227 (m := m)
    (fun p => hm p.1)
  let e' : ((p : σ × D) → ZMod m × Fin (q p.1 / m)) ≃ ((α : σ) → mem_of_coordinate_extension D m × (D → Fin (q α / m))) :=
    { toFun := fun g α => (fun j => (g (α, j)).1, fun j => (g (α, j)).2)
      invFun := fun f p => ((f p.1).1 p.2, (f p.1).2 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α o j => E (α, j) o, fun α o j => Q (α, j) o, ?_, ?_, ?_⟩
  · exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e'
  · refine ResidueSums.indep_of_observable_left hI ?_
    intro o o' h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · funext α j
      exact congrFun h1 (α, j)
    · funext α j
      exact congrFun h2 (α, j)
    · funext α j
      exact congrFun h3 (α, j)
  · intro α
    have hsub : ∀ o, exists_uniform_adjoint_residual_bound (b α) (X α o) ≠
        exists_uniform_adjoint_residual_bound (b α) (fun j => E (α, j) o) + (m : ℤ) • ∑ j, (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) • b α j →
        ∃ j ∈ (Finset.univ : Finset D), Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (X' (α, j)) o ≠
          Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) := by
      intro o eva_108
      by_contra szp_100
      push_neg at szp_100
      exact eva_108 (basis_lift_congruence (b α) (X α o) (fun j => E (α, j) o) (fun j => (Q (α, j) o : ℕ))
        (fun j => szp_100 j (Finset.mem_univ j)))
    calc _ ≤ _ := ResidueSums.event_functional_mono hsub
      _ ≤ ∑ j : D, thi_100 (fun o => Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (X' (α, j)) o ≠
            Ari_102.PrimeLocalAnalysis.exists_uniform_adjoint_residual_bound (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ)) :=
          probability_finset_exists_le_sum _ _
      _ ≤ ∑ _j : D, (m : ℝ) / q α := Finset.sum_le_sum fun j _ => hE (α, j)
      _ = Fintype.card D * (m : ℝ) / q α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end com_125.Field.ResidueFinset_2
