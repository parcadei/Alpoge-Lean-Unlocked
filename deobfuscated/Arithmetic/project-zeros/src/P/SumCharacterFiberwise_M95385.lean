module

public import P.FinsetSumMem_M44888

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.LogarithmicEstimates_2
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : Set X}

theorem sum_character_fiberwise (h : AdditivePairingCone K) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] (u : (Σ b, σ b) → X) (hu : ∀ k, u k ∈ K) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ fun b => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u ⟨b, α⟩ := by
  have key : ∀ t : Finset β, prime_power_fiber_scaling_finset_sum (t.sigma fun _ => Finset.univ) u =
      prime_power_fiber_scaling_finset_sum t fun b => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u ⟨b, α⟩ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (∅ : Finset β).sigma (fun b => (Finset.univ : Finset (σ b))) = ∅ := by ext x; simp
      rw [he, sum_empty_eq_zero, sum_empty_eq_zero]
    | @insert b t hb ih =>
      have hsplit : (insert b t).sigma (fun _ => (Finset.univ : Finset (σ _))) =
          (Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b) ∪
            t.sigma fun _ => Finset.univ := by
        ext ⟨a, α⟩
        simp only [Finset.mem_union, Finset.mem_sigma, Finset.mem_insert, Finset.mem_univ, and_true,
          Finset.mem_map, Function.Embedding.sigmaMk_apply, true_and]
        constructor
        · rintro (rfl | ha)
          · exact Or.inl ⟨α, rfl⟩
          · exact Or.inr ha
        · rintro (⟨x, hx⟩ | ha)
          · exact Or.inl (congrArg Sigma.fst hx).symm
          · exact Or.inr ha
      have hd : Disjoint ((Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b))
          (t.sigma fun _ => Finset.univ) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, α⟩ h1 h2
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h1
        have hab : b = a := congrArg Sigma.fst hx
        rw [Finset.mem_sigma] at h2
        exact hb (hab ▸ h2.1)
      rw [hsplit, finset_sum_character_union h hd (fun k _ => hu k), ih,
        finset_sum_character_map h _ _ (fun k _ => hu k),
        uniformized_polar_family_bound h hb (fun j _ => finset_sum_mem h _ fun α _ => hu ⟨j, α⟩)]
      rfl
  rw [← key Finset.univ, Finset.univ_sigma_univ]

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.LogarithmicEstimates_2
