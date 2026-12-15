module

public import P.PiRepresentation_M64843
public import P.ExistsIrreducibleFamily_M04028
public import P.RepresentationEquivCompatibility_M89108
public import P.PiRepresentationApply_M27406
public import P.SchurIntertwinerDimension_M08450
public import P.RepresentationInvariantZeroOfSubsingle_M93005

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DedekindArithmetic_9

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem representation_invariant_condition {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ G W) :
    group_module_condition_1 (G := G) (fun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) => Module.finrank ℂ (ρ.linHom τ).invariants) := by
  refine ⟨?_, ?_⟩
  · intro V V' _ _ _ _ _ _ ρ ρ' h
    obtain ⟨e⟩ := h
    exact representation_sum_compatibility ρ ρ' τ e
  · intro V V' _ _ _ _ _ _ ρ σ
    exact representation_equiv_compatibility ρ σ τ

open Classical in
theorem representation_invariant_reduction {N : galois_group_data G} (hN : group_module_condition_1 N) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (τ : Representation ℂ G W),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants := by
  obtain ⟨k, E, _, _, _, σ, hirr, hcov⟩ := exists_irreducible_family (G := G)
  obtain ⟨a, h_arg_1638⟩ : ∃ a : Fin k → ℕ, ∀ j, a j =
      if ∃ i < j, Nonempty ((σ i).Equiv (σ j)) then 0 else N (E j) (σ j) := ⟨_, fun _ => rfl⟩
  refine ⟨∀ j, Fin (a j) → E j, inferInstance, inferInstance, inferInstance,
    pi_representation fun j => pi_representation fun _ : Fin (a j) => σ j, ?_⟩
  intro V _ _ _ ρ
  refine eq_of_eq_on_irreducibles hN (representation_invariant_condition _) ?_ ρ
  intro U _ _ _ π hπ
  show N U π = Module.finrank ℂ (π.linHom (pi_representation fun j => pi_representation fun _ : Fin (a j) => σ j)).invariants
  simp only [representation_invariant_direct_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨j₁, hj₁⟩ := hcov U π hπ
  set S : Finset (Fin k) := Finset.univ.filter fun j => Nonempty (π.Equiv (σ j)) with hS
  have h_loc_22759 : S.Nonempty := ⟨j₁, by simp [S, hj₁]⟩
  obtain ⟨j₀, h_le_7395, h_loc_21585⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
    ⟨S.min' h_loc_22759, S.min'_mem h_loc_22759, fun j hj => S.min'_le j hj⟩
  have degree_budget : Nonempty (π.Equiv (σ j₀)) := by simpa [S] using h_le_7395
  have stable_subspace_of_commuting_span : ∀ j, Nonempty (π.Equiv (σ j)) → j₀ ≤ j := fun j hj => h_loc_21585 j (by simp [S, hj])
  obtain ⟨f₀⟩ := degree_budget
  have ha₀ : a j₀ = N (E j₀) (σ j₀) := by
    rw [h_arg_1638, if_neg]
    rintro ⟨i, hi, ⟨e⟩⟩
    exact absurd (stable_subspace_of_commuting_span i ⟨f₀.trans e.symm⟩) (not_le.mpr hi)
  have ha : ∀ j, j ≠ j₀ → Nonempty (π.Equiv (σ j)) → a j = 0 := by
    intro j eva_108 hn
    obtain ⟨f⟩ := hn
    have hlt : j₀ < j := lt_of_le_of_ne (stable_subspace_of_commuting_span j ⟨f⟩) (Ne.symm eva_108)
    rw [h_arg_1638, if_pos ⟨j₀, hlt, ⟨f₀.symm.trans f⟩⟩]
  have key : ∀ j, a j * Module.finrank ℂ (π.linHom (σ j)).invariants =
      if j = j₀ then N (E j₀) (σ j₀) else 0 := by
    intro j
    rw [schur_intertwiner_dimension π (σ j) hπ (hirr j)]
    by_cases h_loc_15441 : j = j₀
    · subst h_loc_15441
      rw [if_pos ⟨f₀⟩, if_pos rfl, ha₀, mul_one]
    · rw [if_neg h_loc_15441]
      by_cases hn : Nonempty (π.Equiv (σ j))
      · rw [ha j h_loc_15441 hn, zero_mul]
      · rw [if_neg hn, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hN.1 U (E j₀) π (σ j₀) ⟨f₀⟩

end

end ExtendedRiemannHypothesis_1.DedekindArithmetic_9
