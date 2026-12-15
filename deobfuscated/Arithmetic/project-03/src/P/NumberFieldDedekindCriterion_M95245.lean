module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open NumberField

private lemma regular_on_mono_1 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {s t : Set K} (h : s ⊆ t)
    {ω : ⋀[K]^g Ω[K⁄L]} (hω : RegularOn_1 L s ω) : RegularOn_1 L t ω := by
  obtain ⟨n, a, f, hm, rfl⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (hm j).1, fun i => h ((hm j).2 i)⟩, rfl⟩

public theorem number_field_dedekind_criterion_1 : arithmetic_residue_condition_1 := by
  intro hN hP hL hR L R _ _ _ _ _ _ S _ A 𝒩 h_arg_9084 g hg ω
  ext c
  constructor
  · intro hc O hO h_loc_7541
    obtain ⟨z, hz⟩ : ∃ z, 𝒩.localRing_1 z ⊆ O := by
      rcases h_arg_9084 with h | h
      · exact hN L R S A 𝒩 h O hO h_loc_7541
      · exact hP L R S A 𝒩 h { O.toSubring with mem_or_inv_mem' := hO.1 } h_loc_7541
    exact regular_on_mono_1 hz (hc z)
  · intro hc z
    obtain ⟨O, hO, h_mem_1253, h_loc_7541⟩ := hL L R S A 𝒩 z
    have h := hR L A.coordinate_field_of_two_families g O (algebraMap L A.coordinate_field_of_two_families c • ω) hg hO
      fun O' h_loc_12522 hle => hc O' h_loc_12522 fun r => hle (h_loc_7541 r)
    rw [← h_mem_1253] at h
    exact h

end w_arith.AbelianHeights_1.Neron_1
