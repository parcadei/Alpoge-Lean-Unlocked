module

public import P.ReachableVertexLift_M18967

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.MetricApproximationData.MetricMonotonicity

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]


variable (S : MetricApproximationData 𝔏 X)

theorem reachable_vertex_lift_mono (SmallRangeSequence : Set (Mri_100 𝔏)) (n : X) {k k' : ℕ} (h : k ≤ k') :
    S.reachable_vertex_lift SmallRangeSequence n k ⊆ S.reachable_vertex_lift SmallRangeSequence n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun m hm => Or.inl hm

theorem reachable_add_steps (SmallRangeSequence : Set (Mri_100 𝔏)) {n m : X} {j : ℕ} (hm : m ∈ S.reachable_vertex_lift SmallRangeSequence n j) (i : ℕ) :
    S.reachable_vertex_lift SmallRangeSequence m i ⊆ S.reachable_vertex_lift SmallRangeSequence n (j + i) := by
  induction i with
  | zero =>
    intro μ hμ
    have h : μ = m := hμ
    subst h
    exact hm
  | succ i ih =>
    rintro μ (hμ | ⟨n', hn', z, hz, rfl⟩)
    · exact Or.inl (ih hμ)
    · exact Or.inr ⟨n', ih hn', z, hz, rfl⟩

theorem small_range_cases {SmallRangeSequence : Set (Mri_100 𝔏)} {Λ μ : X} (hμ : μ ∈ S.reachable_vertex_lift SmallRangeSequence Λ 2) :
    μ = Λ ∨ (∃ z ∈ SmallRangeSequence, μ = S.R Λ z) ∨ ∃ z ∈ SmallRangeSequence, ∃ w ∈ SmallRangeSequence, μ = S.R (S.R Λ z) w := by
  rcases hμ with (hμ | ⟨n', hn', z, hz, rfl⟩) | ⟨n', hn', w, hw, rfl⟩
  · exact Or.inl hμ
  · have h : n' = Λ := hn'
    subst h
    exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · rcases hn' with hn' | ⟨n'', hn'', z, hz, rfl⟩
    · have h : n' = Λ := hn'
      subst h
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · have h : n'' = Λ := hn''
      subst h
      exact Or.inr (Or.inr ⟨z, hz, w, hw, rfl⟩)

theorem abs_pairing_sub_le_dist_mul_dist {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : Mri_100 𝔏} (hy : admissible_field_set y) :
    |S.b y m - S.b y m'| ≤ isi_100 y * dist m m' := by
  have h0 : admissible_field_set (0 : Mri_100 𝔏) := Mri_100.projection_eq_zero_of_galois
  have h := S.abs_sub_le_mul_dist m hm m' hm' y 0 hy h0
  rw [S.eq_zero_of_derivation_relation m hm, S.eq_zero_of_derivation_relation m' hm', sub_zero, sub_zero] at h
  exact h

end ExtendedRiemannHypothesis_1.Sub_100.MetricApproximationData.MetricMonotonicity

