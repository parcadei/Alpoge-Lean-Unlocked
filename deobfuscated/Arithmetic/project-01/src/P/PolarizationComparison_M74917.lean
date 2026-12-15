import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem Closed_1.closed_subset_ambient {W : Set A} (hW : Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem auxiliary_space_mono {W W' : Set A} (h : W ⊆ W') : prime_degree_bounds_map_cast_int_matrix R W ⊆ prime_degree_bounds_map_cast_int_matrix R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem SubspaceCorrespondence.polarization_comparison (h : SubspaceCorrespondence X 𝓕 R) : SubspaceCorrespondence X 𝓕 (flip R) where
  mem τ τ' hR := (h.mem τ' τ hR).symm
  left τ hτ := by
    obtain ⟨τ', hR⟩ := h.right τ hτ
    exact ⟨τ', hR⟩
  right τ' hτ' := by
    obtain ⟨τ, hR⟩ := h.left τ' hτ'
    exact ⟨τ, hR⟩
  fwd f hf := by
    obtain ⟨f', hf', hiff⟩ := h.bwd f hf
    exact ⟨f', hf', fun τ τ' hR => (hiff τ' τ hR).symm⟩
  bwd f' hf' := by
    obtain ⟨f, hf, hiff⟩ := h.fwd f' hf'
    exact ⟨f, hf, fun τ τ' hR => (hiff τ' τ hR).symm⟩

private theorem SubspaceCorrespondence.mem_of_related_mem_core (h : SubspaceCorrespondence X 𝓕 R) {W : Set A} (hW : Closed_1 X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ prime_degree_bounds_map_cast_int_matrix R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, h_loc_7330⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' h_loc_7330).1 (hσ.2 f hf))

private theorem SubspaceCorrespondence.closed_auxiliary_space (h : SubspaceCorrespondence X 𝓕 R) {W : Set A} (hW : Closed_1 X 𝓕 W) :
    Closed_1 X 𝓕 (prime_degree_bounds_map_cast_int_matrix R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', h_mem_816⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (h_mem_816 f' ⟨hf', f, hf, hiff⟩)

private theorem SubspaceCorrespondence.flip_space_involutive (h : SubspaceCorrespondence X 𝓕 R) {W : Set A} (hW : Closed_1 X 𝓕 W) :
    prime_degree_bounds_map_cast_int_matrix (flip R) (prime_degree_bounds_map_cast_int_matrix R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.mem_of_related_mem_core hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.closed_subset_ambient hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem SubspaceCorrespondence.domain_condition_core (h : SubspaceCorrespondence X 𝓕 R) {W : Set A} (hW : matrix_domain_condition X 𝓕 W) :
    matrix_domain_condition X 𝓕 (prime_degree_bounds_map_cast_int_matrix R W) := by
  obtain ⟨h_cont_42, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.closed_auxiliary_space h_cont_42, ?_, fun Y Z hY int_109 h_loc_1991 => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (h_cont_42.closed_subset_ambient hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.polarization_comparison
  have hcover : W ⊆ prime_degree_bounds_map_cast_int_matrix (flip R) Y ∪ prime_degree_bounds_map_cast_int_matrix (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (h_cont_42.closed_subset_ambient hσ)
    rcases h_loc_1991 ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.closed_auxiliary_space hY) (hr.closed_auxiliary_space int_109) hcover with hW' | hW'
  · left
    exact (auxiliary_space_mono hW').trans (hr.flip_space_involutive hY).subset
  · right
    exact (auxiliary_space_mono hW').trans (hr.flip_space_involutive int_109).subset

private theorem SubspaceCorrespondence.interpolation_subset_core (h : SubspaceCorrespondence X 𝓕 R) (W : Set A) :
    exists_convex_interpolation_data X 𝓕 W ⊆ exists_convex_interpolation_data X 𝓕 (prime_degree_bounds_map_cast_int_matrix R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => prime_degree_bounds_map_cast_int_matrix R (c i), fun i j hij => ?_, fun i => ⟨h.domain_condition_core (hsub i).1,
    auxiliary_space_mono (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (auxiliary_space_mono hlt.le) fun heq => hlt.ne ?_
  rw [← h.flip_space_involutive (hsub i).1.1, ← h.flip_space_involutive (hsub j).1.1]
  exact congrArg (prime_degree_bounds_map_cast_int_matrix (flip R)) heq

end SiegelGeometry.F

theorem SiegelGeometry.F.siegel_finite_count_bound : SiegelGeometry.F.monomial_parameter_count_condition := by
  intro A X 𝓕 R h
  refine ⟨h.polarization_comparison, fun W hW => ⟨h.closed_auxiliary_space hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.mem_of_related_mem_core hW hR⟩, h.flip_space_involutive hW, h.domain_condition_core, ?_⟩⟩
  refine le_antisymm ?_ (h.interpolation_subset_core W)
  have := h.polarization_comparison.interpolation_subset_core (prime_degree_bounds_map_cast_int_matrix R W)
  rwa [h.flip_space_involutive hW] at this

