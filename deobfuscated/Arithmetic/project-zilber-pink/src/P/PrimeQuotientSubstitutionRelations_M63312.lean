import P.RationalBoxApproximation_M64158

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.local_conjugate_weight_compatibility
open Matrix SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem prime_quotient_substitution_relations (l1 : coefficientNorm_1) : differential_continuity_condition.local_conjugate_weight_compatibility := by
  intro g 𝔥 G _ a j w D γ 𝔨 le
  obtain ⟨φ, ψ, h1, h2⟩ := D.rat γ
  have mp : ∀ U V : Set (upper_half_plane_relation g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (real_span_of_rational_matrices U).map ψ = real_span_of_rational_matrices V := fun U V s h => by
    rw [real_span_of_rational_matrices, real_span_of_rational_matrices, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → real_span_of_rational_matrices (𝔩 : Set (upper_half_plane_relation g ℚ)) ≤ real_span_of_rational_matrices 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_loc_10035 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_loc_10035 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_loc_10035 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have dot_product_singleton_words := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := real_span_of_rational_matrices 𝔥) (q := real_span_of_rational_matrices 𝔥) fun Y h => dot_product_singleton_words.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, int_109, e⟩ := dot_product_singleton_words.ge Y.2
      exact ⟨⟨Z, int_109⟩, Subtype.ext e⟩
  refine ⟨h_loc_10035, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ exists_uniform_specialization_bounds 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, spe_100⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (spe_100 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, int_109, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : real_span_of_rational_matrices (𝔥 : Set (upper_half_plane_relation g ℚ))) = ⟨Z, mono _ le int_109⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', int_109, c'⟩, e⟩

end differential_continuity_condition.local_conjugate_weight_compatibility
