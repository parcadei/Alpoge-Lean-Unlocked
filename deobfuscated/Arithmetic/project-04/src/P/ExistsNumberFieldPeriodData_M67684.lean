module
public import P.WeierstrassPeriodData_M22421
import P.DetMapIntCastReal_M28639
import P.ModularActionNeZero_M59848
import P.ExistsGaloisExtensionEmbedding_M79045
import P.ExistsInjectiveTorsionUniformization_M29278
import P.ExistsRingEquivOverCountable_M91246

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem exists_number_field_period_data {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (hΔ : W.Δ ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (WeierstrassPeriodData W p L) := by
  classical
  choose τ₀ e₀ hj he hr hw using fun σ : F →+* ℂ => exists_injective_torsion_uniformization W hΔ σ p
  have h_loc_22308 : ∀ σ : F →+* ℂ, IsAlgebraic ℚ (modular_discriminant (τ₀ σ)) := fun σ => by
    rw [hj σ]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (W.c₄ ^ 3 / W.Δ)).algHom σ.toRatAlgHom
  let s : Finset ℂ := insert (prime_complex_parameter p) (Finset.univ.image
    fun x : (F →+* ℂ) × Fin 3 × (Fin 2 → ZMod p) => modular_torsion_coordinate x.2.1 p x.2.2 (τ₀ x.1))
  have hs : ∀ x ∈ s, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact parameter_is_algebraic
    · obtain ⟨⟨σ, k, v⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact algebraic_modular_torsion_coordinate k v (h_loc_22308 σ)
  obtain ⟨L, _, _, h_loc_19729, ι, a₀, -, hsL⟩ :=
    exists_galois_extension_embedding F (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom s hs
  obtain ⟨ζ, hζ⟩ := RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_self _ _))
  have hξ : ∀ (σ : F →+* ℂ) (k : Fin 3) (v : Fin 2 → ZMod p), ∃ x : L, ι x = modular_torsion_coordinate k p v (τ₀ σ) :=
    fun σ k v => RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(σ, k, v), Finset.mem_univ _, rfl⟩)))
  choose ξ hξ using hξ
  have hinv : ∀ a : F →+* L, ι (a (W.c₄ ^ 3 / W.Δ)) = modular_discriminant (τ₀ (ι.comp a)) := fun a => (hj (ι.comp a)).symm
  have hconj : ∀ (t : L ≃ₐ[ℚ] L) (a : F →+* L), ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (t x)) ∧
        compatible_period_conjugation σ (τ₀ (ι.comp a)) (τ₀ (ι.comp ((t : L →+* L).comp a))) S := by
    intro t a
    obtain ⟨σ, hσ⟩ := exists_ring_equiv_over_countable ι (ι.comp (t : L →+* L))
    have h : σ (modular_discriminant (τ₀ (ι.comp a))) = modular_discriminant (τ₀ (ι.comp ((t : L →+* L).comp a))) := by
      rw [← hinv, ← hinv, hσ]
      rfl
    obtain ⟨S, hS⟩ := exists_matrix_of_discriminant_conjugacy (p := p) σ _ _ h
    exact ⟨S, σ, hσ, hS⟩
  choose S σ hσ hS using hconj
  exact ⟨L, inferInstance, inferInstance, ⟨{
    ι := ι
    ζ := ζ
    τ := fun a => τ₀ (ι.comp a)
    ξ := fun a => ξ (ι.comp a)
    S := S
    exists_galois_extension_of_solution := h_loc_19729
    embeds := ⟨a₀⟩
    root := hζ
    invariant := hinv
    map_torsion_coordinate_2 := fun a k v => hξ _ k v
    basis := fun a => ⟨e₀ (ι.comp a), he _, hr _, hw _⟩
    conj := fun t a => ⟨σ t a, hσ t a, hS t a⟩ }⟩⟩

end Corollaries_1.SubspaceDegree
