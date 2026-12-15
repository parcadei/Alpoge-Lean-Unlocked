module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.ExistsDescendedAction_M55468

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem independent_family_prime_power_bound {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_2340 : UltrafilterBoxFamily G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, Alg_102 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (SiegelGeometryCoreHypotheses : ι → E) (hspec : is_specialization_over E W SiegelGeometryCoreHypotheses)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded_1 (G^[50] m) h → aeval SiegelGeometryCoreHypotheses h = 0 → aeval W h = 0)
    (σ : E →+* E) (a b : κ → ι) (hab : ∀ j, SiegelGeometryCoreHypotheses (b j) = σ (SiegelGeometryCoreHypotheses (a j))) : Specialises_1 (W ∘ a) (W ∘ b) := by
  let B : FinitelyIndexedField := { K := Ω₁, τ := T', y := fun t => W t, indep := hind }
  refine h_loc_2340 B m κ (W ∘ a) ⟨hcard, hκ, fun j => hsize (a j)⟩ Ω₁ (W ∘ b) fun h hb h0 => ?_
  have h1 : aeval (SiegelGeometryCoreHypotheses ∘ a) h = 0 := by
    have e1 : aeval W (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (W ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    have e2 : aeval SiegelGeometryCoreHypotheses (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (SiegelGeometryCoreHypotheses ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    rw [← e2]
    exact hspec _ (by rw [e1, h0])
  have h2 : aeval (SiegelGeometryCoreHypotheses ∘ b) h = 0 := by
    have e : (SiegelGeometryCoreHypotheses ∘ b) = fun j => σ.toIntAlgHom ((SiegelGeometryCoreHypotheses ∘ a) j) := funext fun j => hab j
    rw [e, ← MvPolynomial.comp_aeval_apply]
    simp [h1]
  have h3 := hrel (rename b h) ((hb.mono (hG.iterate_le_size_add_mul (by norm_num : 1 ≤ 50) le_rfl)).rename b)
    (by rw [aeval_rename]; exact h2)
  rwa [aeval_rename] at h3

theorem exists_subset_shift_of_norm_le {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_2340 : UltrafilterBoxFamily G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, Alg_102 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (SiegelGeometryCoreHypotheses : ι → E) (hspec : is_specialization_over E W SiegelGeometryCoreHypotheses)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded_1 (G^[50] m) h → aeval SiegelGeometryCoreHypotheses h = 0 → aeval W h = 0)
    (σ : E ≃+* E) (a b : κ → ι) (hab : ∀ j, SiegelGeometryCoreHypotheses (b j) = σ (SiegelGeometryCoreHypotheses (a j))) :
    ∃ s : Ω₁ ≃+* Ω₁, ∀ j, s (W (a j)) = W (b j) :=
  exists_automorphism_of_mutual_specialization (W ∘ a) (W ∘ b)
    (independent_family_prime_power_bound hG h_loc_2340 W T' hind m hsize hcard hκ SiegelGeometryCoreHypotheses hspec hrel σ a b hab)
    (independent_family_prime_power_bound hG h_loc_2340 W T' hind m hsize hcard hκ SiegelGeometryCoreHypotheses hspec hrel σ.symm.toRingHom b a fun j => by
      rw [hab j]; simp)

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
