module
public import P.SequenceBound_M90933
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1.EffectiveForm_1

open MvPolynomial w_arith.V.EffectiveForm_1

theorem polynomial_specialization_size_bound {G : ℕ → ℕ} (hnorm : Pol_100.rational_matrix_height_condition G) (h_loc_11860 : Pol_100.IsIntegralPlanePresentation G)
    (hgen : Field.coordinate_condition_of_specialization) {ι F K : Type} [Fintype ι] [Field F] [Field K] [CharZero K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m : ℕ}
    (hx : polynomial_coordinate_family_condition T ρ x) (hρ : ∀ i ∉ T, Bounded_1 m (ρ i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → K) (hw : Specialises_1 w x) (h_loc_345 : ∀ i ∉ T, aeval w (ρ i) = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => w t)
    (stable_subspace_of_commuting_span : ¬ Exceptional_1 (G (max m (G m))) fun t : T => x t) (h : MvPolynomial ι ℤ)
    (hh : Bounded_1 m h) (eva_108 : aeval w h ≠ 0) : aeval x h ≠ 0 := by
  intro house_zero_2
  apply stable_subspace_of_commuting_span
  have h_loc_14210 : polynomial_coordinate_family_condition T ρ w := hgen ι K F T ρ w x hw h_loc_345 hx
  have halg : ∀ l, Alg_102 (G m) (fun t : T => w t) (w l) :=
    h_loc_11860 m ι K T ρ w hcard hρ h_loc_14210
  let E : FinitelyIndexedField := { K := K, τ := {t // t ∈ T}, y := fun t => w t, indep := hind }
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hnorm E (max m (G m)) ι w Subtype.val h rfl
    (fun l => Alg_102.mono (le_max_right _ _) (halg l)) (Bounded_1.mono (le_max_left _ _) hh) eva_108
  exact ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913 F x hw house_zero_2⟩

end Corollaries_1.GeneratedCotangent_1.EffectiveForm_1
