module
public import P.BoundedOfPderivRelations_M56104
public import P.TangentMinorCrossIdentity_M76276
public import P.AevalSpecialise_M69208
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.CotangentGenerators
open NumberField MvPolynomial w_arith.V.EffectiveForm_1

variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_arg_4678 : Type} [Fintype h_arg_4678]
  {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousMatrixFamily ρ} {F : Type} [Field F] [Algebra k F]
  {ι T : Type} {x : ι → F} {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {canonical_transform : T → ι → MvPolynomial ι ℤ} {m hecke_transform : ℕ}

theorem power_series_coordinate_specialization_1 (hD : effective_coset_condition_1 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (h_loc_6906 : x h_mem_467 = algebraMap k F θ)
    (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467)) (h_loc_20842 : ∀ t l, Bounded_1 hecke_transform (canonical_transform t l))
    (h_le_1648 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (canonical_transform t l)) (a : Fin ω.g)
    (t : T) : Sized_1 w J 1 (2 * m + hecke_transform) (coordinate_power_series ω o w definable_exists_of_reindexing a t) := by
  have hr := hD.succ_rank_le_genus
  have hc := hD.exists_bounded_coeff_lift
  have h_loc_16179 : ∀ l, Sized_1 w J 0 g (aeval (fun l ↦ w (definable_exists_of_reindexing l)) (ω.c a o l)) := by
    intro l
    obtain ⟨q, hq, hs⟩ := hc a o l
    set y : Option (Fin (r + 1)) → MvPowerSeries T F := fun o' ↦ o'.elim (w h_mem_467) (w ∘ definable_exists_of_reindexing)
    have hy : y none = algebraMap k (MvPowerSeries T F) θ := by
      simp only [y, Option.elim_none, h_loc_4089, h_loc_6906, ← IsScalarTower.algebraMap_apply]
    have hspec := aeval_specialize_none (L := MvPowerSeries T F) θ q y hy
    rw [hs] at hspec
    have h_loc_8868 : aeval y q = aeval w (rename (fun o' ↦ o'.elim h_mem_467 definable_exists_of_reindexing) q) := by
      rw [aeval_rename]
      exact congrArg (fun z ↦ aeval z q) (funext fun o' ↦ by cases o' <;> rfl)
    have h_loc_17172 : aeval (fun l ↦ w (definable_exists_of_reindexing l)) (ω.c a o l) =
        aeval w (rename (fun o' ↦ o'.elim h_mem_467 definable_exists_of_reindexing) q) := by
      rw [← h_loc_8868]
      simp only [MvPolynomial.aeval_def, algebraMap_int_eq] at hspec ⊢
      rw [RingHom.ext_int (algebraMap ℤ (MvPowerSeries T F)) (Int.castRingHom _)]
      exact hspec.symm
    rw [h_loc_17172]
    exact integral_independence_card_bound (Bounded_1.rename _ hq)
  have h_loc_5629 : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), Sized_1 w J 1 (g + hecke_transform)
      (aeval (fun l ↦ w (definable_exists_of_reindexing l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (definable_exists_of_reindexing l))) := by
    intro l _
    simpa using (h_loc_16179 l).mul (sized_partial_derivative h_loc_20842 h_le_1648 t (definable_exists_of_reindexing l))
  have hsum := Sized_1.pol_100 Finset.univ h_loc_5629
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.mono (by omega)

theorem power_series_bound_of_effective_coset (hD : effective_coset_condition_1 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (h_loc_6906 : x h_mem_467 = algebraMap k F θ)
    (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467)) (h_loc_20842 : ∀ t l, Bounded_1 hecke_transform (canonical_transform t l))
    (h_le_1648 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (canonical_transform t l)) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    Sized_1 w J n (n * (2 * m + hecke_transform + n)) (period_coordinate_series ω o w definable_exists_of_reindexing ν I) := by
  have h := Sized_1.det (M := Matrix.of fun i j ↦ coordinate_power_series ω o w definable_exists_of_reindexing (I i) (ν j))
    (fun i j ↦ power_series_coordinate_specialization_1 hD hgm o definable_exists_of_reindexing h_mem_467 h_loc_6906 h_loc_4089 h_loc_20842 h_le_1648 (I i) (ν j))
  simpa [period_coordinate_series, Fintype.card_fin] using h

end Corollaries_1.GeneratedCotangent_1.CotangentGenerators
