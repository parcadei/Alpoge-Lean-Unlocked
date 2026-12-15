module
public import P.ConstantCoeffAevalRatMvPolynomial_M34214
public import P.IndexedVectorFamily_M09178
public import P.FgAdjoinAndIsTranscendenceBasis_M56140
public import P.Specialise_M96793
public import P.ExistsChartForParameterFiber_M33429
public import P.LeSizeParameter_M94570
public import P.AevalSpecialise_M69208
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem aeval_eq_of_coordinate_eq {k : Type} [Field k] {r : ℕ} (θ : k) {ι : Type}
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) {L : Type} [CommRing L] [Algebra k L] (y : ι → L)
    (hy : y h_mem_467 = algebraMap k L θ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval y (rename (fun o : Option (Fin (r + 1)) => o.elim h_mem_467 definable_exists_of_reindexing) q) =
      aeval (y ∘ definable_exists_of_reindexing) (specialise_1 θ q) := by
  rw [aeval_rename,
    aeval_specialize_none θ q (y ∘ fun o : Option (Fin (r + 1)) => o.elim h_mem_467 definable_exists_of_reindexing) hy]
  rfl

private theorem le_effective_size_parameter {m n : ℕ} (hn : n ≤ m) :
    n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ EffectiveForm_1.size_parameter m := by
  calc n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (3 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 4 := by nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    _ ≤ EffectiveForm_1.size_parameter m := by
      unfold EffectiveForm_1.size_parameter
      apply Nat.pow_le_pow_right (by omega)
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem effective_coset_coordinate_bound {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_arg_4678 : Type} [Fintype h_arg_4678] {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ)
    (hD : effective_coset_condition_1 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι) (x : ι → F) (m : ℕ)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι)
    (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l) (h_loc_6906 : x h_mem_467 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467))
    (Z : PointedFieldExtension k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_mem_190 : Z.o = o) (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l)))
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (BoundedTranscendenceData : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ)
    (hN : ∀ t j, Bounded_1 (4 * (m + 1) ^ 2) (N t j))
    (hDN : ∀ t j, aeval w BoundedTranscendenceData * MvPowerSeries.pderiv t (w j) = aeval w (N t j)) :
    ∃ P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ, (∀ I, Bounded_1 (EffectiveForm_1.size_parameter m) (P I)) ∧
      (∀ I, e (Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I) *
          algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w BoundedTranscendenceData) ^ Z.n =
        algebraMap _ _ (aeval w (P I))) ∧
      ∀ I, aeval x (P I) = aeval x BoundedTranscendenceData ^ Z.n * indexed_vector_family_1 ω z o (linear_series_coefficient w) definable_exists_of_reindexing ν I := by
  classical
  have h_loc_21209 := hD.succ_rank_le_genus
  choose q hqb hq using hD.exists_bounded_coeff_lift
  have h_loc_7706 : w h_mem_467 = algebraMap k (MvPowerSeries T F) θ := by
    rw [h_loc_4089, h_loc_6906, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl
  have h_loc_8932 : ∀ a l, aeval w (rename (fun o' : Option (Fin (r + 1)) => o'.elim h_mem_467 definable_exists_of_reindexing) (q a o l)) =
      aeval (fun l' => w (definable_exists_of_reindexing l')) (ω.c a o l) := fun a l => by
    have h := aeval_eq_of_coordinate_eq θ definable_exists_of_reindexing h_mem_467 w h_loc_7706 (q a o l)
    rw [hq] at h
    convert h using 3 <;> first | exact Subsingleton.elim _ _ | rfl
  have hcx : ∀ a l, aeval x (rename (fun o' : Option (Fin (r + 1)) => o'.elim h_mem_467 definable_exists_of_reindexing) (q a o l)) =
      aeval z (ω.c a o l) := fun a l => by
    rw [aeval_eq_of_coordinate_eq θ definable_exists_of_reindexing h_mem_467 x h_loc_6906, hq, show x ∘ definable_exists_of_reindexing = z from funext hxc]
  let Q : (Fin Z.n → Fin ω.g) → Matrix (Fin Z.n) (Fin Z.n) (MvPolynomial ι ℤ) := fun I =>
    Matrix.of fun i s => ∑ l,
      rename (fun o' : Option (Fin (r + 1)) => o'.elim h_mem_467 definable_exists_of_reindexing) (q (I i) o l) * N (ν s) (definable_exists_of_reindexing l)
  refine ⟨fun I => (Q I).det, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · have hn : Z.n ≤ m := by
      have h := Fintype.card_congr ν
      simp only [Fintype.card_fin, Fintype.card_coe] at h
      exact h ▸ (Finset.card_le_univ T).trans hcard
    have hentry : ∀ i s, Bounded_1 (3 * m + 4 * (m + 1) ^ 2) (Q I i s) := by
      intro i s
      have hsum := Bounded_1.pol_100 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        Bounded_1.mul (Bounded_1.mono hgm
          (Bounded_1.rename (fun o' : Option (Fin (r + 1)) => o'.elim h_mem_467 definable_exists_of_reindexing) (hqb (I i) o l)))
          (hN (ν s) (definable_exists_of_reindexing l))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      exact Bounded_1.mono (by omega) hsum
    have dif_105 := Bounded_1.det (Q I) hentry
    rw [Fintype.card_fin] at dif_105
    exact Bounded_1.mono (le_effective_size_parameter hn) dif_105
  · set A := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    have hE : ∀ i s, A (aeval w BoundedTranscendenceData) * e (Z.gram_form_eq_quadratic_of_sum ω (I i) (Z.D s)) = A (aeval w (Q I i s)) := by
      intro i s
      rw [fraction_series_embedding_condition Z ω e (fun l => w (definable_exists_of_reindexing l)) h_loc_16558 ν h_loc_1763, h_mem_190, ← map_mul]
      congr 1
      simp only [Q, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, h_loc_8932]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hDN]
      ring
    have hs := Matrix.det_smul (e.mapMatrix (Matrix.of fun i s => Z.gram_form_eq_quadratic_of_sum ω (I i) (Z.D s)))
      (A (aeval w BoundedTranscendenceData))
    rw [Fintype.card_fin] at hs
    rw [show Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I =
        (Matrix.of fun i s => Z.gram_form_eq_quadratic_of_sum ω (I i) (Z.D s)).det from rfl,
      AlgHom.map_det, mul_comm, ← hs,
      show A (aeval w (Q I).det) = ((A.comp (aeval w).toRingHom).mapMatrix (Q I)).det by
        rw [← RingHom.map_det]; rfl]
    congr 1
    ext i s
    exact hE i s
  · have hs := Matrix.det_smul
      (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * linear_series_coefficient w (ν s) (definable_exists_of_reindexing l)) (aeval x BoundedTranscendenceData)
    rw [Fintype.card_fin] at hs
    rw [indexed_vector_family_1, ← hs, AlgHom.map_det]
    congr 1
    ext i s
    simp only [Q, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum, hcx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← power_series_partial_relation x w hw0 BoundedTranscendenceData _ (ν s) (definable_exists_of_reindexing l) (hDN _ _)]
    ring

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
