module
public import P.FgAdjoinAndIsTranscendenceBasis_M84852
public import P.PderivAevalOfDelta_M40411

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.CotangentGenerators
open MvPolynomial w_arith.V.EffectiveForm_1

variable {ι T F : Type} [Fintype ι] [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {canonical_transform : T → ι → MvPolynomial ι ℤ}

omit [Fintype ι] in
theorem sized_partial_derivative {hecke_transform : ℕ} (hD : ∀ t l, Bounded_1 hecke_transform (canonical_transform t l))
    (h_le_1648 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (canonical_transform t l)) (t : T) (l : ι) :
    Sized_1 w J 1 hecke_transform (MvPowerSeries.pderiv t (w l)) :=
  ⟨canonical_transform t l, hD t l, by rw [pow_one, mul_comm]; exact h_le_1648 t l⟩

theorem Sized_1.bounded_of_pderiv_relations {m N b upper_half_plane_value_1 hecke_transform : ℕ} (hcard : Fintype.card ι ≤ m) (blo_104 : Bounded_1 upper_half_plane_value_1 J)
    (hD : ∀ t l, Bounded_1 hecke_transform (canonical_transform t l))
    (h_le_1648 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (canonical_transform t l))
    {f : MvPowerSeries T F} (h : Sized_1 w J N b f) (t : T) :
    Sized_1 w J (N + 2) (N + 2 * b + 2 * upper_half_plane_value_1 + hecke_transform + m + 1) (MvPowerSeries.pderiv t f) := by
  obtain ⟨A, hA, hfA⟩ := h
  set D := MvPowerSeries.pderiv (R := F) t
  set j := aeval w J
  have hchain : ∀ P : MvPolynomial ι ℤ,
      j * D (aeval w P) = aeval w (∑ l, MvPolynomial.pderiv l P * canonical_transform t l) := by
    intro P
    rw [ArithmeticExtensions_2.pderiv_aeval_of_delta, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← h_le_1648 t l]
    ring
  have ten_101 : ((N : MvPowerSeries T F) * j ^ (N - 1)) * j = N * j ^ N := by
    rcases N with _ | N
    · simp
    · simp [pow_succ, mul_assoc]
  have hquot : D f * j ^ (N + 2) = j * (j * D (aeval w A)) - N * aeval w A * (j * D j) := by
    have hD := congrArg D hfA
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul] at hD
    rw [← hD, ← hfA]
    linear_combination (-(f * j * D j)) * ten_101
  refine ⟨J * ∑ l, MvPolynomial.pderiv l A * canonical_transform t l -
    C (N : ℤ) * A * ∑ l, MvPolynomial.pderiv l J * canonical_transform t l, ?_, ?_⟩
  · have hsum : ∀ {g : ℕ} (P : MvPolynomial ι ℤ), Bounded_1 g P →
        Bounded_1 (2 * g + hecke_transform + m) (∑ l, MvPolynomial.pderiv l P * canonical_transform t l) := fun P hP =>
      Bounded_1.mono (by rw [Finset.card_univ]; omega)
        (Bounded_1.pol_100 Finset.univ _ fun l _ =>
          Bounded_1.mul (Bounded_1.bounded_of_pderiv_relations l hP) (hD t l))
    have hN : Bounded_1 N (C (N : ℤ) : MvPolynomial ι ℤ) :=
      bounded_int_const _ (by simpa using Nat.lt_two_pow_self.le)
    exact Bounded_1.fg_adjoin_and_is_transcendence_basis
      (Bounded_1.mono (by omega) (Bounded_1.mul blo_104 (hsum A hA)))
      (Bounded_1.mono (by omega)
        (Bounded_1.mul (Bounded_1.mul hN hA) (hsum J blo_104)))
  · rw [hquot, map_sub, map_mul, map_mul, map_mul, ← hchain, ← hchain, aeval_C]
    simp [j]

end Corollaries_1.GeneratedCotangent_1.CotangentGenerators
