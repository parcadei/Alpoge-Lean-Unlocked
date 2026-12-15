module
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.CotangentGenerators
open MvPolynomial w_arith.V.EffectiveForm_1

variable {ι T F : Type} [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}

variable (w J) in
def Sized_1 (N b : ℕ) (f : MvPowerSeries T F) : Prop :=
  ∃ A : MvPolynomial ι ℤ, Bounded_1 b A ∧ f * aeval w J ^ N = aeval w A

theorem Sized_1.mono {N b b' : ℕ} {f : MvPowerSeries T F} (h : Sized_1 w J N b f) (hb : b ≤ b') :
    Sized_1 w J N b' f := by
  obtain ⟨A, hA, he⟩ := h
  exact ⟨A, Bounded_1.mono hb hA, he⟩

theorem integral_independence_card_bound {b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded_1 b P) :
    Sized_1 w J 0 b (aeval w P) :=
  ⟨P, hP, by simp⟩

theorem Sized_1.fg_adjoin_and_is_transcendence_basis {N b : ℕ} {f f' : MvPowerSeries T F} (h : Sized_1 w J N b f)
    (h' : Sized_1 w J N b f') : Sized_1 w J N (b + 1) (f - f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', lie_bracket_eq_zero_of_ne⟩ := h'
  exact ⟨A - A', Bounded_1.fg_adjoin_and_is_transcendence_basis hA hA', by rw [sub_mul, he, lie_bracket_eq_zero_of_ne, map_sub]⟩

theorem Sized_1.mul {N N' b b' : ℕ} {f f' : MvPowerSeries T F} (h : Sized_1 w J N b f)
    (h' : Sized_1 w J N' b' f') : Sized_1 w J (N + N') (b + b') (f * f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', lie_bracket_eq_zero_of_ne⟩ := h'
  refine ⟨A * A', Bounded_1.mul hA hA', ?_⟩
  rw [map_mul, ← he, ← lie_bracket_eq_zero_of_ne, pow_add]
  ring

theorem Sized_1.pol_100 {κ : Type} {N b : ℕ} (s : Finset κ) {f : κ → MvPowerSeries T F}
    (h : ∀ i ∈ s, Sized_1 w J N b (f i)) : Sized_1 w J N (b + s.card) (∑ i ∈ s, f i) := by
  classical
  choose A hA using h
  let B : κ → MvPolynomial ι ℤ := fun i ↦ if hi : i ∈ s then A i hi else 0
  have hB : ∀ i (hi : i ∈ s), B i = A i hi := fun i hi ↦ by simp [B, hi]
  refine ⟨∑ i ∈ s, B i, Bounded_1.pol_100 s B fun i hi ↦ ?_, ?_⟩
  · rw [hB i hi]
    exact (hA i hi).1
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hB i hi]
    exact (hA i hi).2

theorem Sized_1.det {κ : Type} [Fintype κ] [DecidableEq κ] {N b : ℕ}
    {M : Matrix κ κ (MvPowerSeries T F)} (h : ∀ i j, Sized_1 w J N b (M i j)) :
    Sized_1 w J (Fintype.card κ * N) (Fintype.card κ * (b + Fintype.card κ)) M.det := by
  choose A hA using h
  refine ⟨(Matrix.of A).det, Bounded_1.det (Matrix.of A) fun i j ↦ (hA i j).1, ?_⟩
  have hM : aeval w J ^ N • M =
      (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] MvPowerSeries T F).mapMatrix (Matrix.of A) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, mul_comm]
    exact (hA i j).2
  rw [AlgHom.map_det, ← hM, Matrix.det_smul]
  ring

end Corollaries_1.GeneratedCotangent_1.CotangentGenerators
