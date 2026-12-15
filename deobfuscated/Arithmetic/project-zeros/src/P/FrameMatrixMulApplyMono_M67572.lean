module

public import P.MapScalarStepMatrix_M20808

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.ResidueDensity

def polynomial_matrix_induction_step (q m : ℕ) (p : ZMod q × ZMod m) : ZMod (q * m) := ((p.1.val + q * p.2.val : ℕ) : ZMod (q * m))

theorem mixed_radix_val_lt (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) : p.1.val + q * p.2.val < q * m := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  have h3 : p.2.val + 1 ≤ m := h2
  nlinarith

theorem zmod_step_val (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    (polynomial_matrix_induction_step q m p).val = p.1.val + q * p.2.val :=
  ZMod.val_natCast_of_lt (mixed_radix_val_lt q m p)

theorem polynomial_matrix_step_bijective (q m : ℕ) [NeZero q] [NeZero m] : Function.Bijective (polynomial_matrix_induction_step q m) := by
  have hinj : Function.Injective (polynomial_matrix_induction_step q m) := by
    intro p p' h
    have wed_100 := congrArg ZMod.val h
    rw [zmod_step_val, zmod_step_val] at wed_100
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % q) wed_100
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / q) wed_100
      rwa [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add, zero_add] at this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

theorem cast_val_div_eq_snd (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    ((((polynomial_matrix_induction_step q m p).val / q : ℕ)) : ZMod m) = p.2 := by
  rw [zmod_step_val, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
    ZMod.natCast_zmod_val]

theorem cast_affine_sum_mod {N : ℕ} {k : Type} [Fintype k] (g z e u Q : k → ℤ) (E : k → ZMod N)
    (hE : ∀ l, ((e l : ℤ) : ZMod N) = E l) (hz : ∀ l, z l = e l + N * Q l) (q t : ℤ) :
    ((∑ l, g l * (z l + q * u l) - t : ℤ) : ZMod N) =
      ∑ l, (g l : ZMod N) * E l + ((∑ l, g l * (q * u l) - t : ℤ) : ZMod N) := by
  simp only [hz, ← hE]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  ring

open MeasureTheory Ari_102.PrimeLocalAnalysis in
theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

open MeasureTheory Ari_102.PrimeLocalAnalysis in
theorem frame_matrix_apply_add (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

open MeasureTheory Ari_102.PrimeLocalAnalysis in
theorem frame_mass_union_le_sum {ι : Type} [Fintype ι] (A : ι → characteristic_locus → Prop) :
    thi_100 (fun o => ∃ i, A i o) ≤ ∑ i, thi_100 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold thi_100
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.MatrixMeasure_9.ResidueDensity
