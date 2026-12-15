module

public import P.PiRepresentation_M64843
public import P.TwoLeAbsNormMaximalIdeal_M24581

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DedekindArithmetic_9

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem complex_differential_condition_mul {φ φ' : (L ≃ₐ[K] L) → ℂ} {m m' : ℕ} {f g : ℂ → ℂ} (hf : galois_sum_condition φ m f)
    (hg : galois_sum_condition φ' m' g) : galois_sum_condition (φ + φ') (m + m') (f * g) := by
  refine ⟨hf.1.mul hg.1, fun s hs => ?_⟩
  have h := ExtendedRiemannHypothesis_1.FiniteModularConfigurations.galois_series_sum (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℂ)) ![φ, φ'] hs
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have log_height_add_le_of_finrank_le : (φ + φ') = fun x => φ x + φ' x := rfl
  rw [Pi.mul_apply, hf.2 s hs, hg.2 s hs, log_height_add_le_of_finrank_le, h, Complex.exp_add, pow_add]
  ring

end

end ExtendedRiemannHypothesis_1.DedekindArithmetic_9
