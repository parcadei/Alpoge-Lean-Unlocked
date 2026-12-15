module
public import P.RelativeDegreeBound_M24373

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

open AbcStatement_1

namespace subfield_embedding_condition_1

theorem complex_cast_zmod_val (q : ℕ) [NeZero q] (x : ℤ) :
    (((x : ZMod q).val : ℕ) : ℂ) = x - q * ((x / q : ℤ) : ℂ) := by
  have h1 : (((x : ZMod q).val : ℕ) : ℂ) = ((((x : ZMod q).val : ℕ) : ℤ) : ℂ) := by norm_cast
  rw [h1, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

theorem torsion_period_linear_combination (Λ : PeriodPair) (p : ℕ) [NeZero p] (finset_spec ν₁ α β : ℤ) (k : ℕ) :
    torsion_period_value Λ ![(α : ZMod 2), β] ((-(k : ZMod p)) • ![(finset_spec : ZMod p), ν₁]) =
      (α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((finset_spec * Λ.ω₁ + ν₁ * Λ.ω₂) / p) +
        (((-(α / 2) - (-(k * finset_spec)) / p : ℤ) : ℂ) * Λ.ω₁ +
          ((-(β / 2) - (-(k * ν₁)) / p : ℤ) : ℂ) * Λ.ω₂) := by
  have e0 : -(k : ZMod p) * (finset_spec : ZMod p) = ((-(k * finset_spec) : ℤ) : ZMod p) := by push_cast; ring
  have e1 : -(k : ZMod p) * (ν₁ : ZMod p) = ((-(k * ν₁) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [torsion_period_value, scaled_period_vector, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [e0, e1, complex_cast_zmod_val p, complex_cast_zmod_val p, complex_cast_zmod_val 2, complex_cast_zmod_val 2]
  push_cast
  field_simp
  ring

end subfield_embedding_condition_1

theorem subfield_embedding : subfield_embedding_condition_1 := by
  intro Λ p _ finset_spec ν₁ α β f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun k => -(k : ZMod p)) (fun t => (-t).val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro t _
    exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro k hk
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · intro t _
    simp
  · intro k _
    rw [subfield_embedding_condition_1.torsion_period_linear_combination, hf _ _ (PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩)]

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings
