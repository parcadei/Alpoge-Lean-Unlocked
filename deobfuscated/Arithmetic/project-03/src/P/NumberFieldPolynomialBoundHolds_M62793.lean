module
public import P.ComplexLevelCoefficient_M43957

@[expose] public section

namespace w_arith.AbelianHeights_1

private theorem shift_index_injective_of_coprime {g M : ℕ} (hM : 0 < M) {k : ℕ}
    (hk : Nat.Coprime k M) : Function.Injective (shift_derivation_index (g := g) hM k) := by
  intro c c' h
  simp only [shift_derivation_index, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have hj := congrArg (fun f => ((f j : Fin M) : ℕ)) h2
  simp only at hj
  have orbit_height : k * (c.2 j : ℕ) ≡ k * (c'.2 j : ℕ) [MOD M] := hj
  have hb := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hk) orbit_height
  unfold Nat.ModEq at hb
  rwa [Nat.mod_eq_of_lt (c.2 j).isLt, Nat.mod_eq_of_lt (c'.2 j).isLt] at hb

theorem number_field_polynomial_bound_holds_5 : number_field_polynomial_bound_7 := by
  intro g M hM k hk
  have hfin : Finite (Der_100 g M) :=
    inferInstanceAs (Finite ((Fin g → Fin M) × (Fin g → Fin M)))
  exact ⟨Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (shift_index_injective_of_coprime hM hk)), fun _ => rfl⟩

end w_arith.AbelianHeights_1
