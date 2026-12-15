module
public import P.ExistsSectionDerivativeMatrix_M69096
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.is_integral_at_place
open w_arith.MonotoneChainCompleteness w_arith.V.EffectiveForm_1

private lemma bounded_of_lift {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_of_lift h hb, hz⟩

private lemma le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (b r : ℕ) : b ≤ G^[r] b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[r] b + 2 ≤ (G^[r] b + 2) ^ (G^[r] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[r] b)
    omega

theorem derivation_family_size_bound {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {K : Type} [Field K]
    [CharZero K] {n b : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ b)
    (d : Fin n → Derivation ℚ K K)
    (hd : ∀ l j, Alg_102 b τ (d l (τ j))) {h : K} (hh : Alg_102 b τ h) (L : List (Fin n)) :
    Alg_102 (G^[L.length] b) τ (apply_derivation_list d L h) := by
  induction L with
  | nil => exact hh
  | cons l L ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    have hb : b ≤ G^[L.length] b := le_iterate_of_prime_power_window_3 hG b L.length
    let E : FinitelyIndexedField := { K := K, τ := Fin n, y := τ, indep := hτ }
    have extended_function_family : E.Inv_100 (G^[L.length] b) (fun j => d l (E.y j)) :=
      ⟨by simpa [E] using hn.trans hb, by simpa [E] using hn.trans hb,
        fun j => alg_of_size_mono hb (hd l j)⟩
    exact hL.2.2.2.2.2.2.2.1 E (G^[L.length] b) (d l) (apply_derivation_list d L h) extended_function_family ih

end w_arith.MonotoneChainCompleteness.is_integral_at_place
