module
public import P.PoleBoundData_M68380

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded_1 g p) :
    Bounded_1 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exists_bounded_coordinate_polynomial {σ : Type} (p : MvPolynomial σ ℤ) : ∃ g, Bounded_1 g p := by
  set s := ∑ a ∈ p.support, (p.coeff a).natAbs
  refine ⟨p.totalDegree + s, Nat.le_add_right _ _, ?_⟩
  calc s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ (p.totalDegree + s) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)

theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, heq⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, eva_108, heq⟩

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

end w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
