module
public import P.ExistsSectionDerivativeMatrix_M93135

@[expose] public section

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : height_polynomial_bound g q) (hg : g ≤ g') : height_polynomial_bound g' q :=
  ⟨h.1.trans hg, fun k => effective_form_bound_mono (h.2 k) hg⟩

private theorem growth_condition_mono_1 {τ R : Type} [CommRing R] {g g' : ℕ} {w : τ → R} {x : R}
    (h : weighted_scalar_condition g w x) (hg : g ≤ g') : weighted_scalar_condition g' w x := by
  obtain ⟨ν, hν, eva_108, hx⟩ := h
  exact ⟨ν, height_polynomial_bound_mono hν hg, eva_108, hx⟩

private theorem sized_mono {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : PolynomialEliminationData ι} {g g' : ℕ}
    (h : 𝒟.Sized_1 g) (hg : g ≤ g') : 𝒟.Sized_1 g' :=
  ⟨h.card_le.trans hg, fun l => height_polynomial_bound_mono (h.bounded l) hg, h.pos,
    effective_form_bound_mono h.bounded_family hg, h.section_derivative_dvd, h.lead_dvd_error⟩

private theorem self_le_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {k l : ℕ} (exists_compatible_local_transform : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b :=
  monotone_nat_of_le_succ (f := fun j => G^[j] b)
    (fun j => by simpa only [Function.iterate_succ_apply'] using self_le_of_prime_power_window_1 hG _) exists_compatible_local_transform

private theorem height_transfer_prime_power_window (hE : multivariate_polynomial_condition) {G : ℕ → ℕ} (hG : Num_100 G) (hT : HeightTransfer_1 G)
    (hC : witt_evaluation_submodule_sup_bound_1 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {g : ℕ}
    {S : Set (MvPolynomial ι ℤ)} {D : MvPolynomial ι ℤ} {t : ι → F} (hι : card ι ≤ g)
    (hS : polynomial_set_condition g S) (hD : Bounded_1 g D) (ht : ideal_point_condition S t) (h_loc_9617 : aeval t D ≠ 0)
    (n : ℕ) (T : Finset ι) (h : ℕ) (hn : T.card = n) (hgh : g ≤ h)
    (hroots : ∀ l ∉ T, weighted_scalar_condition h (fun i : T => t i) (t l)) :
    ∃ 𝒟 : PolynomialEliminationData ι, 𝒟.Sized_1 (G^[2 * n + 1] h) ∧ 𝒟.FiberDegreeCompatibility t S D := by
  induction n using Nat.strong_induction_on generalizing T h with
  | _ n ih =>
  rcases hC ι F h S D t T (hι.trans hgh) (fun q hq => effective_form_bound_mono (hS q hq) hgh)
    (effective_form_bound_mono hD hgh) ht h_loc_9617 hroots with ⟨𝒟, hs, h_loc_3150⟩ | hex
  · exact ⟨𝒟, sized_mono hs (maj_100 hG (k := 1) (by omega) h), h_loc_3150⟩
  obtain ⟨i, hi, hri⟩ := hE ι F (G h) T t hex
  have form_nonneg_of_mem : 0 < n := hn ▸ Finset.card_pos.2 ⟨i, hi⟩
  have h_loc_23757 := self_le_of_prime_power_window_1 hG (G h)
  obtain ⟨𝒟, hs, h_loc_3150⟩ := ih (n - 1) (by omega) (T.erase i) (G (G h))
    (by rw [Finset.card_erase_of_mem hi, hn]) (hgh.trans ((self_le_of_prime_power_window_1 hG h).trans h_loc_23757))
    fun l hl => by
      by_cases hli : l = i
      · subst hli
        exact growth_condition_mono_1 hri h_loc_23757
      · exact hT ι F (G h) T i t (t l) hi hri (growth_condition_mono_1
          (hroots l fun h_loc_4601 => hl (Finset.mem_erase.2 ⟨hli, h_loc_4601⟩)) (self_le_of_prime_power_window_1 hG h))
  refine ⟨𝒟, ?_, h_loc_3150⟩
  rwa [show G (G h) = G^[2] h from rfl, ← Function.iterate_add_apply,
    show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega] at hs

theorem polynomial_reduction_result_1 : valuation_extension_of_tangent_integrality := by
  intro hE G G' blo_104 hT hC ι F _ _ _ _ g S D t hι hS hD ht h_loc_9617
  obtain ⟨𝒟, hs, h_loc_3150⟩ := height_transfer_prime_power_window hE blo_104.1 hT hC hι hS hD ht h_loc_9617 (card ι) Finset.univ g
    Finset.card_univ le_rfl fun l hl => absurd (Finset.mem_univ l) hl
  refine ⟨𝒟, sized_mono hs ?_, h_loc_3150⟩
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_loc_371 : 2 * card ι + 1 ≤ G^[99] g :=
    calc 2 * card ι + 1 ≤ G^[1] g := by
          have := blo_104.1.2 g
          simp only [Function.iterate_one]
          nlinarith
      _ ≤ G^[99] g := maj_100 blo_104.1 (by omega) g
  exact (maj_100 blo_104.1 h_loc_371 g).trans (blo_104.2 g)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
