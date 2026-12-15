module
public import P.WittLiftSubtractionCompatibility_M59692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace witt_subtraction_valuation_condition

theorem valuation_eval_congruent {E k σ : Type} [Field E] [CommRing k] [Algebra k E] (O : ValuationSubring E)
    (q : MvPolynomial σ k) (hq : ∀ α, algebraMap k E (q.coeff α) ∈ O) {x y : σ → E} (hx : ∀ i, x i ∈ O)
    (hy : ∀ i, y i ∈ O) (hxy : ∀ i, O.valuation (x i - y i) < 1) :
    O.valuation (aeval x q - aeval y q) < 1 := by
  classical
  have key : ∀ (z : σ → E) (hz : ∀ i, z i ∈ O), aeval z q = O.subtype
      (∑ m ∈ q.support, (⟨algebraMap k E (q.coeff m), hq m⟩ : O) * ∏ i ∈ m.support, (⟨z i, hz i⟩ : O) ^ m i) := by
    intro z hz
    simp only [map_sum, map_mul, map_prod, map_pow, ValuationSubring.coe_subtype]
    rw [aeval_def, eval₂_eq]
  have hres : ∀ i, IsLocalRing.residue O ⟨x i, hx i⟩ = IsLocalRing.residue O ⟨y i, hy i⟩ := fun i => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact hxy i
  rw [key x hx, key y hy, ← map_sub, ValuationSubring.coe_subtype]
  refine (O.valuation_lt_one_iff _).1 ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, hres]

variable {S : SmoothHomogeneousPresentation} {O : ValuationSubring S.E}

theorem valuation_coordinates_of_congruent {x y : Fin (S.r + 1) → S.E} (hx : S.valuation_ring_coordinates O x)
    (hxy : ∀ l, O.valuation (x l - y l) < 1) : S.valuation_ring_coordinates O y := by
  obtain ⟨h_loc_13692, o, ho, hxo⟩ := hx
  have hy : ∀ l, y l = x l - (x l - y l) := fun l => by ring
  refine ⟨fun l => ?_, o, ho, ?_⟩
  · rw [hy l, ← O.valuation_le_one_iff]
    exact Valuation.map_sub_le _ ((O.valuation_le_one_iff _).2 (h_loc_13692 l)) (hxy l).le
  · rw [hy o, Valuation.map_sub_eq_of_lt_left _ (by rw [hxo]; exact hxy o), hxo]

theorem exists_nonzero_integral_coordinate {x : Fin (S.r + 1) → S.E} (hx : S.valuation_ring_coordinates O x) : ∃ l, x l ≠ 0 := by
  obtain ⟨-, o, -, hxo⟩ := hx
  exact ⟨o, fun h => by simp [h] at hxo⟩

theorem base_change_compatibility_sub {p q : S.G.FieldValuedPoint S.E} {x y} (hp : p.BaseChangeCompatibility x) (hq : q.BaseChangeCompatibility y) {j : Fin S.G.n}
    (h : S.valuation_ring_coordinates O fun l => aeval (Sum.elim x y) (S.G.law j l)) :
    (p - q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  obtain ⟨l, hl⟩ := exists_nonzero_integral_coordinate h
  exact S.G.sound _ p q x y hp hq j l hl

theorem congruent_mod_valuation_refl {p : S.G.FieldValuedPoint S.E} (hp : S.Integral O p) : S.congruent_mod_valuation O p p := by
  obtain ⟨x, hx, hxp⟩ := hp
  exact ⟨x, x, hx, hx, hxp, fun l => by simp⟩

theorem valuation_congruence_symm_1 {p q : S.G.FieldValuedPoint S.E} (h : S.congruent_mod_valuation O p q) : S.congruent_mod_valuation O q p := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := h
  exact ⟨y, x, hy, hx, valuation_coordinates_of_congruent hxp hxy, fun l => by rw [Valuation.map_sub_swap]; exact hxy l⟩

theorem integral_of_congruent {p q : S.G.FieldValuedPoint S.E} (h : S.congruent_mod_valuation O p q) : S.Integral O p := by
  obtain ⟨x, -, hx, -, hxp, -⟩ := h
  exact ⟨x, hx, hxp⟩

theorem congruent_mod_valuation_sub (hO : S.iterated_derivative_bound O) {p p' q q' : S.G.FieldValuedPoint S.E} (hp : S.congruent_mod_valuation O p p')
    (hq : S.congruent_mod_valuation O q q') : S.congruent_mod_valuation O (p - q) (p' - q') := by
  obtain ⟨x, x', hx, hx', hxp, hxx⟩ := hp
  obtain ⟨y, y', hy, hy', hyp, h_loc_7969⟩ := hq
  obtain ⟨j, hj⟩ := hO.2.2 p q x y hx hy hxp hyp
  have h_loc_16719 := valuation_coordinates_of_congruent hxp hxx
  have h_loc_15335 := valuation_coordinates_of_congruent hyp h_loc_7969
  have h_loc_8553 : ∀ l, O.valuation (aeval (Sum.elim x y) (S.G.law j l) - aeval (Sum.elim x' y') (S.G.law j l)) < 1 :=
    fun l => valuation_eval_congruent O _ (fun α => hO.1 j l α) (fun s => by cases s <;> simp [hxp.1, hyp.1])
      (fun s => by cases s <;> simp [h_loc_16719.1, h_loc_15335.1]) (fun s => by cases s <;> simp [hxx, h_loc_7969])
  exact ⟨_, _, base_change_compatibility_sub hx hy hj, base_change_compatibility_sub hx' hy' (valuation_coordinates_of_congruent hj h_loc_8553), hj, h_loc_8553⟩

theorem integral_sub_1 (hO : S.iterated_derivative_bound O) {p q : S.G.FieldValuedPoint S.E} (hp : S.Integral O p) (hq : S.Integral O q) :
    S.Integral O (p - q) :=
  integral_of_congruent (congruent_mod_valuation_sub hO (congruent_mod_valuation_refl hp) (congruent_mod_valuation_refl hq))

end witt_subtraction_valuation_condition

open witt_subtraction_valuation_condition in
theorem local_valuation_condition_holds_8 : witt_subtraction_valuation_condition := by
  intro S O hO
  have h0 : S.congruent_mod_valuation O 0 0 := congruent_mod_valuation_refl hO.2.1
  refine ⟨AddSubgroup.ofSub {p | S.Integral O p} ⟨0, hO.2.1⟩ fun p hp q hq => ?_,
    AddSubgroup.ofSub {p | S.congruent_mod_valuation O p 0} ⟨0, h0⟩ fun p hp q hq => ?_,
    fun p => Iff.rfl, fun p => Iff.rfl, fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [sub_eq_add_neg] using integral_sub_1 hO hp hq
  · simpa [sub_eq_add_neg] using congruent_mod_valuation_sub hO hp hq
  · have h' := congruent_mod_valuation_sub hO (congruent_mod_valuation_refl (S := S) hp) h
    simp only [sub_sub_cancel, sub_zero] at h'
    exact valuation_congruence_symm_1 h'
  · have h' := congruent_mod_valuation_sub hO h (congruent_mod_valuation_refl (S := S) hq)
    rw [sub_self] at h'
    exact h'

end Corollaries_1.LogCotangent_1
