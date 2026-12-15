import Mathlib

section

noncomputable section

namespace ExplicitBounds_1.witt_vector_ring

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem iterate_verschiebung_coeff_eq_zero_1 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem iterate_verschiebung_coeff_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem iterate_frobenius_coeff_zero_1 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def restrict_series_degree (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def witt_component (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem restrict_add_witt_component (a : WittVector p S) (j : ℕ) : restrict_series_degree a j + witt_component a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [restrict_series_degree, witt_component, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [restrict_series_degree, witt_component, WittVector.coeff_mk]; split_ifs <;> simp

theorem witt_component_eq_iterate_verschiebung (a : WittVector p S) (j : ℕ) :
    witt_component a j = (⇑WittVector.verschiebung)^[j] ((witt_component a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [witt_component, WittVector.coeff_mk, hi]

theorem coeff_add_iterate_verschiebung (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      restrict_series_degree y j + (⇑WittVector.verschiebung)^[j] ((witt_component y j).shift j + e) := by
    rw [iterate_map_add, ← witt_component_eq_iterate_verschiebung, ← add_assoc, restrict_add_witt_component]
  rw [hsum, WittVector.coeff_add_of_disjoint, iterate_verschiebung_coeff_self,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [restrict_series_degree, witt_component, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (iterate_verschiebung_coeff_eq_zero_1 _ hi)
    · exact Or.inl (by simp [restrict_series_degree, WittVector.coeff_mk, hi])

theorem witt_coeff_zero_eval (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem eval_coeff_zero_congr (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [witt_coeff_zero_eval, witt_coeff_zero_eval, h]

theorem witt_eval_coeff_taylor [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (restrict_series_degree θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (restrict_series_degree θ j) (witt_component θ j)
  have key : g.eval θ = g.eval (restrict_series_degree θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (restrict_series_degree θ j) + k * witt_component θ j) *
        (witt_component θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← witt_component_eq_iterate_verschiebung]
    conv_lhs => rw [← restrict_add_witt_component θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (restrict_series_degree θ j) + k * witt_component θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (witt_component θ j).coeff 0 = 0 := by simp [witt_component, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact eval_coeff_zero_congr _ (by simp [restrict_series_degree, WittVector.coeff_mk, hj])
  rw [key, coeff_add_iterate_verschiebung, WittVector.mul_coeff_zero, iterate_frobenius_coeff_zero_1,
    hw, WittVector.shift_coeff]
  simp [witt_component, WittVector.coeff_mk]

end ExplicitBounds_1.witt_vector_ring
