module
public import P.PairCostLeOfMinimal_M14627
public import Q.ArithmeticAction_M54411

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_vanishing_mono {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : MultivariatePolynomial_2.MultivariateRelations_1.Z m w) :
    MultivariatePolynomial_2.MultivariateRelations_1.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def witt_vanishing_subgroup (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | MultivariatePolynomial_2.MultivariateRelations_1.Z n w}
  add_mem' hx hy := (MultivariatePolynomial_2.OrderedFamilyIso.witt_coeff_add_of_lower_zero hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def witt_complexity_filtration_1 [CharP S p] : MultivariatePolynomial_2.Mri_100 (WittVector p S) where
  F x := witt_vanishing_subgroup (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := witt_vanishing_mono (by omega) (MultivariatePolynomial_2.MultivariateRelations_1.Z.mul ha hb)

theorem witt_filtration_monotone_3 [CharP S p] : Monotone (witt_complexity_filtration_1 p S).F :=
  fun _ _ hxy _ hw => witt_vanishing_mono (by omega) hw

theorem witt_coeff_add_of_lower_vanishing {n : ℕ} (x y : WittVector p S) (hy : MultivariatePolynomial_2.MultivariateRelations_1.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have complexity_select_option : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : MultivariatePolynomial_2.MultivariateRelations_1.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [complexity_select_option, if_neg (not_not.2 hl)]
  have hs := MultivariatePolynomial_2.OrderedFamilyIso.witt_coeff_add_of_lower_zero h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [complexity_select_option, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, complexity_select_option, complexity_select_option, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem witt_sum_vanishing_and_coeff {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, MultivariatePolynomial_2.MultivariateRelations_1.Z n (f i)) :
    MultivariatePolynomial_2.MultivariateRelations_1.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := MultivariatePolynomial_2.OrderedFamilyIso.witt_coeff_add_of_lower_zero (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem witt_coeff_mul_of_lower_vanishing [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : MultivariatePolynomial_2.MultivariateRelations_1.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem witt_eval_constant_coeff {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact MultivariatePolynomial_2.OrderedFamilyIso.truncate_valuation_lift j (a i)
  exact MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.1 h 0 (Nat.zero_le j)

theorem next_coeff_eq (a : WittVector p S) (j : ℕ) :
    MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 1) (a - MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a) ∧ (a - MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a).coeff (j + 1) = a.coeff (j + 1) := by
  have complexity_select_option : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have trace_bound_of_entry_bounds : MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [complexity_select_option]
    simp [MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [trace_bound_of_entry_bounds]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [complexity_select_option, if_neg (by omega)]
  · rw [complexity_select_option, if_pos (by omega)]

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

open MvPolynomial w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial in
theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_auxiliary_polynomial : ∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_iteration_condition_2 p := by
  intro p _
  unfold w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_iteration_condition_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_eval_coefficient_formula
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have int_109 : ∀ i, MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 1) (h i) := fun i => (next_coeff_eq (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (witt_complexity_filtration_1 p S) 0 (j + 1) P.totalDegree t h P witt_filtration_monotone_3
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      witt_vanishing_mono (by simp) (int_109 i)⟩) le_rfl).2
  have h_loc_8103 : t + h = a := by funext i; simp [hh]
  rw [h_loc_8103] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have h_loc_19010 : MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 2) R := witt_vanishing_mono (by simp; omega) hT'
  have h_loc_5629 : ∀ i ∈ (Finset.univ : Finset σ), MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => witt_vanishing_mono (by simp) (MultivariatePolynomial_2.MultivariateRelations_1.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (int_109 i))
  have hsum := witt_sum_vanishing_and_coeff Finset.univ _ (j + 1) h_loc_5629
  have hY := MultivariatePolynomial_2.OrderedFamilyIso.witt_coeff_add_of_lower_zero hsum.1 (witt_vanishing_mono (by omega) h_loc_19010)
  have component_mul_projection_apply : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [component_mul_projection_apply, witt_coeff_add_of_lower_vanishing _ _ hY.1, hY.2, hsum.2, h_loc_19010 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [witt_coeff_mul_of_lower_vanishing _ _ (int_109 i), ht, witt_eval_constant_coeff, (next_coeff_eq (a i) j).2]
