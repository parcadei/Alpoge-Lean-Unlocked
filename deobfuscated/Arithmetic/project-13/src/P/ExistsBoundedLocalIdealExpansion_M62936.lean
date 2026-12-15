import P.Count_M25012
import Q.ArithmeticAction_M54411
import Q.AdBracketEigenvalueAdd_M15210

section

noncomputable section
open scoped ENNReal

namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MonomialSupport

variable (p : ℕ) [Fact p.Prime]

open Classical in
def multi_index_weight {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (siegel_family_bound p) b else 0

theorem monomial_weight_sum_eq_tsum {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    monomial_weight_sum p x A = ∑' b, multi_index_weight p x A b := rfl

theorem siegel_family_bound_ne_zero {s m : ℕ} (v : Fin s × Fin m) : siegel_family_bound p v ≠ 0 := by
  simp [siegel_family_bound, (Fact.out : p.Prime).ne_zero]

theorem finite_weight_le {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (siegel_family_bound p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (siegel_family_bound_ne_zero p v) b).trans hb

theorem cumulative_weight_sum_eq_geometric_mul {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * count_1 {b | Finsupp.weight (siegel_family_bound p) b ≤ w ∧ A b} =
        monomial_weight_sum p x A * (1 - x)⁻¹ := by
  simp only [count_1, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, monomial_weight_sum_eq_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [multi_index_weight, if_pos hA, ← tsum_geometric_tail]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (siegel_family_bound p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [multi_index_weight, Set.indicator_apply, hA]

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MonomialSupport

end

end

section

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

theorem witt_eval_constant_coeff {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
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
    MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 1) (a - MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a) ∧ (a - MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a).coeff (j + 1) =
        a.coeff (j + 1) := by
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
theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_auxiliary_polynomial : ∀ (p : ℕ) [Fact p.Prime],
    w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_iteration_condition_2 p := by
  intro p _
  unfold w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_iteration_condition_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_eval_coefficient_formula
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => MultivariatePolynomial_2.OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have int_109 : ∀ i, MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 1) (h i) := fun i => (next_coeff_eq (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (witt_complexity_filtration_1 p S) 0
      (j + 1) P.totalDegree t h P witt_filtration_monotone_3
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      witt_vanishing_mono (by simp) (int_109 i)⟩) le_rfl).2
  have h_loc_8103 : t + h = a := by funext i; simp [hh]
  rw [h_loc_8103] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have h_loc_19010 : MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 2) R := witt_vanishing_mono (by simp; omega) hT'
  have h_loc_5629 : ∀ i ∈ (Finset.univ : Finset σ), MultivariatePolynomial_2.MultivariateRelations_1.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => witt_vanishing_mono (by simp) (MultivariatePolynomial_2.MultivariateRelations_1.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (int_109 i))
  have hsum := witt_sum_vanishing_and_coeff Finset.univ _ (j + 1) h_loc_5629
  have hY := MultivariatePolynomial_2.OrderedFamilyIso.witt_coeff_add_of_lower_zero hsum.1 (witt_vanishing_mono (by omega) h_loc_19010)
  have component_mul_projection_apply : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [component_mul_projection_apply, witt_coeff_add_of_lower_vanishing _ _ hY.1, hY.2, hsum.2, h_loc_19010 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [witt_coeff_mul_of_lower_vanishing _ _ (int_109 i), ht, witt_eval_constant_coeff, (next_coeff_eq (a i) j).2]

end

end

section

noncomputable section

namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

open MvPolynomial MultivariatePolynomial_2

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def polynomial_directional_map (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem eval_taylor_remainder (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    polynomial_directional_map c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def filtered_taylor_condition (c : Λ →+* W) (Ψ : Mri_100 W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    polynomial_directional_map c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : Mri_100 W} {κ δ : ℕ} {a h : σ → W}

theorem filtered_taylor_condition.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : filtered_taylor_condition c Ψ κ δ a h d P)
    (hQ : filtered_taylor_condition c Ψ κ δ a h d Q) : filtered_taylor_condition c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem filtered_taylor_condition.exists_bounded_local_ideal_expansion (d : ℕ) : filtered_taylor_condition c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem filtered_taylor_condition.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : filtered_taylor_condition c Ψ κ δ a h d P) : filtered_taylor_condition c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem filtered_taylor_condition_const (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    filtered_taylor_condition c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [eval_taylor_remainder]

theorem filtered_taylor_condition.filtered_taylor_x_mul (hΨ : Monotone Ψ.F) (h_loc_16679 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : filtered_taylor_condition c Ψ κ δ a h d Q) (i : σ) :
    filtered_taylor_condition c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (h_loc_16679 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (h_loc_16679 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have h_loc_874 : polynomial_directional_map c a h (X i * Q) =
        (a i + h i) * polynomial_directional_map c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [eval_taylor_remainder, eval_taylor_remainder, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [h_loc_874]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem filtered_taylor_condition.filtered_taylor_mul_var_pow (hΨ : Monotone Ψ.F)
    (h_loc_16679 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : filtered_taylor_condition c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    filtered_taylor_condition c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.filtered_taylor_x_mul hΨ h_loc_16679 i

theorem filtered_taylor_condition_monomial (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (h_loc_16679 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    filtered_taylor_condition c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact filtered_taylor_condition_const hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.filtered_taylor_mul_var_pow hΨ h_loc_16679 x b

theorem polynomial_substitution_condition_holds_3 : polynomial_substitution_condition_26 := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc h_loc_16679 hg
  have hP : filtered_taylor_condition c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (filtered_taylor_condition c Ψ κ δ a h g) (fun _ _ => filtered_taylor_condition.add)
      (filtered_taylor_condition.exists_bounded_local_ideal_expansion g) fun m hm => ?_
    exact (filtered_taylor_condition_monomial hΨ hc h_loc_16679 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [eval_taylor_remainder] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open scoped ENNReal

theorem monomial_weight_sum_bound_1 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    monomial_weight_sum p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ siegel_family_bound p v)⁻¹ := by
  rw [← MultivariatePolynomial_2.tsum_prod_pow_eq_prod_inv]
  unfold monomial_weight_sum
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem monomial_weight_sum_shift (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    monomial_weight_sum p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      monomial_weight_sum p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [monomial_weight_sum_bound_1]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : siegel_family_bound p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def prime_tail_mass (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem root_half_pow {N : ℕ} (hN : N ≠ 0) : prime_tail_mass N ^ N = 2⁻¹ := by
  unfold prime_tail_mass
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem prime_weight_pos (N : ℕ) : 0 < prime_tail_mass N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem prime_weight_lt_one {N : ℕ} (hN : N ≠ 0) : prime_tail_mass N < 1 := by
  by_contra h
  have h1 : 1 ≤ prime_tail_mass N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [root_half_pow hN] at h1
  exact absurd h1 (by norm_num)

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_extended_weight_bound : ∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.exists_finite_nonzero_monomial_weight_sum p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.prime_weight_lt_one hN
  exact ⟨_, w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.prime_weight_pos _, hx, w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.root_half_pow hN,
    w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.monomial_weight_sum_shift p hx⟩

end

end
