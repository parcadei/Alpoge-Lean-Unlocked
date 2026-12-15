module
public import P.WittCharacter_M62172

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_4
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem frobenius_coeff_of_char (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  nontriviality S
  haveI := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact WittVector.coeff_frobenius_charP p x k

theorem coeff_iterate_frobenius_1 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, frobenius_coeff_of_char hp, ← pow_mul, pow_succ']

theorem frobenius_scaling_coeff_1 (hp : (p : S) = 0) (i : ι → ℕ) (z : WittCoordinateLift p ι S) (l : ι) (k : ℕ) :
    (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  coeff_iterate_frobenius_1 hp (i l) (z l) k

theorem frobenius_scaling_add (i : ι → ℕ) (x y : WittCoordinateLift p ι S) : WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i (x + y) = WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i x + WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i y := by
  funext l
  simp only [WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, Pi.add_apply, iterate_map_add]

omit [Fact p.Prime] in
theorem nat_cast_zero_of_algebra {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S]
    [Algebra A S] : (p : S) = 0 := by
  simpa using congrArg (algebraMap A S) hp

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem universal_witt_coeff (v : RelationTerm dep) : (exists_universal_support_polynomial p dep A v.1.1).coeff v.1.2 = X v := by
  exact (congrFun (WittVector.coeff_mk p _) _).trans (dif_pos v.2)

theorem eval_frobenius_eq_eval_expand (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : WittCoordinateLift p ι S)
    (Q : Pol_101 A dep) : ev A dep (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  show _ = ((ev A dep z).comp (expand p)) Q
  congr 1
  refine algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, expand_X, map_pow, ev_variable, ev_variable, frobenius_scaling_coeff_1 (nat_cast_zero_of_algebra hp S), pow_one]

variable (p dep A) in
def bool_tagged_universal_witt_lift (b : Bool) : WittCoordinateLift p ι (MvPolynomial (Bool × RelationTerm dep) A) :=
  WittCoordinateLift.map ((rename (Prod.mk b) : Pol_101 A dep →ₐ[A] _) : Pol_101 A dep →+* MvPolynomial (Bool × RelationTerm dep) A)
    (exists_universal_support_polynomial p dep A)

theorem witt_lift_map_expand (hp : (p : A) = 0) (b : Bool) :
    WittCoordinateLift.map ((expand p (σ := Bool × RelationTerm dep) (R := A) :) : _ →+* _) (bool_tagged_universal_witt_lift p dep A b) =
      WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => 1) (bool_tagged_universal_witt_lift p dep A b) := by
  funext l
  ext1 k
  rw [frobenius_scaling_coeff_1 (nat_cast_zero_of_algebra hp _), pow_one]
  simp only [WittCoordinateLift.map, bool_tagged_universal_witt_lift, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, RingHom.coe_coe]
  split_ifs
  · exact (congrArg (expand p) (rename_X _ _)).trans
      ((expand_X p _).trans (congrArg (· ^ p) (rename_X _ _).symm))
  · rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem witt_character_eval_add {T : Pol_101 A dep}
    (h : ev A dep (bool_tagged_universal_witt_lift p dep A false + bool_tagged_universal_witt_lift p dep A true) T =
      ev A dep (bool_tagged_universal_witt_lift p dep A false) T * ev A dep (bool_tagged_universal_witt_lift p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : WittCoordinateLift p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × RelationTerm dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have ht : ∀ b l, WittVector.truncate (dep l) (WittCoordinateLift.map (ψ : _ →+* S) (bool_tagged_universal_witt_lift p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittCoordinateLift.map, WittVector.map_coeff]
    change ψ (rename (Prod.mk b) ((exists_universal_support_polynomial p dep A l).coeff k)) = _
    rw [universal_witt_coeff (⟨(l, k), k.2⟩ : RelationTerm dep)]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have h' := congrArg ψ h
  rwa [map_mul, map_coordinate_eval, map_coordinate_eval, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, ev_eq_of_truncate_eq (K := A) (ht false),
    ev_eq_of_truncate_eq (K := A) (ht true), ev_eq_of_truncate_eq (K := A) (z' := x + y) fun l => by
      simp only [Pi.add_apply, map_add, ht, cond_false, cond_true]] at h'

theorem exists_expand_of_pderiv_eq_zero {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A}
    (h : ∀ v, pderiv v T = 0) : ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := by
    intro a ha v
    by_contra wed_100
    have h1 : 1 ≤ a v := Nat.one_le_iff_ne_zero.2 fun h0 => wed_100 (h0 ▸ dvd_zero p)
    have e := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1] at e
    have hc := Nat.Coprime.cast (R := A) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 wed_100)
    rw [hp, isCoprime_zero_left] at hc
    exact mem_support_iff.1 ha (hc.mul_left_eq_zero.1 e.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  conv_rhs => rw [T.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem witt_character_of_expand (hp : (p : A) = 0) {T : Pol_101 A dep} (h : WittCharacter p (expand p T)) : WittCharacter p T where
  zero := by
    simpa only [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] using h.zero
  add := by
    refine witt_character_eval_add (expand_injective (Fact.out : p.Prime).pos ?_)
    rw [map_mul, map_coordinate_eval, map_coordinate_eval, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, witt_lift_map_expand hp, witt_lift_map_expand hp,
      ← frobenius_scaling_add, eval_frobenius_eq_eval_expand hp, eval_frobenius_eq_eval_expand hp, eval_frobenius_eq_eval_expand hp]
    exact h.add _ _ _

theorem exists_expand_of_linear_coeff_zero [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : Pol_101 A dep}
    (h : WittCharacter p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : Pol_101 A dep, WittCharacter p T' ∧ expand p T' = T := by
  obtain ⟨T', rfl⟩ := exists_expand_of_pderiv_eq_zero hp fun v =>
    partial_derivative_eq_zero_of_label (p := p) (fun u _ => by rw [h.analytic_fraction_derivation, h1, C_0, zero_mul]) v rfl
  exact ⟨T', witt_character_of_expand hp h, rfl⟩

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_4
