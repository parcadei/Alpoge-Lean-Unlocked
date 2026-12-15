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
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem coeff_iterate_frobenius_1 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', frobenius_coeff_of_char hp, ih, ← pow_mul, ← pow_succ]

theorem frobenius_scaling_coeff_1 (hp : (p : S) = 0) (i : ι → ℕ) (z : WittCoordinateLift p ι S) (l : ι) (k : ℕ) :
    (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  coeff_iterate_frobenius_1 hp _ _ _

theorem frobenius_scaling_add (i : ι → ℕ) (x y : WittCoordinateLift p ι S) : WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i (x + y) = WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i x + WittCoordinateLift.frobenius_scaling_of_pow_mem_subring i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem nat_cast_zero_of_algebra {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem universal_witt_coeff (v : RelationTerm dep) : (exists_universal_support_polynomial p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem eval_frobenius_eq_eval_expand (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : WittCoordinateLift p ι S) (Q : Pol_101 A dep) :
    ev A dep (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_variable, frobenius_scaling_coeff_1 (nat_cast_zero_of_algebra hp S), AlgHom.comp_apply, expand_X, map_pow, ev_variable, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def bool_tagged_universal_witt_lift (b : Bool) : WittCoordinateLift p ι (MvPolynomial (Bool × RelationTerm dep) A) :=
  WittCoordinateLift.map ((rename (Prod.mk b) : Pol_101 A dep →ₐ[A] _) : Pol_101 A dep →+* MvPolynomial (Bool × RelationTerm dep) A) (exists_universal_support_polynomial p dep A)

theorem witt_lift_map_expand (hp : (p : A) = 0) (b : Bool) :
    WittCoordinateLift.map ((expand p (σ := Bool × RelationTerm dep) (R := A) :) : _ →+* _) (bool_tagged_universal_witt_lift p dep A b) =
      WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun _ => 1) (bool_tagged_universal_witt_lift p dep A b) := by
  funext l
  ext1 k
  rw [frobenius_scaling_coeff_1 (nat_cast_zero_of_algebra hp _)]
  simp only [WittCoordinateLift.map, bool_tagged_universal_witt_lift, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : Pol_101 A dep) = X (b, (⟨(l, k), h⟩ : RelationTerm dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem witt_character_eval_add {T : Pol_101 A dep}
    (h : ev A dep (bool_tagged_universal_witt_lift p dep A false + bool_tagged_universal_witt_lift p dep A true) T =
      ev A dep (bool_tagged_universal_witt_lift p dep A false) T * ev A dep (bool_tagged_universal_witt_lift p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : WittCoordinateLift p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × RelationTerm dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (WittCoordinateLift.map (ψ : _ →+* S) (bool_tagged_universal_witt_lift p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (exists_universal_support_polynomial p dep A l).coeff k = X ⟨(l, k), k.2⟩ := universal_witt_coeff ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, WittCoordinateLift.map, bool_tagged_universal_witt_lift, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := ev_eq_of_truncate_eq (K := A) (hψ false)
  have hy := ev_eq_of_truncate_eq (K := A) (hψ true)
  have hxy : ev A dep (WittCoordinateLift.map (ψ : _ →+* S) (bool_tagged_universal_witt_lift p dep A false) +
      WittCoordinateLift.map (ψ : _ →+* S) (bool_tagged_universal_witt_lift p dep A true)) = ev A dep (x + y) :=
    ev_eq_of_truncate_eq fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, map_coordinate_eval, map_coordinate_eval, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, hx, hy, hxy] at this
  exact this

theorem exists_expand_of_pderiv_eq_zero {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra wed_100
    have height_cons_one_le_sum : a v ≠ 0 := fun h0 => wed_100 (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 height_cons_one_le_sum))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 wed_100).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem witt_character_of_expand (hp : (p : A) = 0) {T : Pol_101 A dep} (h : WittCharacter p (expand p T)) : WittCharacter p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := witt_character_eval_add <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, map_coordinate_eval, map_coordinate_eval, map_coordinate_eval, WittCoordinateLift.witt_lift_map_add, witt_lift_map_expand hp, witt_lift_map_expand hp, ← frobenius_scaling_add,
      eval_frobenius_eq_eval_expand hp, eval_frobenius_eq_eval_expand hp, eval_frobenius_eq_eval_expand hp, h.add]

theorem exists_expand_of_linear_coeff_zero [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : Pol_101 A dep}
    (h : WittCharacter p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : Pol_101 A dep, WittCharacter p T' ∧ expand p T' = T := by
  have hd : ∀ v : RelationTerm dep, pderiv v T = 0 := fun v =>
    partial_derivative_eq_zero_of_label (p := p) (fun u _ => by rw [h.analytic_fraction_derivation, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := exists_expand_of_pderiv_eq_zero hp hd
  exact ⟨T', witt_character_of_expand hp h, rfl⟩

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_4
