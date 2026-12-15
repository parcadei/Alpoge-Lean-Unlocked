module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

private lemma effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 a P) (hab : a ≤ b) :
    Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private lemma bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma bounded_coeff_sum_equiv_1 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (h : Bounded_1 g R) (k : ℕ) :
    Bounded_1 g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ R k).trans h.1, le_trans ?_ h.2⟩
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k := by
    intro d e hde
    ext i
    simpa using congrArg (fun m : Option σ →₀ ℕ => m (some i)) hde
  calc ∑ d ∈ ((optionEquivLeft ℤ σ R).coeff k).support, (((optionEquivLeft ℤ σ R).coeff k).coeff d).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ R).coeff k).support.image (fun d : σ →₀ ℕ => d.optionElim k),
          (R.coeff m).natAbs := by
        rw [Finset.sum_image fun d _ e _ hde => hinj hde]
        simp [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hm
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hd

private lemma aeval_option_eq {σ K : Type} [CommRing K] (x : K) (y : σ → K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n with
    | none => simp [hp, optionEquivLeft_X_none]
    | some i => simp [hp, optionEquivLeft_X_some]

private lemma le_lift_of_le_iterate {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun c => by
    have h1 := hL.1.2 c
    have h2 : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    show c ≤ G c
    omega
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hL.2 b

theorem integral_extension_condition_holds_3 : rational_matrix_height_of_lift_adapted := by
  intro G G' hL h_loc_22492 E g ι w T h hT hw hh eva_108
  classical
  obtain ⟨R, hlo_118, hRb, h_loc_23339⟩ :=
    (h_loc_22492 E g ι).1 w (aeval w h) hw ⟨h, 1, hh, bounded_of_variable_or_constant g, by simp, by simp⟩
  set p := optionEquivLeft ℤ E.τ R with h_loc_5588
  have hp : p ≠ 0 := (EmbeddingLike.map_ne_zero_iff).2 hlo_118
  obtain ⟨k, hk⟩ : ∃ k, k = p.natTrailingDegree := ⟨_, rfl⟩
  have hpk : p.coeff k ≠ 0 := hk ▸ mt Polynomial.trailingCoeff_eq_zero.1 hp
  obtain ⟨q, hq⟩ : Polynomial.X ^ k ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : p.coeff k = q.coeff 0 := by
    rw [hq, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨p.coeff k, hpk,
    effective_form_bound_mono (bounded_coeff_sum_equiv_1 hRb _) (le_lift_of_le_iterate hL g), ?_⟩
  intro F _ w' hs hw'
  have tan_101 : q.eval₂ (aeval E.y).toRingHom (aeval w h) = 0 := by
    have h1 := h_loc_23339
    rw [aeval_option_eq, ← h_loc_5588, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ eva_108)
  have hcomp : ∀ (L : Type) [CommRing L] (v : ι → L),
      (aeval v : MvPolynomial ι ℤ →ₐ[ℤ] L).toRingHom.comp (rename (R := ℤ) T).toRingHom =
        (aeval (v ∘ T)).toRingHom := by
    intro L _ v
    ext a <;> simp
  have hS : aeval w (q.eval₂ (rename T).toRingHom h) = 0 := by
    have := Polynomial.hom_eval₂ q (rename (R := ℤ) T).toRingHom (aeval w).toRingHom h
    rw [hcomp, hT] at this
    exact this.trans tan_101
  have h2 := hs _ hS
  have := Polynomial.hom_eval₂ q (rename (R := ℤ) T).toRingHom (aeval w').toRingHom h
  rw [hcomp] at this
  rw [hcoeff]
  simpa [hw', Polynomial.eval₂_at_zero] using this.symm.trans h2

end w_arith.V.EffectiveForm_1.Pol_100
