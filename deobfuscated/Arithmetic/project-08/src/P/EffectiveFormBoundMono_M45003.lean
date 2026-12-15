module
public import P.Sized_M66245
import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial

namespace bounded_polynomial_representation_3

theorem bounded_finset_prod {ι τ : Type} (s : Finset τ) (b : τ → MvPolynomial ι ℤ) (e : ℕ)
    (hb : ∀ t ∈ s, Bounded_1 e (b t)) : Bounded_1 (s.card * e) (∏ t ∈ s, b t) := by
  refine ⟨(totalDegree_finsetProd s b).trans ?_, ?_⟩
  · have h := Finset.sum_le_card_nsmul s (fun t => (b t).totalDegree) e fun t ht => (hb t ht).1
    simpa using h
  · have h₁ := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height_prod_le s b
    have h₂ : ∏ t ∈ s, w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (b t) ≤ ∏ _t ∈ s, 2 ^ e :=
      Finset.prod_le_prod fun t ht => (hb t ht).2
    rw [Finset.prod_const, ← pow_mul, mul_comm e] at h₂
    exact h₁.trans h₂

theorem effective_form_bound_mono {ι : Type} {e e' : ℕ} {P : MvPolynomial ι ℤ} (h : e ≤ e') (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih (G b))
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b

theorem mul_le_lift_1 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g * G g ≤ G' g := by
  have hg : g ≤ G g := le_iterate_of_growth hL.1 1 g
  have h₂ : g * G g ≤ G^[2] g := by
    calc g * G g ≤ G g * G g := Nat.mul_le_mul_right _ hg
      _ ≤ (G g + 2) ^ (G g + 2) := by
        rw [← pow_two]
        exact (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 2).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _))
      _ ≤ G (G g) := hL.1.2 _
      _ = G^[2] g := rfl
  calc g * G g ≤ G^[2] g := h₂
    _ ≤ G^[97] (G^[2] g) := le_iterate_of_growth hL.1 97 _
    _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
    _ ≤ G' g := hL.2 g

theorem cone_condition_of_prime_windows {K F ι : Type} [Field K] [Field F] (w : ι → K) (w' : ι → F) (hw : Specialises_1 w w') :
    ∃ z : FieldValuedPoint K F, (∀ (x : K) (a b : MvPolynomial ι ℤ), aeval w' b ≠ 0 → aeval w b * x = aeval w a → x ∈ z.A) ∧
      ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l := by
  let M₀ : Submonoid (MvPolynomial ι ℤ) :=
    { carrier := {p | aeval w' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have h_loc_3537 : ∀ s : M₀, aeval w' (s : MvPolynomial ι ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w).toRingHom) fun s => Ne.isUnit fun h => h_loc_3537 s (hw _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w').toRingHom) fun s => Ne.isUnit (h_loc_3537 s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w' p :=
    fun p => IsLocalization.lift_eq _ _
  have exists_det_difference_representation : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hw p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (h_loc_3537 s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' exists_det_difference_representation).comp (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have com_102 : ∀ x, (FieldValuedPoint.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold FieldValuedPoint.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ = Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨FieldValuedPoint.mk ψ.range φ, ?_, fun l => ⟨?_, ?_⟩⟩
  · intro x a b hb hab
    have hbw : aeval w b ≠ 0 := fun h => hb (hw b h)
    show x ∈ ψ.range
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) a (⟨b, hb⟩ : M₀))
    rw [map_mul, hψ, hψ] at e
    refine RingHom.mem_range.mpr ⟨_, mul_right_cancel₀ hbw (e.trans ?_)⟩
    rw [← hab, mul_comm]
  · show w l ∈ ψ.range
    exact RingHom.mem_range.mpr ⟨algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l), by rw [hψ, aeval_X]⟩
  · have e := com_102 (algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

end bounded_polynomial_representation_3

open bounded_polynomial_representation_3 in
theorem bounded_polynomial_representation : bounded_polynomial_representation_3 := by
  intro G G' hL hS E g ι _ w 𝒢 hw hgen h𝒢
  have hq : ∀ f : 𝒢, ∃ a b : MvPolynomial ι ℤ, Bounded_1 (G g) a ∧ Bounded_1 (G g) b ∧ aeval w b ≠ 0 ∧
      aeval w b * (f : E.K) = aeval w a := fun f =>
    hS.2.2.2.2.1 E g ι w f hw (h𝒢.2 f f.2) (by rw [hgen]; exact IntermediateField.mem_top)
  choose a b hab using hq
  refine ⟨∏ f, b f, ?_, ?_, ?_⟩
  · refine effective_form_bound_mono ?_ (bounded_finset_prod Finset.univ b (G g) fun f _ => (hab f).2.1)
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ h𝒢.1).trans (mul_le_lift_1 hL g)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => (hab f).2.2.1
  · intro F _ w' commuting_matrix_polynomial_relation hh
    rw [map_prod, Finset.prod_ne_zero_iff] at hh
    obtain ⟨z, hz, hl⟩ := cone_condition_of_prime_windows w w' commuting_matrix_polynomial_relation
    exact ⟨z, fun f hf => hz f (a ⟨f, hf⟩) (b ⟨f, hf⟩) (hh _ (Finset.mem_univ _)) (hab ⟨f, hf⟩).2.2.2, hl⟩

end w_arith.V.EffectiveForm_1.Field
