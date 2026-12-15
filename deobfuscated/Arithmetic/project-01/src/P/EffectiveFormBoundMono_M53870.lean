import P.ExistsSIntegerToValuationSubring_M63483
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)

namespace factorial_growth_transfer
variable {k γ ι : Type} [Field k]

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 hg hP

theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) :
    Bounded_1 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g 0 P 0
  exact h hP f

theorem height_bound_option_equiv_left_1 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded_1 g R) :
    height_polynomial_bound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g 0 0 0
  exact h R hR

theorem aeval_substitution (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem eval_two_option_equiv_left_eq_aeval_1 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_1 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ height_1 c := by
  unfold height_1
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)
  linarith

theorem majorant_lower_bounds {b : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have ten_101 : (b + n + 2) ^ 2 ≤ power_growth_bound b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (ten_101.trans (hG.2 n)), hlt.trans_le (ten_101.trans (hG.2 n))⟩

theorem le_iterate_of_growth {b : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (majorant_lower_bounds hG _).1

theorem pointed_extension_bound [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant b G) (scaled_root_bound : Lang_1.specialized_root_height_bound G)
    (to_homogeneous_elimination_data : valuation_extension_polynomial_estimate b G) {d g : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.Pol_100 g) (hst : coordinate_polynomial_relations 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * height_1 c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < power_growth_bound b g := by unfold power_growth_bound; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := to_homogeneous_elimination_data (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => effective_form_bound_mono (majorant_lower_bounds hG g).1 (hsize.2.1 i))
    (effective_form_bound_mono hg (degree_coeff_bound_variable _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [eval_two_option_equiv_left_eq_aeval_1, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aeval_substitution]; conv_lhs => rw [hunique f]
  have hbound := scaled_root_bound (G (G g)) k 𝓛.γ c (a l) _ (height_bound_option_equiv_left_1 (bounded_rename_of_le hPb e))
    (by
      by_contra szp_100
      push Not at szp_100
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [szp_100])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [height_1] using hbound

end factorial_growth_transfer

open factorial_growth_transfer in
theorem factorial_growth_transfer_holds : factorial_growth_transfer := by
  intro b G G' exists_square_parameter_configuration scaled_root_bound to_homogeneous_elimination_data k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := exists_square_parameter_configuration.1
  set N := G (G (G g))
  have hH := one_le_height_1 c
  have h_loc_18213 : ∑ l, ht (a l) ≤ d * (N * height_1 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * height_1 c :=
          Finset.sum_le_sum fun l _ => pointed_extension_bound hG scaled_root_bound to_homogeneous_elimination_data hd hsize hst hs l
      _ = d * (N * height_1 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (majorant_lower_bounds hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h_loc_102 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_iterate_of_growth hG 5 _
    exact h1.trans_le ((h4 ▸ h_loc_102).trans (exists_square_parameter_configuration.2 g))
  have h_loc_11814 : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < height_1 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * height_1 c) + d * height_1 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * height_1 c := by push_cast; ring
    _ < G' g * height_1 c := mul_lt_mul_of_pos_right h_loc_11814 hpos

end w_arith.RelativeForm_1
