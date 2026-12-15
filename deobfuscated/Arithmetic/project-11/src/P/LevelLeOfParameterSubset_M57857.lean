import P.SublatticeShiftAndTailConditions_M88220
import P.Jump_M41329

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
namespace absolute_value_bound_transfer_along_lift
open MvPolynomial TrivSqZeroExt w_arith.V.EffectiveForm_1
open Fintype (card)

variable {F : Type} [Field F] {w : AbsoluteValue F ℝ} {B : ℕ} {θ : ℝ}

theorem aeval_option_eq_eval_two {A ι : Type} [CommRing A] {_ : Algebra ℤ A} (y : ι → A)
    (f : MvPolynomial ι ℤ) :
    aeval y f = eval₂ (Int.castRingHom A) y f := by
  rw [aeval_def, Subsingleton.elim (algebraMap ℤ A) (Int.castRingHom A)]

theorem le_inv_pow_mul_of_pow_mul_le (h : PolynomialNorms.SublatticeShiftAndTailConditions w B θ) {k : ℕ} {x y : ℝ} (hxy : θ ^ k * x ≤ y) :
    x ≤ θ⁻¹ ^ k * y := by
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos h.pos k)]
  exact hxy

theorem bound_of_disjoint_prime_supports (h : PolynomialNorms.SublatticeShiftAndTailConditions w B θ) {ι : Type} {s : Finset ι} {a : ι → F} {x : ℝ}
    (hs : s.card ≤ B) (hx : 0 ≤ x)
    (ha : ∀ i ∈ s, w (a i) ≤ x) : w (∑ i ∈ s, a i) ≤ θ⁻¹ * x := by
  rw [le_inv_mul_iff₀ h.pos]
  exact h.sum ι s a x hs hx ha

theorem absolute_value_le_inv (h : PolynomialNorms.SublatticeShiftAndTailConditions w B θ) {n : ℕ} (hn : n ≤ B) : w n ≤ θ⁻¹ := by
  have := bound_of_disjoint_prime_supports h (s := Finset.range n) (a := fun _ => (1 : F)) (x := 1)
      (by simpa using hn) zero_le_one
    fun _ _ => by simp
  simpa using this

theorem lev_100 (h : PolynomialNorms.SublatticeShiftAndTailConditions w B θ) (hB : 2 ≤ B) {a b : F} {x : ℝ} (ha : w a ≤ x) (hb : w b ≤ x) :
    w (a + b) ≤ θ⁻¹ * x := by
  have := bound_of_disjoint_prime_supports h (s := Finset.univ) (a := fun i : Bool => if i then a else b) (x := x)
      (by simpa using hB)
    ((w.nonneg a).trans ha) fun i _ => by cases i <;> simpa
  simpa using this

theorem presentation_support_restriction (vector : PolynomialNorms.absolute_value_equivalence_2) {S P : Type} [Fintype S] [DecidableEq S] [Fintype P]
    (h : PolynomialNorms.SublatticeShiftAndTailConditions w B θ) {j : ℕ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (u : S → P → F) (u' : P → F) (s₀ : S) (hS : card S + 2 ≤ B)
        (hS' : card S ^ 2 ≤ B)
    (hP : card P ≤ B) (hu : ∀ p, w (u s₀ p) ≤ 1)
        (hsep : ∀ s, s ≠ s₀ → ∃ p, θ ^ j ≤ w (u s p - u s₀ p))
    (hQ : ∀ (t : P → ℕ) (M : S → ℝ),
        (∀ s, w (∑ p, t p * u s₀ p) ≤ M s ∧ ∀ p, w (t p * u s p) ≤ M s) →
      θ ^ 2 * (w (∑ p, t p * u' p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, t p * (u s p - u s₀ p)))
          ≤ Λ * ∏ s, M s)
    (p : P) : θ ^ (4 + 3 * card S + (2 + j + 3 * card S) * card S) * w (u' p) ≤ Λ := by
  obtain ⟨t, ht, good⟩ := vector F S P w B θ
      (fun s p => if s = s₀ then u' p else u s p - u s₀ p) h hS
  generalize 3 * card S = k at good ⊢
  have hθ := h.pos
  have hκ : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 h.le_one
  have h_ne_zero_697 : 0 ≤ θ⁻¹ := zero_le_one.trans hκ
  set L : S → ℝ := fun s => w (∑ p, t p * (u s p - u s₀ p)) with hL
  have hlo_168 : ∀ s, s ≠ s₀ → ∀ p, θ ^ k * w (u s p - u s₀ p) ≤ L s := fun s hs p => by
    simpa only [if_neg hs] using good s p
  have bounded_field_representation_one : ∀ s, s ≠ s₀ → 1 ≤ θ⁻¹ ^ (j + k) * L s := fun s hs => by
    obtain ⟨p, hp⟩ := hsep s hs
    refine le_inv_pow_mul_of_pow_mul_le h (le_trans ?_ (hlo_168 s hs p))
    rw [mul_one, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hpos : ∀ s, s ≠ s₀ → 0 < L s := fun s hs =>
    pos_of_mul_pos_left (a := L s) (b := θ⁻¹ ^ (j + k)) (by linarith [bounded_field_representation_one s hs]) (by positivity)
  have hlo_166 : ∀ p, w (t p) ≤ θ⁻¹ := fun p => absolute_value_le_inv h ((ht p).trans hS')
  have h_loc_5629 : ∀ p, w (t p * u s₀ p) ≤ θ⁻¹ := fun p => by
    rw [map_mul]
    exact (mul_le_mul (hlo_166 p) (hu p) (w.nonneg _) h_ne_zero_697).trans (mul_one _).le
  have hsum : w (∑ p, t p * u s₀ p) ≤ θ⁻¹ ^ 2 :=
    (bound_of_disjoint_prime_supports h (by simpa using hP) h_ne_zero_697 fun p _ => h_loc_5629 p).trans (sq _).ge
  have key := hQ t (fun s => if s = s₀ then θ⁻¹ ^ 2 else θ⁻¹ ^ (2 + j + k) * L s) fun s => by
    by_cases hs : s = s₀
    · subst hs
      simp only [if_true]
      exact ⟨hsum, fun p => (h_loc_5629 p).trans (by nlinarith)⟩
    · simp only [if_neg hs]
      have e : θ⁻¹ ^ (2 + j + k) * L s = θ⁻¹ * (θ⁻¹ * (θ⁻¹ ^ (j + k) * L s)) := by ring
      refine ⟨hsum.trans ?_, fun p => ?_⟩
      · rw [e, ← mul_assoc, ← sq]
        exact le_mul_of_one_le_right (by positivity) (bounded_field_representation_one s hs)
      · have h₁ : w (u s p - u s₀ p) ≤ θ⁻¹ ^ (j + k) * L s :=
          (le_inv_pow_mul_of_pow_mul_le h (hlo_168 s hs p)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (Nat.le_add_left k j)) (hpos s hs).le)
        have h₂ := lev_100 h (by omega) h₁ ((hu p).trans (bounded_field_representation_one s hs))
        rw [sub_add_cancel] at h₂
        rw [e, map_mul]
        exact mul_le_mul (hlo_166 p) h₂ (w.nonneg _) h_ne_zero_697
  have height_bound_prod : 0 < ∏ s ∈ Finset.univ.erase s₀, L s :=
      Finset.prod_pos fun s hs => hpos s (Finset.ne_of_mem_erase hs)
  have hM : (∏ s, if s = s₀ then θ⁻¹ ^ 2 else θ⁻¹ ^ (2 + j + k) * L s) ≤
      θ⁻¹ ^ (2 + (2 + j + k) * card S) * ∏ s ∈ Finset.univ.erase s₀, L s := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), if_pos rfl,
      Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs), Finset.prod_mul_distrib,
      Finset.prod_const, ← pow_mul, ← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ ?_) height_bound_prod.le
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) 2
  have h₃ : θ ^ 2 * w (∑ p, t p * u' p) ≤ θ⁻¹ ^ (2 + (2 + j + k) * card S) * Λ := by
    refine le_of_mul_le_mul_right ?_ height_bound_prod
    refine le_trans (le_of_eq (mul_assoc _ _ _)) (key.trans ?_)
    exact (mul_le_mul_of_nonneg_left hM hΛ).trans (le_of_eq (by ring))
  have h₄ : θ ^ k * w (u' p) ≤ w (∑ p, t p * u' p) := by simpa only [if_true] using good s₀ p
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos hθ _)] at h₃
  refine le_trans ?_ h₃
  calc _ = θ ^ (2 + (2 + j + k) * card S) * (θ ^ 2 * (θ ^ k * w (u' p))) := by ring
    _ ≤ _ := by gcongr

theorem large_degree_power_bounds {G G' : ℕ → ℕ} (h : Lift G G') {g d : ℕ} (hd : d ≤ g) : G ((g + 2) ^ 2) ≤ G' g ∧
    (d * d + 1 + 1) ^ d ^ d ≤ G' g ∧ d.factorial + 2 ≤ G' g ∧ d ^ d + 2 ≤ G' g ∧
        (d ^ d) ^ 2 ≤ G' g ∧
    d * d + 1 ≤ G' g ∧ 4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d ≤ G' g := by
  have hG := h.1
  have h₀ : d ≤ G^[0] g := hd
  have hc : ∀ {c : ℕ}, c ≤ 1000 → c ≤ G^[2] g := fun hc => hc.trans (hG.thousand_le_majorant g)
  have hg : (g + 2) ^ 2 ≤ G^[1] g := hG.pow_le_iterate_succ_of_prime_power_window (i := 0) le_rfl (by omega)
  have hs : d * d + 1 + 1 ≤ G^[2] g :=
      hG.up (le_trans (by nlinarith [Nat.mul_le_mul hd hd]) hg) (by norm_num)
  have hn : d ^ d ≤ G^[2] g := hG.up (hG.pow_le_span_bounded_monomials h₀ h₀) (by norm_num)
  have hf : d.factorial ≤ G^[2] g := hG.up (hG.factorial_mul_exp_pow_le h₀) (by norm_num)
  have h₃ : 3 * d ^ d ≤ G^[3] g := hG.mat_101 (hc (by norm_num)) hn
  have h₄ : d.factorial + 5 ≤ G^[3] g := hG.lev_100 hf (hc (by norm_num))
  have h₅ : (d.factorial + 5 + 3 * d ^ d) * d ^ d ≤ G^[5] g :=
      hG.mat_101 (hG.lev_100 h₄ h₃) (hG.up hn (by norm_num))
  have h₆ : 4 + 3 * d ^ d ≤ G^[5] g :=
      hG.up (hG.lev_100 (hG.up (hc (by norm_num)) (by norm_num)) h₃) (by norm_num)
  refine ⟨h.le (hG.apply_le_iterate_succ hg) (by norm_num), h.le (hG.pow_le_span_bounded_monomials hs hn) (by norm_num),
    h.le (le_trans (by omega) h₄) (by norm_num), h.le (hG.lev_100 hn (hc (by norm_num)))
        (by norm_num),
    h.le (hG.pow_le_span_bounded_monomials hn (hc (by norm_num))) (by norm_num), h.le (le_trans (by omega) hs)
        (by norm_num), ?_⟩
  rw [show 2 + (d.factorial + 3) = d.factorial + 5 by omega]
  exact h.le (hG.lev_100 h₆ h₅) (by norm_num)

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms.absolute_value_bound_transfer_along_lift

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace PolynomialNorms
open w_arith.V.AlgebraicSpecialization_1.PolynomialNorms
open MvPolynomial TrivSqZeroExt w_arith.V.EffectiveForm_1 absolute_value_bound_transfer_along_lift
open Fintype (card)

theorem absolute_value_estimate_11 : PolynomialNorms.absolute_value_bound_transfer_along_lift := by
  intro exists_bihomogeneous_coordinates dual_number_eval_1 product separation vector G G' h analytic_immersion_algebraic_dependence g d F _ w θ Λ z β x r hd hx
      inertia_action_of_finite_order hz hΛ hf hr
  obtain ⟨b₁, b₂, b₃, b₄, h_loc_19190, b₆, h_le_8812⟩ := large_degree_power_bounds h hd
  have mono : ∀ {a b : ℕ} {P : MvPolynomial (Fin d) ℤ}, a ≤ b → Bounded_1 a P → Bounded_1 b P :=
      fun {a b P} =>
    (exists_bihomogeneous_coordinates (Fin d) (Fin d) a b P P).1
  let y : Option (Fin d × Fin d) → MvPolynomial (Fin d) ℤ :=
      fun o => o.elim x fun norm_bound_operator_action => X norm_bound_operator_action.1 - X norm_bound_operator_action.2
  let ρ : Option (Fin d × Fin d) → F := fun o => o.elim r fun norm_bound_operator_action => (z norm_bound_operator_action.1 - z norm_bound_operator_action.2)⁻¹
  let x' : Option (Option (Fin d × Fin d)) → MvPolynomial (Fin d) ℤ := fun o => o.elim 1 y
  have hX : ∀ a : Fin d, Bounded_1 1 (X a : MvPolynomial (Fin d) ℤ) :=
      (exists_bihomogeneous_coordinates (Fin d) (Fin d) 0 0 0 0).2.2.1
  have hx' : ∀ o, Bounded_1 ((g + 2) ^ 2) (x' o) := by
    rintro (_ | _ | ⟨a, b⟩)
    · exact (exists_bihomogeneous_coordinates (Fin d) (Fin d) _ 0 0 0).2.2.2.1 1 Nat.one_le_two_pow
    · exact mono (by nlinarith) hx
    · have := (exists_bihomogeneous_coordinates (Fin d) (Fin d) 1 0 (X a) (-X b)).2.2.2.2.2.1 (hX a)
        ((exists_bihomogeneous_coordinates (Fin d) (Fin d) 1 0 (X b) 0).2.2.2.2.1 (hX b))
      rw [← sub_eq_add_neg] at this
      exact mono (by nlinarith) this
  have hcard : card (Fin d → Fin d) = d ^ d := by simp
  obtain ⟨f, hfb, hfv⟩ := analytic_immersion_algebraic_dependence ((g + 2) ^ 2) d _ x' (by simp; nlinarith [Nat.mul_le_mul hd hd]) hx'
  have key := presentation_support_restriction vector inertia_action_of_finite_order (j := d.factorial + 3) hΛ
      (fun (s : Fin d → Fin d) p => ρ p * aeval (z ∘ s) (y p))
    (fun p => ρ p * map_of_equiv_add_smul z β (y p)) id (hcard ▸ b₄) (hcard ▸ h_loc_19190) (by simpa using b₆) ?_ ?_ ?_ none
  · rw [hcard] at key
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one inertia_action_of_finite_order.pos.le inertia_action_of_finite_order.le_one h_le_8812)
        (w.nonneg _)).trans key
  · rintro (_ | ⟨a, b⟩)
    · exact hr
    · by_cases hab : z a - z b = 0
      · simp [ρ, hab]
      · simp [ρ, y, hab]
  · intro s hs
    obtain ⟨a, b, hab⟩ := separation F w _ d θ z s inertia_action_of_finite_order b₃ hz hs
    refine ⟨some (a, b), hab.trans (le_of_eq ?_)⟩
    simp only [ρ, y, Option.elim_some, map_sub, aeval_X, Function.comp_apply, id_eq, mul_sub]
  · intro t M hM
    have hb := product F (Fin d → Fin d) _ w _ θ Λ (fun s o => aeval (z ∘ s) (x' o))
      (fun s o => map_of_equiv_add_smul (z ∘ s) (β ∘ s) (x' o))
      (fun o => o.elim (-∑ p, t p * (ρ p * aeval (z ∘ id) (y p))) fun p => t p * ρ p) M id inertia_action_of_finite_order
      (by simpa using b₂) hΛ (fun s => (w.nonneg _).trans (hM s).1) ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) hb
      congr 2
      · congr 1
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, Function.comp_id]
        rw [show map_of_equiv_add_smul z β (1 : MvPolynomial (Fin d) ℤ) = 0 by simp [map_of_equiv_add_smul], zero_mul, zero_add]
        exact Finset.sum_congr rfl fun p _ => by ring
      · refine Finset.prod_congr rfl fun s _ => congrArg w ?_
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
        rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    · intro α
      have e : (∏ s : Fin d → Fin d, ∑ o, C (PolynomialNorms.exists_dual_coordinate_expansion (fun o => aeval (z ∘ s) (x' o))
          (fun o => map_of_equiv_add_smul (z ∘ s) (β ∘ s) (x' o)) o) * X o).coeff α =
          inl (aeval (PolynomialNorms.exists_sum_mul_of_mem_gen z) (f α)) + inr
              (map_of_equiv_add_smul (PolynomialNorms.exists_sum_mul_of_mem_gen z) (PolynomialNorms.coordinate_factor z β) (f α)) := by
        have exists_monic_division_degree_bound : ∀ (y v : Fin d → F) (P : MvPolynomial (Fin d) ℤ),
            eval₂ (Int.castRingHom _) (PolynomialNorms.exists_dual_coordinate_expansion y v) P = inl (aeval y P) + inr
                (map_of_equiv_add_smul y v P) := fun y v P =>
          (aeval_option_eq_eval_two _ _).symm.trans ((dual_number_eval_1 F).1 _ y v P)
        have h₁ := hfv (DualNumber F) (PolynomialNorms.exists_dual_coordinate_expansion z β) α
        simp only [aeval_option_eq_eval_two] at h₁
        rw [← exists_monic_division_degree_bound, ← (dual_number_eval_1 F).2, h₁]
        refine congrArg (fun Q : MvPolynomial (Option (Option (Fin d × Fin d)))
            (DualNumber F) => Q.coeff α) ?_
        refine Finset.prod_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
        exact congrArg (fun c => C c * X o) (exists_monic_division_degree_bound (z ∘ s) (β ∘ s) (x' o)).symm
      rw [e]
      simpa using hf _ (mono b₁ (hfb α))
    · rintro s (_ | p)
      · simp only [x', Option.elim_none, map_one, one_mul, AbsoluteValue.map_neg]
        exact (hM s).1
      · refine le_trans (le_of_eq (congrArg w ?_)) ((hM s).2 p)
        simp only [x', Option.elim_some]
        ring
    · rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
      simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun p _ => by ring

end ExplicitBounds_1.CountingFieldsBounds_1.PolynomialNorms
