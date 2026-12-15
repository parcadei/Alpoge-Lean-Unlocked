import P.RationalCoordinatesOfBihomogeneous_M56355
import P.BihomogeneousComplexityBounds_M40798

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1.height_bound_with_error ModelLiftingPrinciples
open w_arith.V.EffectiveForm_1 (Bounded_1)
open w_arith.V.EffectiveForm_1.FiniteIndexData.AuxiliaryPolynomialBounds_1 (multiindex_of_degree card_polynomial_index_space_le)
open Fintype (card)

def ModelLiftingPrinciples.DominatedFunctional (Q z i x : ℕ) : Prop := x ≤ (Q + 2) ^ (z + 2) ^ i

namespace ModelLiftingPrinciples.DominatedFunctional
variable {Q z i j x x' : ℕ}

theorem mono (h : DominatedFunctional Q z i x) (hij : i ≤ j) : DominatedFunctional Q z j x :=
  le_trans h (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij))

theorem hei_100 (h : x ≤ z + 2) : DominatedFunctional Q z 1 x :=
  (Nat.lt_pow_self (by omega : 1 < Q + 2)).le.trans
      (Nat.pow_le_pow_right (by omega) (by rwa [pow_one]))

theorem pow (h : DominatedFunctional Q z i x) {e : ℕ} (he : e ≤ z + 2) : DominatedFunctional Q z (i + 1) (x ^ e) :=
  (Nat.pow_le_pow_left h e).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ he)))

theorem mul (h : DominatedFunctional Q z i x) (h' : DominatedFunctional Q z j x') : DominatedFunctional Q z (max i j + 1) (x * x') :=
  (Nat.mul_le_mul (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
    ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))

theorem add (h : DominatedFunctional Q z i x) (h' : DominatedFunctional Q z j x') : DominatedFunctional Q z (max i j + 1) (x + x') :=
  (Nat.add_le_add (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
      ((two_mul _).ge.trans
    ((Nat.mul_le_mul_right _ ((Nat.le_add_left 2 Q).trans
        (Nat.le_self_pow (by positivity) _))).trans
      ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))))

theorem constants_1 {G : ℕ → ℕ} {g₀ g n k b a' κ E m c₀ W Γ h k' y : ℕ}
    (scaled_span_pow_mul_mem : ∀ x, G x ≤ (x + 2) ^ G 0) (h₀ : G 0 ≤ z)
    (h₁ : 2 ≤ z) (h₂ : g₀ ≤ z) (h₃ : n + k + b + a' + κ + E ≤ g₀) (h₄ : m ≤ z) (h₅ : y ≤ z)
    (hg : g = g₀ + (Q + 1))
    (hc : c₀ ≤ G (g + n + k + b + a' + κ + E)) (hW : W = κ * k + G m + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hh : h = g * g + g + 4) (hk : k' = G (g + n + k + b + a' + κ + E + Γ) +
        (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G m + k + G g * (k + 1) + m * (W + G m) + m.factorial + h)) :
    DominatedFunctional Q z 100 (2 * g * (G m + 1)) ∧ DominatedFunctional Q z 100 (G h * (k' + 2) ^ y) := by
  have o : ∀ x, (h : x ≤ z + 2 := by omega) → DominatedFunctional Q z 1 x := fun _ => hei_100
  have app : ∀ {i x}, DominatedFunctional Q z i x → DominatedFunctional Q z (max i 1 + 1 + 1) (G x) := fun h =>
    le_trans (scaled_span_pow_mul_mem _) ((h.add (o 2)).pow (by omega))
  have eta_100 : DominatedFunctional Q z 2 g := hg ▸ ((o g₀).add (j := 0) ((Nat.le_succ _).trans (pow_one _).ge)).mono
      (by decide)
  have lm := (app (o m)).mono (j := 3) (by decide)
  have lift_of_bounded_product := ((((((eta_100.add (o n)).add (o k)).add (o b)).add (o a')).add (o κ)).add (o E)).mono
      (j := 8) (by decide)
  have lc := (mul (le_trans hc (app lift_of_bounded_product)) (o k)).mono (j := 11) (by decide)
  have has_lift : DominatedFunctional Q z 5 W := hW ▸ ((((o κ).mul (o k)).add lm).add (o 2)).mono (by decide)
  have h_loc_15189 : DominatedFunctional Q z 14 Γ := hΓ ▸ (((o 2).mul eta_100).mul
      ((lc.add ((o a').mul (has_lift.add (o 1)))).add (o 1))).mono (by decide)
  have transcendence_basis_specialization_step := ((app eta_100).mul (o (k + 1))).mono (j := 5) (by decide)
  have lie_hom_of_commutator : DominatedFunctional Q z 5 h := hh ▸ (((eta_100.mul eta_100).add eta_100).add (o 4)).mono (by decide)
  have affine_lie_morphism_of_torsion_fixed : DominatedFunctional Q z 2 m.factorial := (Nat.factorial_le_pow m).trans ((o m).pow (by omega))
  have l₁ := ((((lc.add (o 4)).add ((o E).mul transcendence_basis_specialization_step)).add ((o 2).mul has_lift)).add lm).mono (j := 15)
      (by decide)
  have l₂ := (((((l₁.add (o k)).add transcendence_basis_specialization_step).add ((o m).mul (has_lift.add lm))).add affine_lie_morphism_of_torsion_fixed).add lie_hom_of_commutator).mono (j := 20)
      (by decide)
  have h_loc_10834 : DominatedFunctional Q z 21 k' := hk ▸ ((app (lift_of_bounded_product.add h_loc_15189)).add l₂).mono (by decide)
  exact ⟨(((o 2).mul eta_100).mul (lm.add (o 1))).mono (by decide),
    ((app lie_hom_of_commutator).mul ((h_loc_10834.add (o 2)).pow (by omega))).mono (by decide)⟩

end ModelLiftingPrinciples.DominatedFunctional

set_option maxHeartbeats 800000 in
theorem number_field_polynomial_condition_11 : number_field_polynomial_complexity_condition := by
  intro exists_bihomogeneous_coordinates cancel a G G' step scaled_span_pow_mul_mem wide algebra short bound γ α β σ _ _ _ _ den num e u n k b a' κ
      E g₀ Q r hσ hn hsize
    hden hnum h_loc_16921
  classical
  have poly : ∀ x c, c ≤ (a + 10) ^ 2 → (x + 2) ^ c ≤ G x := fun x c hc => le_trans
    ((Nat.pow_le_pow_left (by omega) c).trans (Nat.pow_le_pow_right (by omega) hc)) (step.1.2 x)
  have hundred : 100 ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
  have up : ∀ x, x ≤ G x := fun x => le_trans (by omega)
      ((pow_one _).ge.trans (poly x 1 (by omega)))
  obtain ⟨g, h_arg_11927⟩ : ∃ g, g = g₀ + (Q + 1) := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hgr : 1 ≤ g * r := h_loc_16921.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : Q + 1 ≤ g))
    (pos_of_mul_pos_right (one_pos.trans_le h_loc_16921) (by positivity)).le)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ {P : MvPolynomial (γ ⊕ α) ℤ}, Bounded_1 g₀ P → Bounded_1 g P := fun h =>
    ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  set μ := multiindex_of_degree σ κ with hμ
  obtain ⟨c₀, h_le_5016, hc₀⟩ := algebra g n k b a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + b + a' + κ + E + Γ) +
      (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  obtain ⟨ρ', h_arg_9856, h_loc_17569⟩ := wide (parameter_index_type α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn (by omega)
  set N := card (parameter_index_type α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 with hN
  have lm : m ≤ G g₀ := (card_polynomial_index_space_le σ κ).trans
      (((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hσ)).trans
    (poly g₀ a ((Nat.le_add_right a 10).trans (Nat.le_self_pow two_ne_zero _))))
  have height_one_prime_weight : N ≤ G (G g₀) := by
    refine le_trans ?_ (poly _ 3 (by omega))
    have := up g₀
    have := Nat.mul_le_mul lm lm
    simp only [hN, parameter_index_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_unit,
      ← hm]
    rw [show (G g₀ + 2) ^ 3 = G g₀ ^ 3 + 6 * (G g₀ * G g₀) + 12 * G g₀ + 8 by ring, ← mul_assoc]
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = G (G (G g₀)) := ⟨_, rfl⟩
  have h_le_3540 : G N ≤ z := hz ▸ step.1.1 height_one_prime_weight
  have z₁ : G g₀ ≤ z := hz ▸ (up _).trans (up _)
  have z₀ := up g₀
  have z₂ : 2 ≤ G g₀ := le_trans (by omega) ((pow_one _).ge.trans (poly g₀ 1 (by omega)))
  have top : G z ≤ G' g₀ := hz ▸ (Function.id_le_iterate_of_id_le up 5 _).trans (step.2 g₀)
  have contains_special_linear_2 : G N ≤ G' g₀ := h_le_3540.trans ((up z).trans top)
  have fin : ∀ {x}, DominatedFunctional Q z 100 x → x ≤ (Q + 2) ^ G' g₀ := fun h =>
    le_trans h (Nat.pow_le_pow_right (Nat.succ_pos _) ((poly z 100 hundred).trans top))
  obtain ⟨coefficient_norm_4, hL2⟩ := (DominatedFunctional.constants_1 (fun x => by simpa using scaled_span_pow_mul_mem 0 x)
      ((step.1.1 (Nat.zero_le g₀)).trans z₁) (z₂.trans z₁)
    (z₀.trans z₁) (show n + k + b + a' + κ + E ≤ g₀ by omega)
        (lm.trans z₁) h_le_3540 h_arg_11927 h_le_5016 hW hΓ hh hk').imp fin fin
  clear hW hΓ hh hk' hN hcs
  have one : 1 ≤ G' g₀ := by
    have := up z
    omega
  have h_le_2057 : 1 ≤ G h := (up h).trans' (Nat.succ_pos _)
  have h_loc_20270 : (0 : ℝ) ≤ ((k' : ℝ) + 2) ^ G N := by positivity
  have h_lt_1294 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos h_loc_20270 (not_lt.1 hle)
    linarith
  have h_loc_8420 : (1 : ℝ) ≤ G h := by exact_mod_cast h_le_2057
  have h_loc_16084 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have h_lt_505 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos h_lt_1294 (by linarith))
  have h_le_5827 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_le_2802 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤
        1 / (2 * g * (cs + 1)))
      h_loc_16084.le
    rwa [one_div_mul_cancel h_loc_16084.ne'] at this
  have h_le_1549 : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h)
        (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have h_le_462 : ρ ≤ ρ' := by nlinarith
  have h_le_6531 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := one_le_pow₀ (by linarith [Q.cast_nonneg (α := ℝ)])
  refine ⟨ρ, ?_, ?_⟩
  · have h_ne_zero_454 : (0 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := by linarith
    rw [hρ, mul_min_of_nonneg _ _ h_ne_zero_454, mul_min_of_nonneg _ _ h_ne_zero_454]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ h_loc_16084, one_mul]
      exact_mod_cast coefficient_norm_4
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * (k' + 2) ^ G N : ℕ) : ℝ) ≤ ((Q    + 2) ^ G' g₀ : ℕ) := Nat.cast_le.2 hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h_arg_9856 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' h_loc_15676 h_loc_5765
  have h_loc_16021 : 0 ≤ J := by
    have h1 := ((exists_bihomogeneous_coordinates F).2 (G' g₀)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.local_log_height)) h_lt_505.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, co_mul_vec_eq_map_of_real_mul_vec, exi_115⟩ := rational_coordinates_of_bihomogeneous exists_bihomogeneous_coordinates cancel up bound short den num e u n k
      b a' κ E g c₀ W Γ
    k' (G' g₀) (1 / g) ρ ρ' hn hg (norm_sq_mul_pow_le_sum_of_squares hden) (fun l => norm_sq_mul_pow_le_sum_of_squares (hnum l)) (by omega)
        (by omega) hc₀ rfl rfl le_rfl h_loc_17569
    (by omega) contains_special_linear_2 h_lt_505 h_le_5827 h_le_2802 h_le_1549 h_le_462 hr₀ F J γ' c z τ M hP hγ' h_loc_15676 h_loc_5765
  exact ⟨H, hH, hhom, fun i => (co_mul_vec_eq_map_of_real_mul_vec i).trans (mul_le_mul_of_nonneg_right hr₀r h_loc_16021), exi_115⟩

end w_arith.RelativeForm_1
