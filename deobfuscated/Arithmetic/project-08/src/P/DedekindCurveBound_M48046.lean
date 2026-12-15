module
public import P.CurveOfJ_M57101

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

private lemma abs_nat_cast_le_one_of_nonarchimedean {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (wed_100 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (wed_100 _ _).trans (max_le ih (by simp))

private lemma abs_add_eq_left_of_lt_1 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (wed_100 : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((wed_100 a b).trans (max_le le_rfl h.le)) ?_
  have h1 := wed_100 (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

private lemma curve_of_j_base_change {F K : Type} [Field F] [Field K] [Algebra F K] (j : F) :
    (curve_of_j_1 j).baseChange K = curve_of_j_1 (algebraMap F K j) := by
  ext <;> simp [curve_of_j_1, WeierstrassCurve.baseChange, map_div₀, map_ofNat]

private lemma curve_of_j_local_invariants {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (wed_100 : IsNonarchimedean v) {t : K} (ht : 1 < v t) :
    absolute_value_weierstrass_curve_condition v (curve_of_j_1 t) ∧ v (curve_of_j_1 t).b₈ = (v t)⁻¹ := by
  have hd : v (t - 1728) = v t := by
    rw [sub_eq_add_neg]
    refine abs_add_eq_left_of_lt_1 wed_100 ?_
    rw [AbsoluteValue.map_neg]
    exact lt_of_le_of_lt (by exact_mod_cast abs_nat_cast_le_one_of_nonarchimedean wed_100 1728) ht
  have hvt : 0 < v t := one_pos.trans ht
  have has_matrix_derivative_at_ratio : t - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hvt.ne hd
  have hd' : v (t - 1728 + 1296) = v t := by
    rw [abs_add_eq_left_of_lt_1 wed_100, hd]
    rw [hd]
    exact lt_of_le_of_lt (by exact_mod_cast abs_nat_cast_le_one_of_nonarchimedean wed_100 1296) ht
  have h_loc_24234 : (curve_of_j_1 t).b₈ = -(t - 1728 + 1296) / (t - 1728) ^ 2 := by
    simp only [curve_of_j_1, WeierstrassCurve.b₈]
    field_simp
    ring
  have h_loc_12259 : v (curve_of_j_1 t).b₈ = (v t)⁻¹ := by
    rw [h_loc_24234, map_div₀, AbsoluteValue.map_neg, map_pow, hd', hd]
    field_simp
  have h_loc_14054 : v (72 : K) ≤ 1 := by exact_mod_cast abs_nat_cast_le_one_of_nonarchimedean wed_100 72
  have h4 : v (4 : K) ≤ 1 := by exact_mod_cast abs_nat_cast_le_one_of_nonarchimedean wed_100 4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h_loc_12259⟩
  · simp [curve_of_j_1, WeierstrassCurve.b₂]
  · have : (curve_of_j_1 t).b₄ = -72 / (t - 1728) := by
      simp only [curve_of_j_1, WeierstrassCurve.b₄]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_loc_12259, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h_loc_14054
  · have : (curve_of_j_1 t).b₆ = -4 / (t - 1728) := by
      simp only [curve_of_j_1, WeierstrassCurve.b₆]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_loc_12259, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h4
  · rw [h_loc_12259]
    exact inv_lt_one_of_one_lt₀ ht
  · intro h
    rw [h, map_zero] at h_loc_12259
    exact (inv_pos.mpr hvt).ne h_loc_12259

private lemma local_height_galois_invariant {F : Type} [Field F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ x, v (σ x) = v x) (Q : weierstrass_representation_space W) :
    local_point_height v (W.baseChange (AlgebraicClosure F)) (galois_action_on_points W σ Q) =
      local_point_height v (W.baseChange (AlgebraicClosure F)) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [local_point_height, galois_action_on_points, Affine.Point.map_some, Affine.Point.xRep_some]
    simp [hσ]

private lemma local_height_sign_invariant {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) {s : ℤ} (hs : s = 1 ∨ s = -1) (P : W.toAffine.Point) :
    local_point_height v W (s • P) = local_point_height v W P := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · simp [local_point_height]

private lemma exists_uniform_sign_mod_line {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (u : Fin 2 → ZMod p)
    (h : ∀ a, (∃ c : ZMod p, G a - a = c • u) ∨ ∃ c : ZMod p, G a + a = c • u) :
    ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧ ∀ a, ∃ c : ZMod p, G a = s • a + c • u := by
  set S := Submodule.span (ZMod p) {u}
  have hmem : ∀ x, x ∈ S ↔ ∃ c : ZMod p, x = c • u := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have h' : ∀ a, G a - a ∈ S ∨ G a + a ∈ S := fun a => by
    rcases h a with hc | hc
    · exact Or.inl ((hmem _).2 hc)
    · exact Or.inr ((hmem _).2 hc)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have directional_product_mem : ∀ x, (2 : ZMod p) • x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem (2 : ZMod p)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ S := by
    by_contra szp_100
    push Not at szp_100
    obtain ⟨c₀, h₀⟩ := (hmem _).1 (szp_100 (Pi.single 0 1))
    obtain ⟨c₁, h₁⟩ := (hmem _).1 (szp_100 (Pi.single 1 1))
    have symplectic_entry_eq_dot_product := congrFun h₀ 0
    have h_loc_17818 := congrFun h₀ 1
    have h_loc_8636 := congrFun h₁ 1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at symplectic_entry_eq_dot_product h_loc_17818 h_loc_8636
    rw [Pi.single_eq_of_ne (by decide)] at h_loc_17818
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      simp at symplectic_entry_eq_dot_product
    have hu1 : u 1 = 0 := (mul_eq_zero.mp h_loc_17818.symm).resolve_left hc₀
    rw [hu1, mul_zero] at h_loc_8636
    exact one_ne_zero h_loc_8636
  have h_loc_17460 : G u ∈ S := by
    rcases h' u with hu | hu
    · have := S.add_mem hu (Submodule.mem_span_singleton_self u)
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hu (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_right] at this
  have h_le_6322 : ∀ x ∈ S, G x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := (hmem _).1 hx
    rw [show G (c • u) = c • G u from ZMod.map_smul G c u]
    exact S.smul_mem c h_loc_17460
  rcases h' a₀ with h0 | h0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    suffices hs : G a - a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.sub_mem (h_le_6322 a ha) ha
    rcases h' a with h1 | h1
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha
      apply directional_product_mem
      have : (2 : ZMod p) • a = (G a + a) + (G a₀ - a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha₀
      apply directional_product_mem
      have : (2 : ZMod p) • a₀ = (G (a + a₀) + (a + a₀)) - (G a + a) - (G a₀ - a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    suffices hs : G a + a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [neg_one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.add_mem (h_le_6322 a ha) ha
    rcases h' a with h1 | h1
    swap
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha₀
      apply directional_product_mem
      have : (2 : ZMod p) • a₀ = (G a - a) + (G a₀ + a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha
      apply directional_product_mem
      have : (2 : ZMod p) • a = (G (a + a₀) + (a + a₀)) - (G a - a) - (G a₀ + a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0

private lemma prime_smul_residue_vector_3 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : p • a = 0 := by
  ext i
  simp [nsmul_eq_mul]

private lemma nonzero_torsion_image_basis_independent {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    (he₀ : torsion_basis_condition_1 W p e₀)
    (he : torsion_basis_condition_1 W p e) :
    (Finset.univ.erase 0).image e₀ = (Finset.univ.erase 0).image e := by
  have key : ∀ e' : (Fin 2 → ZMod p) →+ weierstrass_representation_space W, torsion_basis_condition_1 W p e' →
      ∀ T, T ∈ (Finset.univ.erase 0).image e' ↔ T ≠ 0 ∧ p • T = 0 := by
    intro e' lie_bracket_eq_zero_of_ne T
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun h => ha (lie_bracket_eq_zero_of_ne.1 (by rw [h, map_zero])), ?_⟩
      rw [← map_nsmul, prime_smul_residue_vector_3, map_zero]
    · rintro ⟨hT, hpT⟩
      obtain ⟨a, rfl⟩ := lie_bracket_eq_zero_of_ne.2 T hpT
      exact ⟨a, fun h => hT (by rw [h, map_zero]), rfl⟩
  ext T
  rw [key e₀ he₀, key e he]

private lemma torsion_product_basis_independent_1 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    (he₀ : torsion_basis_condition_1 W p e₀)
    (he : torsion_basis_condition_1 W p e) (f : weierstrass_representation_space W → AlgebraicClosure F) :
    ∏ a ∈ Finset.univ.erase 0, f (e₀ a) = ∏ a ∈ Finset.univ.erase 0, f (e a) := by
  rw [← Finset.prod_image (f := f) (g := e₀) (by intro x _ y _ hxy; exact he₀.1 hxy),
    ← Finset.prod_image (f := f) (g := e) (by intro x _ y _ hxy; exact he.1 hxy),
    nonzero_torsion_image_basis_independent he₀ he]

private lemma one_lt_abs_norm_height_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)

theorem dedekind_curve_bound : curve_integrality_condition_1 := by
  intro h_arg_6423 h_arg_6934 h_arg_9350 h_arg_8501 h_arg_5020 h_loc_17789 F _ _ W p _ w e hΔ five_le_prime_1 hwp he h_loc_23654
  obtain ⟨v, D, h_loc_22464⟩ := h_arg_6423 F w
  obtain ⟨hna, -, h_loc_12629, h_arg_3429, -⟩ := id h_loc_22464
  have hp : p.Prime := Fact.out
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_lt_466 : 0 < finite_place_order w (p : F) := by
    have h0 : w.valuation F (p : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
    have h1 : WithZero.log (w.valuation F (p : F)) <
        WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
      (WithZero.log_lt_log h0 one_ne_zero).mpr hwp
    simp only [WithZero.log_one] at h1
    simp only [finite_place_order]
    omega
  have hP : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast five_le_prime_1
    nlinarith
  have h_loc_3818 : finite_place_order w (jInv_1 W) < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hj0 : jInv_1 W ≠ 0 := by
    intro h
    rw [h] at h_loc_3818
    simp [finite_place_order] at h_loc_3818
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_arg_8980
  have hq : 1 < q := one_lt_abs_norm_height_one w
  have h_loc_9170 : v (algebraMap F _ (jInv_1 W)) = q ^ (-finite_place_order w (jInv_1 W)) := h_loc_12629 _ hj0
  have h_lt_309 : 1 < v (algebraMap F _ (jInv_1 W)) := by
    rw [h_loc_9170]
    exact one_lt_zpow₀ hq (by omega)
  have hvp : v (p : AlgebraicClosure F) = q ^ (-finite_place_order w (p : F)) := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact h_loc_12629 _ hp0
  have h_loc_19364 : v (p : AlgebraicClosure F) < 1 := by
    rw [hvp]
    exact zpow_lt_one_of_neg₀ hq (by omega)
  have h_loc_13943 : jInv_1 W ≠ 1728 := by
    intro h
    have h1 := abs_nat_cast_le_one_of_nonarchimedean hna 1728
    rw [h, map_ofNat] at h_lt_309
    push_cast at h1
    linarith
  obtain ⟨-, -, φ, h_ne_zero_604, h_arg_11666⟩ := h_arg_9350 F W hΔ hj0 h_loc_13943
  have ind_103 : absolute_value_weierstrass_curve_condition v ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)) ∧
      v ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)).b₈ =
        (v (algebraMap F _ (jInv_1 W)))⁻¹ := by
    rw [curve_of_j_base_change]
    exact curve_of_j_local_invariants hna h_lt_309
  set e' : (Fin 2 → ZMod p) →+ weierstrass_representation_space (curve_of_j_1 (jInv_1 W)) :=
    φ.toAddMonoidHom.comp e with h_arg_2090
  have lie_bracket_eq_zero_of_ne : Function.Injective e' := φ.injective.comp he.1
  have h_loc_20221 : ∀ a, a ≠ 0 → addOrderOf (e a) = p := fun a ha => by
    rw [addOrderOf_injective e he.1 a]
    exact addOrderOf_eq_prime (prime_smul_residue_vector_3 a) ha
  have h_loc_12721 : ∀ a, a ≠ 0 →
      (∀ c : ZMod p,
        local_point_height v ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)) (e' (c • a)) = 1) →
      v (algebraMap F _ (jInv_1 W)) ^ (p - 1) ≤
        v (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (e a)) := by
    intro a ha hpos
    have h_loc_11950 : addOrderOf (e' a) = p := by
      rw [addOrderOf_injective e' lie_bracket_eq_zero_of_ne a]
      exact addOrderOf_eq_prime (prime_smul_residue_vector_3 a) ha
    have h := h_arg_5020 (AlgebraicClosure F) v
      ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)) p (e' a) hna
      ind_103.1 hp five_le_prime_1 h_loc_19364 h_loc_11950 (fun k => by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact hpos _)
    rw [h_arg_11666 p (e a) (h_loc_20221 a ha)]
    rw [ind_103.2, inv_pow] at h
    have h_lt_1150 : 0 < v (algebraMap F _ (jInv_1 W)) ^ (p - 1) := by positivity
    rw [le_mul_inv_iff₀ h_lt_1150, one_mul] at h
    exact h
  rcases h_arg_8501 (AlgebraicClosure F) v ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)) p e'
    hna ind_103.1
    (by omega) lie_bracket_eq_zero_of_ne with szp_100 | ⟨u, hu, h_loc_17868, h_loc_19963⟩
  · exfalso
    obtain ⟨e₀, he₀, height_bound_prod⟩ := h_loc_17789 F W p hΔ (by omega)
    rw [torsion_product_basis_independent_1 he₀ he] at height_bound_prod
    have wed_100 := congrArg v height_bound_prod
    rw [map_one, map_mul, map_pow, map_prod] at wed_100
    have hb : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
        v (algebraMap F _ (jInv_1 W)) ^ (p - 1) ≤
          v (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (e a)) :=
      fun a ha => h_loc_12721 a (Finset.ne_of_mem_erase ha) (fun c => szp_100 _)
    have hle := Finset.prod_le_prod₀ (fun a _ => by positivity) hb
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    have h_loc_10168 := mul_le_mul_of_nonneg_left hle
      (by positivity : (0 : ℝ) ≤ v (p : AlgebraicClosure F) ^ (12 * (p - 1)))
    rw [wed_100, hvp, h_loc_9170, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by positivity)] at h_loc_10168
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 0 < -finite_place_order w (p : F) * ((12 * (p - 1) : ℕ) : ℤ) +
        -finite_place_order w (jInv_1 W) * (((p - 1) * (p ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      have h3 : (0 : ℤ) < (p : ℤ) - 1 := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast five_le_prime_1
        omega
      nlinarith
    exact absurd h_loc_10168 (not_le.mpr (one_lt_zpow₀ hq parabolic_lie_automorphism_exp_of_nilpotent_ad))
  · refine ⟨v, D, u, h_loc_22464, hu, h_loc_12721 u hu h_loc_17868, ?_,
      fun ζ hζ => h_arg_6934 F w p v D ζ hp h_loc_22464 hwp hζ⟩
    intro σ hσ
    have h_loc_8803 := h_arg_3429 σ hσ
    obtain ⟨s, hs, h_surj_15⟩ := h_ne_zero_604 σ
    have h_loc_20120 : ∀ a, ∃ b, e b = galois_action_on_points W σ (e a) := fun a => by
      obtain ⟨b, hb⟩ := he.2 (galois_action_on_points W σ (e a)) (by
        rw [← map_nsmul, ← map_nsmul, prime_smul_residue_vector_3, map_zero, map_zero])
      exact ⟨b, hb⟩
    choose g hg using h_loc_20120
    let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := g
        map_zero' := he.1 (by rw [hg, map_zero, map_zero])
        map_add' := fun a b => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
    have hpos : ∀ a,
        local_point_height v ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)) (e' (g a)) =
        local_point_height v ((curve_of_j_1 (jInv_1 W)).baseChange (AlgebraicClosure F)) (e' a) := fun a => by
      change local_point_height _ _ (φ (e (g a))) = local_point_height _ _ (φ (e a))
      rw [hg, h_surj_15, local_height_sign_invariant _ _ hs, local_height_galois_invariant (curve_of_j_1 (jInv_1 W)) v σ h_loc_8803]
    obtain ⟨s', hs', hG⟩ := exists_uniform_sign_mod_line (by omega) G u (fun a => h_loc_19963 (g a) a (hpos a))
    refine ⟨s', hs', fun a => ?_⟩
    obtain ⟨c, hc⟩ := hG a
    exact ⟨c, by rw [← hg]; exact congrArg e hc⟩

end Corollaries_1
