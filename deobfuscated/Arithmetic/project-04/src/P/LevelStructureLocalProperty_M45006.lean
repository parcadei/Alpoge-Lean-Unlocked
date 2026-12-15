module
public import P.TorsionTransformValuation_M46543
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma det_map_zmod_eq_one {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma modular_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_map_zmod_eq_one, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma x_rep_one_eq_one {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P : W'.Point} (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some h => simp [WeierstrassCurve.Affine.Point.xRep_some]

private lemma eq_or_neg_of_x_rep_eq {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P Q : W'.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (funext fun i => ?_)
  fin_cases i
  · exact h
  · exact (x_rep_one_eq_one hP).trans (x_rep_one_eq_one hQ).symm

variable {F : Type} [Field F] [NumberField F]

private lemma order_nonneg_iff_valuation_le_one {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ finite_place_order v x ↔ v.valuation F x ≤ 1 := by
  unfold finite_place_order
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma invariants_ne_zero_of_j_pole {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (wed_100 : 0 < -finite_place_order v (jInv_1 W)) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  constructor
  · intro h
    simp [jInv_1, h, finite_place_order] at wed_100
  · intro h
    have hj : jInv_1 W = ((1728 : ℕ) : F) := by
      have hrel := W.c_relation
      rw [h] at hrel
      rw [jInv_1, div_eq_iff hΔ]
      push_cast
      linear_combination -hrel
    have h0 := (order_nonneg_iff_valuation_le_one (v := v) ((1728 : ℕ) : F)).2
      (by have h1 := v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F); exact_mod_cast h1)
    rw [hj] at wed_100
    omega

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem level_structure_local_property (h_le_3977 : torsion_coordinate_fourier_expansion)
    (h_loc_3778 : polynomial_evaluation_valuation_condition) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : WeierstrassLevelStructure F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (h_le_5589 : finite_place_order v (6 * p : F) = 0) (wed_100 : 0 < -finite_place_order v (jInv_1 W)) {Ω : Type} [Field Ω]
    [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((finite_place_order w y : ℝ) : WithTop ℝ))
    (κ : prime_complex_subring p →+* L) (l : ℝ) :
    ∃ Λ : ℝ, ∀ (x : Ω) (g h : SL(2, ℤ)), ν x = ((l : ℝ) : WithTop ℝ) →
      torsion_transform_valuation P.e ν κ x g Λ → torsion_transform_valuation P.e ν κ x h Λ →
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
        h.1.map ((↑) : ℤ → ZMod p) = ε • g.1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → L, ∀ a b, d a b =
      (valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 a -
        (valuation_exponent_1 0 p : L) * torsion_point_coordinate P.e 0 b := ⟨_, fun _ _ => rfl⟩
  refine ⟨p * l + 1 + ∑ norm_bound_operator_action : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), |(finite_place_order w (d norm_bound_operator_action.1 norm_bound_operator_action.2) : ℝ)|,
    fun x g h hx scaled_observable_preserves_invariant_tensors mul_height_le_exp_of_log_height => ?_⟩
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set H := h.1.map ((↑) : ℤ → ZMod p) with hH
  have h_loc_17460 : IsUnit G.det := by rw [hG, det_map_zmod_eq_one]; exact isUnit_one
  have h_loc_1919 : ∀ a, G.mulVec (G⁻¹.mulVec (H.mulVec a)) = H.mulVec a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_loc_17460, Matrix.one_mulVec]
  have analytic_polynomial_condition_of_special_linear : ∀ a, a ≠ 0 → G⁻¹.mulVec (H.mulVec a) ≠ 0 := fun a ha h0 =>
    modular_mul_vec_ne_zero h ha (by rw [← h_loc_1919 a, h0, Matrix.mulVec_zero])
  have com_102 : ∀ a, a ≠ 0 →
      torsion_point_coordinate P.e 0 a = torsion_point_coordinate P.e 0 (G⁻¹.mulVec (H.mulVec a)) := by
    intro a ha
    have h_analytic_40 : H.mulVec a ≠ 0 := modular_mul_vec_ne_zero h ha
    obtain ⟨β, h_mem_1065, hβ⟩ := h_le_3977 0 p (H.mulVec a) h_analytic_40
    obtain ⟨D₁, h_le_6526⟩ := mul_height_le_exp_of_log_height 0 a (fun n => ⟨β n, h_mem_1065 n⟩) ha hβ
    obtain ⟨D₂, h_loc_679⟩ := scaled_observable_preserves_invariant_tensors 0 (G⁻¹.mulVec (H.mulVec a)) (fun n => ⟨β n, h_mem_1065 n⟩) (analytic_polynomial_condition_of_special_linear a ha)
      (by rw [h_loc_1919 a]; exact hβ)
    have hle := le_trans (le_min (h_le_6526 (max D₁ D₂) (le_max_left _ _))
      (h_loc_679 (max D₁ D₂) (le_max_right _ _))) (ν.map_sub _ _)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, ← hd] at hle
    by_contra eva_108
    have has_matrix_derivative_at_ratio : d a (G⁻¹.mulVec (H.mulVec a)) ≠ 0 := by
      intro h0
      apply eva_108
      have hm : (valuation_exponent_1 0 p : L) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) hp0))
      rw [hd] at h0
      exact mul_left_cancel₀ hm (sub_eq_zero.1 h0)
    rw [ν.map_mul, ν.map_pow, hν _ has_matrix_derivative_at_ratio, hx, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_le_coe, nsmul_eq_mul] at hle
    have hs := Finset.single_le_sum
      (f := fun norm_bound_operator_action : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => |(finite_place_order w (d norm_bound_operator_action.1 norm_bound_operator_action.2) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, G⁻¹.mulVec (H.mulVec a)))
    have habs := le_abs_self (finite_place_order w (d a (G⁻¹.mulVec (H.mulVec a))) : ℝ)
    simp only at hs
    linarith
  obtain ⟨hc₄, h_loc_21644⟩ := invariants_ne_zero_of_j_pole hΔ wed_100
  have h_loc_25190 : ∀ a, a ≠ 0 →
      G⁻¹.mulVec (H.mulVec a) = a ∨ G⁻¹.mulVec (H.mulVec a) = -a := by
    intro a ha
    have heq := com_102 a ha
    simp only [torsion_point_coordinate] at heq
    have h_loc_17728 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
    have hcc : algebraMap F L W.c₄ * algebraMap F L W.c₆ ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hc₄) ((map_ne_zero _).2 h_loc_21644)
    have hx0 := add_right_cancel (mul_left_cancel₀ hcc ((div_left_inj' h_loc_17728).1 heq))
    have eva_108 : ∀ c, c ≠ 0 → P.e c ≠ 0 := fun c hc h0 =>
      hc (P.emi_100 (h0.trans (map_zero P.e).symm))
    rcases eq_or_neg_of_x_rep_eq (eva_108 a ha) (eva_108 _ (analytic_polynomial_condition_of_special_linear a ha)) hx0 with h1 | h1
    · exact Or.inl (P.emi_100 h1).symm
    · rw [← map_neg] at h1
      have h2 := P.emi_100 h1
      exact Or.inr (neg_eq_iff_eq_neg.2 h2).symm
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      H.mulVec a = U.mulVec (G.mulVec a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    rcases h_loc_25190 a ha with hb | hb
    · exact ⟨1, by simp, (h_loc_1919 a).symm.trans (by rw [hb, Matrix.one_mulVec])⟩
    · exact ⟨-1, by simp, (h_loc_1919 a).symm.trans
        (by rw [hb, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec])⟩
  obtain ⟨U, hU, h_le_936⟩ := h_loc_3778 p _ H G (by omega) (Finset.card_le_two.trans (by norm_num)) exists_ad_nilpotent_eigenvector_of_row_pairings
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [h_le_936, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton.1 hU] at h_le_936
    exact ⟨-1, Or.inr rfl, by rw [h_le_936, neg_one_mul, neg_one_smul]⟩

end Corollaries_1
