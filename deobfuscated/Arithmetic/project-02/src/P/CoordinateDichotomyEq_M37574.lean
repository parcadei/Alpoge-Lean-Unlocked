import P.SumSnocSmul_M49613

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedLinearIndependence

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem adapted_family_cast_succ {N : IterateUpperBound L t} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {n : ℕ} {e : Fin (n + 1) → V}
    (h : is_adapted_family N ν e) : is_adapted_family N ν (fun i => e i.castSucc) := by
  intro γ b b' hm a
  have h1 := h γ b b' hm (Fin.snoc a 0)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_smul,
    add_zero] at h1
  exact h1

theorem coordinate_dichotomy_eq {N : IterateUpperBound L t} {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

theorem special_linear_analytic_bound (h_loc_23042 : valuation_extension_criterion) (hC : Bou_101) (hS : bounded_subspace_of_le) (hB : valuation_field_condition) (hb : TrivialPolynomialReduction L t)
    (hM : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) {n : ℕ} (e : Fin (n + 1) → V)
    (he : LinearIndependent Ω e) (hr : is_adapted_family N ν e) (ha : is_bounded_subspace ν (.span Ω (Set.range e)))
    (h1 : ∀ b j, ν b (e j) ≤ 1) :
    ∃ D : CartierDivisor L N.1, 0 ≤ D.finrank_adjoin_le_card_of_galois_labels ∧
      (D.finrank_adjoin_le_card_of_galois_labels : ℝ) ≤ finrank L⟮t⟯ N.1 * (weighted_subspace_height ν (.span Ω (Set.range e)) -
        weighted_subspace_height ν (.span Ω (Set.range fun i : Fin n => e i.castSucc))) ∧
      ∀ x : N.1, (∃ y : Fin n → Ω, ∀ b, ν b (∑ i, y i • e i.castSucc + (x : Ω) • e (Fin.last n)) ≤ 1) →
        x ∈ galois_double_theta_translate L D := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with h_arg_10577
  obtain ⟨hme_108, π, hsurj, h_loc_19963, h_loc_11950, hsum, -⟩ := hM.exists_finsupp_finite_place_exponents N
  have := hme_108
  have hloc : ∀ b : AbsoluteValueExtensionPoint L t, ∃ β : ℝ≥0, 0 < β ∧ 0 < compact_chart_density_gluing Ω (ν b) e' ∧
      compact_chart_density_gluing Ω (ν b) e = compact_chart_density_gluing Ω (ν b) e' * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b.1 y ≤ ν b (∑ i, a i • e' i + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν b (∑ i, a i • e' i + e (Fin.last n)) = β := fun b =>
    exists_valued_basis_extension (h_loc_23042 Ω V V b.1).sub (h_loc_23042 Ω V V b.1).log_derivative_eq_derivative_mul_inv_prod e he (ha.1 b)
  choose β h_lt_1188 h_lt_791 hvol hei_109 h_exists_82 using hloc
  have h_loc_1360 : ∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses N b b' → β b ≤ β b' := by
    intro b b' hs
    obtain ⟨γ, hγ⟩ := hM.conj N b b' hs
    obtain ⟨a, ha'⟩ := h_exists_82 b'
    have h2 := hr γ b b' hγ (Fin.snoc a 1)
    have h4 : ∑ i, γ ((Fin.snoc a 1 : Fin (n + 1) → Ω) i) • e i =
        ∑ i, γ (a i) • e' i + (1 : Ω) • e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, h_arg_10577]
    rw [sum_snoc_smul, h4, one_smul] at h2
    have h5 := hei_109 b (fun i => γ (a i)) 1
    rw [map_one, mul_one, one_smul] at h5
    rw [← ha', h2]
    exact h5
  have h_loc_4261 : ∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses N b b' → β b = β b' := fun b b' hs =>
    le_antisymm (h_loc_1360 b b' hs) (h_loc_1360 b' b fun a ha => (hs a ha).symm)
  have h_le_1699 : ∀ b, β b ≤ 1 := by
    intro b
    have h := hei_109 b 0 1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, map_one,
      mul_one] at h
    exact h.trans (h1 b _)
  have h_le_7947 : ∀ b, 0 ≤ eta_100 (β b) := fun b => by
    rw [← multiplier_one]
    exact fin_104 (h_lt_1188 b) (h_le_1699 b)
  have hκ : ∀ b, eta_100 (β b) = eta_100 (compact_chart_density_gluing Ω (ν b) e) - eta_100 (compact_chart_density_gluing Ω (ν b) e') := by
    intro b
    rw [hvol b, val_131 (h_lt_791 b).ne' (h_lt_1188 b).ne']
    ring
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  have ha' : is_bounded_subspace ν (Submodule.span Ω (Set.range e')) := hS L Ω t hb V V V ν _ _ ha hle
  have lie_bracket_eq_zero_of_ne : LinearIndependent Ω e' := he.comp Fin.castSucc (Fin.castSucc_injective n)
  have hBe := hB L Ω t hb V V V ν (n + 1) e ha he
  have h_loc_12466 := hB L Ω t hb V V V ν n e' ha' lie_bracket_eq_zero_of_ne
  have h_loc_14836 : Isn_100 fun b => eta_100 (β b) := by
    rw [funext hκ]
    exact Isn_100.map₂ hM.both (fun x y => x - y) (by simp) hBe.1 h_loc_12466.1
  have h_loc_21451 : mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (β b)) =
      weighted_subspace_height ν (Submodule.span Ω (Set.range e)) - weighted_subspace_height ν (Submodule.span Ω (Set.range e')) := by
    rw [funext hκ, hBe.2.1, h_loc_12466.2.1]
    exact hM.valuation_extension_condition_77.fg_adjoin_and_is_transcendence_basis hM.both hBe.1 h_loc_12466.1
  set transform_root_certificate := Function.surjInv hsurj with h_arg_10044
  have h_le_4639 : ∀ P, π (transform_root_certificate P) = P := Function.surjInv_eq hsurj
  set h_loc_18120 : Place_1 L N.1 → ℝ := fun P => eta_100 (β (transform_root_certificate P)) / (transform_root_certificate P).exists_adjoin_coeffs_of_valuation_cover N with h_arg_7258
  have hfin : (Function.support h_loc_18120).Finite := by
    obtain ⟨-, dependent_of_height_axioms⟩ := h_loc_14836
    obtain ⟨s, hs⟩ := hM.finite N _ dependent_of_height_axioms
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    have eva_108 : eta_100 (β (transform_root_certificate P)) ≠ 0 := fun h0 => hP (by simp [h_arg_7258, h0])
    rcases hs (transform_root_certificate P) with h0 | ⟨b', hb', qua_113⟩
    · exact absurd h0 eva_108
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨b', hb', ((h_loc_19963 _ _).2 qua_113).symm.trans (h_le_4639 P)⟩
  set ψ : Place_1 L N.1 →₀ ℝ := Finsupp.ofSupportFinite h_loc_18120 hfin with h_loc_18013
  have hψ : ∀ P, ψ P = eta_100 (β (transform_root_certificate P)) / (transform_root_certificate P).exists_adjoin_coeffs_of_valuation_cover N := fun P => rfl
  have hu : ∀ b : AbsoluteValueExtensionPoint L t, 0 < b.exists_adjoin_coeffs_of_valuation_cover N := fun b => (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
  have h_le_1952 : ∀ P, 0 ≤ ψ P := fun P => by
    rw [hψ]
    exact div_nonneg (h_le_7947 _) (hu _).le
  have hlo_133 : ∀ b, eta_100 (β b) = ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    intro b
    have hs' : AbsoluteValueExtensionPoint.SamePowerClasses N (transform_root_certificate (π b)) b := (h_loc_19963 _ _).1 (h_le_4639 (π b))
    rw [hψ, h_loc_4261 _ _ hs', coordinate_dichotomy_eq hs', div_mul_cancel₀ _ (hu b).ne']
  have h_loc_12943 : ψ.sum (fun _ x => x) = finrank L⟮t⟯ N.1 *
      (weighted_subspace_height ν (Submodule.span Ω (Set.range e)) - weighted_subspace_height ν (Submodule.span Ω (Set.range e'))) := by
    have h := (hsum ψ).2
    have hf : (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) = fun b => eta_100 (β b) := funext fun b => (hlo_133 b).symm
    have := N.2
    have hF : (0 : ℝ) < finrank L⟮t⟯ N.1 := by exact_mod_cast Module.finrank_pos
    rw [hf, h_loc_21451] at h
    rw [h]
    field_simp
  set D : CartierDivisor L N.1 := Finsupp.mapRange (fun x : ℝ => ⌊x⌋) Int.floor_zero ψ with h_arg_1973
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    rw [h_arg_1973, Finsupp.sum_mapRange_index (fun _ => rfl)]
    exact Finset.sum_nonneg fun P _ => Int.floor_nonneg.mpr (h_le_1952 P)
  · unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    rw [h_arg_1973, Finsupp.sum_mapRange_index (fun _ => rfl), ← h_loc_12943]
    unfold Finsupp.sum
    push_cast
    exact Finset.sum_le_sum fun P _ => Int.floor_le _
  · rintro x ⟨y, hy⟩
    rw [hC.algebraic_extension_condition_1 L N.1 D x]
    intro P
    simp only [h_arg_1973, Finsupp.mapRange_apply]
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hxb : 0 < (transform_root_certificate P).1 (x : Ω) := (Valuation.pos_iff _).mpr (by simpa using hx)
    have hlb := (hei_109 (transform_root_certificate P) y x).trans (hy (transform_root_certificate P))
    have h0 : 0 ≤ eta_100 (β (transform_root_certificate P)) + eta_100 ((transform_root_certificate P).1 (x : Ω)) := by
      rw [← val_131 (h_lt_1188 _).ne' hxb.ne', ← multiplier_one]
      exact fin_104 (mul_pos (h_lt_1188 _) hxb) hlb
    have ho := h_loc_11950 (transform_root_certificate P) x
    rw [h_le_4639 P] at ho
    rw [ho] at h0
    rw [neg_le, Int.le_floor]
    push_cast
    rw [hψ, le_div_iff₀ (hu _)]
    linarith

end w_arith.IntermediateFieldIndependence_2.WeightedLinearIndependence
