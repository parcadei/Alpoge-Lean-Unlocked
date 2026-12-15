import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr.AbsoluteValueIndependence_1

open Matrix

variable {k : Type} [Field k] {r : ℕ}

theorem bound_of_disjoint_prime_supports {ι : Type} {v : AbsoluteValue k ℝ} (wed_100 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun x => v x ≤ M) (fun a b ha hb => (wed_100 a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem valuation_det_le_mul_prod {v : AbsoluteValue k ℝ} (wed_100 : IsNonarchimedean v) (M : Matrix (Fin r) (Fin r) k)
    (w b : Fin r → ℝ) (hw : ∀ p, 0 ≤ w p) (hb : ∀ l, 0 ≤ b l)
    (h : ∀ p l, v (M p l) * w p ≤ b l) : v M.det * ∏ p, w p ≤ ∏ l, b l := by
  have hB : 0 ≤ ∏ l, b l := Finset.prod_nonneg fun l _ => hb l
  rcases (Finset.prod_nonneg fun p _ => hw p : 0 ≤ ∏ p, w p).eq_or_lt with hW | hW
  · rw [← hW, mul_zero]
    exact hB
  rw [← le_div_iff₀ hW, Matrix.det_apply]
  refine bound_of_disjoint_prime_supports wed_100 _ _ (div_nonneg hB hW.le) fun π _ => ?_
  rw [le_div_iff₀ hW]
  have hs : v (Equiv.Perm.sign π • ∏ i, M (π i) i) = v (∏ i, M (π i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1, Units.smul_def]
  rw [hs, map_prod, ← Equiv.prod_comp π w, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (hw _)) fun i _ => h _ _

omit [Field k] in
theorem update_col_submatrix {J : Type} [Zero k] (A : Matrix (Fin r) J k) (σ : Fin r → J) (i : Fin r) (j : J) :
    (A.submatrix id σ).updateCol i (fun l => A l j) = A.submatrix id (Function.update σ i j) := by
  ext l m
  by_cases h : m = i
  · subst h
    simp
  · simp [Matrix.updateCol_ne h, Function.update_of_ne h]

end w_arith.ValuedFieldExtensions_5.RingExpr.AbsoluteValueIndependence_1

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Matrix AbsoluteValueIndependence_1

theorem absolute_value_linear_independence_property : absolute_valuation_bound := by
  intro hR k J _ _ r v A ω wed_100 hω
  have h_loc_968 : ∀ j, 0 ≤ ω j := fun j => by
    obtain ⟨c, hc⟩ := hω j
    rw [hc]
    exact v.nonneg c
  obtain ⟨-, hle, h_arg_1330, hmax, -⟩ := (hR k J r A).2 v ω h_loc_968
  have h_ne_zero_8 : 0 ≤ top v A ω := Real.iSup_nonneg fun p => mul_nonneg (v.nonneg _) (h_loc_968 _)
  have h_le_5392 : ∀ i j, v (A i j) * ω j ≤ top v A ω := fun i j =>
    le_ciSup (f := fun p : Fin r × J => v (A p.1 p.2) * ω p.2) (Set.finite_range _).bddAbove (i, j)
  have h_loc_10331 : ∀ (a : Fin r → k) j, v (∑ i, a i * A i j) * ω j ≤ isi_100 v A ω a := fun a j =>
    le_ciSup (f := fun j => v (∑ i, a i * A i j) * ω j) (Set.finite_range _).bddAbove j
  have h_le_7139 : ∀ a, 0 ≤ isi_100 v A ω a := fun a =>
    Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (h_loc_968 _)
  have h_loc_11124 : ∀ (a : Fin r → k) i, v (a i) ≤ ⨆ i, v (a i) := fun a i =>
    le_ciSup (f := fun i => v (a i)) (Set.finite_range _).bddAbove i
  have hle_111 : ∀ a : Fin r → k, 0 ≤ ⨆ i, v (a i) := fun a => Real.iSup_nonneg fun i => v.nonneg _
  have h_le_1714 : 0 ≤ valuation_scale v A ω := zero_le_one.trans h_arg_1330
  have adj_101 : 0 ≤ max 1 (top v A ω) := zero_le_one.trans (le_max_left _ _)
  refine ⟨fun hpos a => ⟨?_, ?_⟩, fun H => ?_⟩
  ·
    obtain ⟨σ, hσ⟩ := hmax.resolve_right hpos.ne'
    refine Real.iSup_le (fun i => ?_) (mul_nonneg h_le_1714 (h_le_7139 a))
    set C := (A.submatrix id σ)ᵀ with hC
    have h_loc_16502 : (C.updateCol i (C *ᵥ a)).det = (A.submatrix id σ).det * a i := by
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul, hC, Matrix.det_transpose]
    have hb := valuation_det_le_mul_prod wed_100 (C.updateCol i (C *ᵥ a)) (fun p => ω (σ p))
      (Function.update (fun _ => max 1 (top v A ω)) i (isi_100 v A ω a)) (fun p => h_loc_968 _)
      (fun l => by
        by_cases h : l = i
        · subst h
          simpa using h_le_7139 a
        · rw [Function.update_of_ne h]
          exact adj_101)
      (fun p l => by
        by_cases h : l = i
        · subst h
          rw [Matrix.updateCol_self, Function.update_self]
          have hy : (C *ᵥ a) p = ∑ i, a i * A i (σ p) := by
            simp [hC, Matrix.mulVec, dotProduct, mul_comm]
          rw [hy]
          exact h_loc_10331 a (σ p)
        · rw [Matrix.updateCol_ne h, Function.update_of_ne h]
          exact (h_le_5392 l (σ p)).trans (le_max_right _ _))
    rw [h_loc_16502, map_mul, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const] at hb
    have h_loc_7910 : max 1 (top v A ω) ^ (Finset.univ \ {i}).card ≤ max 1 (top v A ω) ^ r :=
      pow_le_pow_right₀ (le_max_left _ _) ((Finset.card_le_univ _).trans (by simp))
    have key : v (a i) * valuation_constant v A ω ≤ isi_100 v A ω a * max 1 (top v A ω) ^ r := by
      rw [hσ]
      calc v (a i) * (v (A.submatrix id σ).det * ∏ j, ω (σ j))
          = v (A.submatrix id σ).det * v (a i) * ∏ j, ω (σ j) := by ring
        _ ≤ isi_100 v A ω a * max 1 (top v A ω) ^ (Finset.univ \ {i}).card := hb
        _ ≤ isi_100 v A ω a * max 1 (top v A ω) ^ r := mul_le_mul_of_nonneg_left h_loc_7910 (h_le_7139 a)
    rw [← le_div_iff₀ hpos] at key
    refine key.trans ?_
    rw [div_eq_mul_inv, show valuation_scale v A ω = max 1 (top v A ω) ^ r * max 1 (valuation_constant v A ω)⁻¹ from rfl]
    calc isi_100 v A ω a * max 1 (top v A ω) ^ r * (valuation_constant v A ω)⁻¹
        ≤ isi_100 v A ω a * max 1 (top v A ω) ^ r * max 1 (valuation_constant v A ω)⁻¹ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (h_le_7139 a) (pow_nonneg adj_101 _))
      _ = max 1 (top v A ω) ^ r * max 1 (valuation_constant v A ω)⁻¹ * isi_100 v A ω a := by ring
  ·
    have htd : top v A ω ≤ valuation_scale v A ω := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr
        rw [show top v A ω = 0 from Real.iSup_of_isEmpty _]
        exact h_le_1714
      · calc top v A ω ≤ max 1 (top v A ω) := le_max_right _ _
          _ ≤ max 1 (top v A ω) ^ r := le_self_pow₀ (le_max_left _ _) hr.ne'
          _ ≤ max 1 (top v A ω) ^ r * max 1 (valuation_constant v A ω)⁻¹ :=
            le_mul_of_one_le_right (pow_nonneg adj_101 _) (le_max_left _ _)
    refine Real.iSup_le (fun j => ?_) (mul_nonneg h_le_1714 (hle_111 a))
    obtain ⟨c, hc⟩ := hω j
    rw [hc, ← map_mul, Finset.sum_mul]
    refine bound_of_disjoint_prime_supports wed_100 _ _ (mul_nonneg h_le_1714 (hle_111 a)) fun i _ => ?_
    rw [mul_assoc, map_mul, map_mul, ← hc]
    calc v (a i) * (v (A i j) * ω j) ≤ (⨆ i, v (a i)) * top v A ω :=
          mul_le_mul (h_loc_11124 a i) (h_le_5392 i j) (mul_nonneg (v.nonneg _) (h_loc_968 j)) (hle_111 a)
      _ ≤ valuation_scale v A ω * ⨆ i, v (a i) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right htd (hle_111 a)
  ·
    have htop : top v A ω ≤ 1 := by
      refine Real.iSup_le (fun p => ?_) zero_le_one
      have h1 := h_loc_10331 (Pi.single p.1 1) p.2
      have hs : ∑ i, (Pi.single p.1 (1 : k) : Fin r → k) i * A i p.2 = A p.1 p.2 := by
        simp [Pi.single_apply]
      rw [hs, H] at h1
      refine h1.trans (Real.iSup_le (fun i => ?_) zero_le_one)
      by_cases h : i = p.1
      · subst h
        simp
      · simp [h]
    have h_le_4818 : valuation_constant v A ω ≤ 1 := by
      refine Real.iSup_le (fun σ => ?_) zero_le_one
      have h2 := valuation_det_le_mul_prod wed_100 (A.submatrix id σ)ᵀ (fun p => ω (σ p)) (fun _ => top v A ω)
        (fun p => h_loc_968 _) (fun _ => h_ne_zero_8) (fun p l => h_le_5392 l (σ p))
      rw [Matrix.det_transpose, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
      exact h2.trans (pow_le_one₀ h_ne_zero_8 htop)
    have hpos : 0 < valuation_constant v A ω := by
      classical
      let A' : Matrix (Fin r) {j // 0 < ω j} k := A.submatrix id Subtype.val
      have hli : LinearIndependent k A' := by
        refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
        have h0 : isi_100 v A ω g = 0 := by
          refine le_antisymm (Real.iSup_le (fun j => ?_) le_rfl) (h_le_7139 g)
          by_cases hj : 0 < ω j
          · have h2 := congrFun hg ⟨j, hj⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A', Matrix.submatrix_apply,
              id, Pi.zero_apply] at h2
            simp [h2]
          · simp [le_antisymm (not_lt.mp hj) (h_loc_968 j)]
        have h3 := h_loc_11124 g i
        rw [← H, h0] at h3
        exact v.nonpos_iff.mp h3
      have h4 := ((hR k {j // 0 < ω j} r A').2 v (fun j => ω j.1) fun j => h_loc_968 _).2.2.2.2 hli
        fun j => j.2
      refine h4.trans_le (Real.iSup_le (fun σ' => ?_) (Real.iSup_nonneg fun σ =>
        mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun j _ => h_loc_968 _)))
      exact le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
        (Set.finite_range _).bddAbove (fun p => (σ' p).1)
    have has_independent_restrictions : 1 ≤ valuation_constant v A ω := by
      obtain ⟨σ, hσ⟩ := hmax.resolve_right hpos.ne'
      set B := A.submatrix id σ with hB
      set W := ∏ p, ω (σ p) with h_loc_14994
      have h_ne_zero_699 : 0 ≤ W := Finset.prod_nonneg fun p _ => h_loc_968 _
      have hD : 0 < v B.det := by
        refine (v.nonneg _).lt_of_ne fun h => ?_
        rw [hσ, ← h, zero_mul] at hpos
        exact lt_irrefl _ hpos
      have hW : 0 < W := by
        refine h_ne_zero_699.lt_of_ne fun h => ?_
        rw [hσ, ← h, mul_zero] at hpos
        exact lt_irrefl _ hpos
      have height_bihomogeneous_le : ∀ l i, v (B⁻¹ l i) ≤ ω (σ l) := by
        intro l i
        set P := ∏ p ∈ Finset.univ.erase l, ω (σ p) with h_loc_20177
        have h_inj_58 : W = ω (σ l) * P := (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
        have hP : 0 < P := by
          rcases (show 0 ≤ P from Finset.prod_nonneg fun p _ => h_loc_968 _).eq_or_lt with h | h
          · rw [h_inj_58, ← h, mul_zero] at hW
            exact absurd hW (lt_irrefl _)
          · exact h
        have hn : isi_100 v A ω (fun i => B⁻¹ l i) ≤ ω (σ l) := by
          refine Real.iSup_le (fun j => ?_) (h_loc_968 _)
          have he : ∑ i, B⁻¹ l i * A i j = (B⁻¹ *ᵥ fun i => A i j) l := rfl
          rw [he, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
            Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, hB, update_col_submatrix,
            Ring.inverse_eq_inv, ← hB, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ hD]
          have hU := hle (Function.update σ l j)
          have height_bound_prod : ∏ p, ω (Function.update σ l j p) = ω j * P := by
            rw [show (fun p => ω (Function.update σ l j p)) =
                Function.update (fun p => ω (σ p)) l (ω j) from
                funext fun p => Function.apply_update (fun _ => ω) σ l j p,
              Finset.prod_update_of_mem (Finset.mem_univ l), Finset.sdiff_singleton_eq_erase]
          rw [height_bound_prod, hσ, h_inj_58] at hU
          refine le_of_mul_le_mul_right ?_ hP
          calc v (A.submatrix id (Function.update σ l j)).det * ω j * P
              = v (A.submatrix id (Function.update σ l j)).det * (ω j * P) := by ring
            _ ≤ v B.det * (ω (σ l) * P) := hU
            _ = v B.det * ω (σ l) * P := by ring
        exact (h_loc_11124 (fun i => B⁻¹ l i) i).trans ((H _).symm.le.trans hn)
      have h5 := valuation_det_le_mul_prod wed_100 (B⁻¹)ᵀ (fun _ => 1) (fun l => ω (σ l)) (fun _ => zero_le_one)
        (fun l => h_loc_968 _) (fun p l => by rw [mul_one]; exact height_bihomogeneous_le l p)
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_inv₀,
        Finset.prod_const_one, mul_one] at h5
      rw [hσ]
      exact (inv_mul_le_iff₀ hD).mp (by rw [mul_one]; exact h5)
    have hm : valuation_constant v A ω = 1 := le_antisymm h_le_4818 has_independent_restrictions
    refine ⟨hm, ?_⟩
    show max 1 (top v A ω) ^ r * max 1 (valuation_constant v A ω)⁻¹ = 1
    rw [hm, max_eq_left htop]
    simp

end w_arith.ValuedFieldExtensions_5.RingExpr
