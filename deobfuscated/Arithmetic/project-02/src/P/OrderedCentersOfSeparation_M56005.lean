import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialMapContinuity

open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace Complex

open Classical in
private def complex_root_count {d : ℕ} (c : Fin d → ℂ) (a : ℂ) : ℕ :=
  ((Finset.univ.filter fun k => (c k).re < a.re).image c).card

private lemma monotone_of_re_le {d : ℕ} (c : Fin d → ℂ) {a b : ℂ} (h : a.re ≤ b.re) :
    complex_root_count c a ≤ complex_root_count c b := by
  classical
  unfold complex_root_count
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

private lemma strict_bound_of_re_lt {d : ℕ} (c : Fin d → ℂ) (k : Fin d) {b : ℂ} (h : (c k).re < b.re) :
    complex_root_count c (c k) < complex_root_count c b := by
  classical
  unfold complex_root_count
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c k, Finset.mem_image.mpr ⟨k, by simp [h], rfl⟩, ?_⟩
    intro hk
    obtain ⟨k', hk', he⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    rw [he] at hk'
    exact lt_irrefl _ hk'
  · apply Finset.image_subset_image
    intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact lt_trans hk' h

private lemma real_part_bounds_of_distance (w c : ℂ) : c.re - ‖w - c‖ ≤ w.re ∧ w.re ≤ c.re + ‖w - c‖ := by
  have h := Complex.abs_re_le_norm (w - c)
  rw [Complex.sub_re] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private lemma coordinate_re_monotone {d : ℕ} (R : OrderedRootData d) (b : Isn_100 d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re := by
  have h' := (R.sorted b).monotone h
  rcases Prod.Lex.toLex_le_toLex.mp h' with h'' | ⟨h'', -⟩
  exacts [h''.le, h''.le]

theorem ordered_centers_of_separation (hB : rotating_roots_preserve_coloring) {d : ℕ} (R : OrderedRootData d) (x : ℝ → Isn_100 d)
    (z c : Fin d → ℂ) (m : ℕ) (g : MulAut (Order.DirectionalValuationData d)) (hx : Continuous x) (hz : Function.Injective z)
    (hsep : ∀ i j, c i ≠ c j → (c i).re + ‖z i - c i‖ < (c j).re - ‖z j - c j‖ ∨
      (c j).re + ‖z j - c j‖ < (c i).re - ‖z i - c i‖)
    (h_loc_6906 : ∀ θ : ℝ, monic_of_monic_specializations (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (z i - c i))))
    (hg : DifferentiablePointGerm R.K x g) : ∃ col : Fin d → ℕ, Monotone col ∧ preserves_valuation_coloring col m g ∧
      ∀ p q i j, R.y (x 0) p = z i → R.y (x 0) q = z j → (col p = col q ↔ c i = c j) := by
  classical
  have h0 : monic_of_monic_specializations (x 0).1 = ∏ i, (X - C (z i)) := by
    rw [h_loc_6906 0]
    simp
  have hmem : ∀ p, ∃ i, z i = R.y (x 0) p := by
    intro p
    have exi_115 : (monic_of_monic_specializations (x 0).1).eval (R.y (x 0) p) = 0 := by
      rw [R.prod (x 0), Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
    rw [h0, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at exi_115
    obtain ⟨i, -, hi⟩ := exi_115
    refine ⟨i, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm
  choose σ hσ using hmem
  have h_inj_80 : Function.Injective σ := by
    intro p q h
    apply (R.sorted (x 0)).injective
    show toLex ((R.y (x 0) p).re, (R.y (x 0) p).im) = toLex ((R.y (x 0) q).re, (R.y (x 0) q).im)
    rw [← hσ p, ← hσ q, h]
  have h_bij_4 : Function.Bijective σ := Finite.injective_iff_bijective.mp h_inj_80
  have hstrict : ∀ i j, c i ≠ c j → (c i).re < (c j).re ∨ (c j).re < (c i).re := by
    intro i j hij
    rcases hsep i j hij with h | h
    · left; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
    · right; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
  have h_loc_11022 : ∀ p q, complex_root_count c (c (σ p)) = complex_root_count c (c (σ q)) → c (σ p) = c (σ q) := by
    intro p q h
    by_contra eva_108
    rcases hstrict _ _ eva_108 with hl | hl
    · exact (strict_bound_of_re_lt c _ hl).ne h
    · exact (strict_bound_of_re_lt c _ hl).ne' h
  have hmono : Monotone fun p => complex_root_count c (c (σ p)) := by
    intro p q hpq
    apply monotone_of_re_le
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have eva_108 : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have h_loc_15048 := coordinate_re_monotone R (x 0) hpq
    rw [← hσ p, ← hσ q] at h_loc_15048
    have bp := real_part_bounds_of_distance (z (σ p)) (c (σ p))
    have normalized_inverse_data_of_eval := real_part_bounds_of_distance (z (σ q)) (c (σ q))
    rcases hsep _ _ eva_108 with h | h
    · linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
    · linarith
  have h_lt_367 : ∀ p q, complex_root_count c (c (σ p)) < complex_root_count c (c (σ q)) →
      (c (σ p)).re + ‖R.y (x 0) p - c (σ p)‖ < (c (σ q)).re - ‖R.y (x 0) q - c (σ q)‖ := by
    intro p q hpq
    have eva_108 : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    rw [← hσ p, ← hσ q]
    rcases hsep _ _ eva_108 with h | h
    · exact h
    · exfalso
      have twisted_real_part_cosine_bound : (c (σ q)).re < (c (σ p)).re := by
        linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
      exact absurd (strict_bound_of_re_lt c _ twisted_real_part_cosine_bound) (not_lt.mpr hpq.le)
  have height_bound_prod : ∀ θ : ℝ, monic_of_monic_specializations (x θ).1 =
      ∏ p, (X - C (c (σ p) + exp (m * θ * I) * (R.y (x 0) p - c (σ p)))) := by
    intro θ
    rw [h_loc_6906 θ]
    exact (Fintype.prod_bijective σ h_bij_4 _ _ (fun p => by rw [← hσ p])).symm
  refine ⟨fun p => complex_root_count c (c (σ p)), hmono,
    hB d R x (fun p => complex_root_count c (c (σ p))) (fun p => c (σ p)) m g hx hmono h_loc_11022 h_lt_367 height_bound_prod hg, ?_⟩
  intro p q i j hp hq
  have hi : i = σ p := hz (hp.symm.trans (hσ p).symm)
  have hj : j = σ q := hz (hq.symm.trans (hσ q).symm)
  subst hi hj
  exact ⟨h_loc_11022 p q, fun h => by simp only [h]⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialMapContinuity
