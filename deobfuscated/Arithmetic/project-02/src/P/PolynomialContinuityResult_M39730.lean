import P.ModelLiftingPrinciples_M96740
import P.ColorOfReMemInterval_M53359
import P.EqOfMemSuccessiveIntervals_M23776
import P.ExistsLocalContinuousBranch_M32978
import P.ExistsFinEnumerationOfCard_M51793

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open _root_.w_arith.PolynomialLinearAlgebra_1.Order FiniteGroupBounds Complex

theorem polynomial_continuity_result : normalization_condition_2 := by
  intro group_bound_data analytic_continuity_eq_1 complex_real_eq polynomial_continuity_spec polynomial_continuity_6 continuous_polynomial_law generated_cotangent_of_homogeneous_system k d Q u L a β t b hu h_loc_11894 ht
    hframe h_exists_106
  have hk : 0 < k := Q.pos
  have h_mem_2384 : (β t).re ∈ Ioo (a t) (a (t + 1)) := h_loc_11894.2.1 t ht
  have h_loc_12924 : ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ≠ β t →
      ((u 0).F T).Separable ∧ (monic_of_monic_specializations (u 0).2).eval T ≠ 0 := by
    intro T hT h_loc_17789
    by_contra h_loc_9509
    have exists_linear_derivation_matrix : ¬((u 0).F T).Separable ∨ (monic_of_monic_specializations (u 0).2).IsRoot T := by
      by_cases hs : ((u 0).F T).Separable
      · exact Or.inr (by simpa [IsRoot] using fun h => h_loc_9509 ⟨hs, h⟩)
      · exact Or.inl hs
    obtain ⟨t', ht', rfl⟩ := h_loc_11894.2.2 T exists_linear_derivation_matrix
    have h1 := h_loc_11894.2.1 t' ht'
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have : a (t' + 1) ≤ a t := h_loc_11894.1.monotone (by omega)
      linarith [h1.2, hT.1]
    · exact h_loc_17789 (heq ▸ rfl)
    · have : a (t + 1) ≤ a t' := h_loc_11894.1.monotone (by omega)
      linarith [h1.1, hT.2]
  set ρ₀ := min ((β t).re - a t) (a (t + 1) - (β t).re) with h_arg_5771
  have h_le_1312 : 0 < ρ₀ := lt_min (by linarith [h_mem_2384.1]) (by linarith [h_mem_2384.2])
  have hiso : ∀ T ∈ closedBall (β t) ρ₀, T ≠ β t → ((u 0).F T).Separable ∧ (monic_of_monic_specializations (u 0).2).eval T ≠ 0 := by
    intro T hT h_loc_17789
    refine h_loc_12924 T ?_ h_loc_17789
    have twisted_real_part_cosine_bound : |T.re - (β t).re| ≤ ρ₀ := by
      have := Complex.abs_re_le_norm (T - β t)
      rw [mem_closedBall, dist_eq_norm] at hT
      simpa using this.trans hT
    rw [abs_le] at twisted_real_part_cosine_bound
    constructor <;> linarith [min_le_left ((β t).re - a t) (a (t + 1) - (β t).re),
      min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]
  set O : Set ℂ := {T | T.re ∈ Ioo (a t) (a (t + 1))} with h_arg_12537
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, C, hC, -, hbound⟩ :=
    admissible_weierstrass_coefficients.lifted_basis_isolation_estimate complex_real_eq generated_cotangent_of_homogeneous_system u (β t) b hk hu hframe ρ₀ h_le_1312 hiso O hO h_mem_2384
  set h' : ℝ := (β t).im + 1 with h_arg_5729
  have hh' : (β t).im < h' := by linarith
  have hroots := PolynomialContinuity_2.eventually_im_lt_of_analytic_family analytic_continuity_eq_1 Q u L a β t hu h_loc_11894 h' hh'
  have hA : a t ≤ a (t + 1) := h_loc_11894.1.monotone (Nat.le_succ t)
  have hadm : SmallRangeSequence (u 0) (a t) (a (t + 1)) h' := by
    refine ⟨hA, fun y => ⟨(h_loc_12924 _ ⟨le_rfl, hA⟩ ?_).1, (h_loc_12924 _ ⟨hA, le_rfl⟩ ?_).1⟩, fun x hx =>
      (h_loc_12924 _ hx ?_).1⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith [h_mem_2384.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [h_mem_2384.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith
  have h_loc_4251 := hu.eventually (polynomial_continuity_spec k (d + 2) Q.S (u 0) (a t) (a (t + 1)) h' hk hadm).2.2
  obtain ⟨χ, -, -, hfr⟩ := hframe
  have h_loc_13942 := hfr.self_of_nhds
  have hb₀ : ∀ z ∈ (u 0).has_100 univ, ContinuousAt (fun z => b (0, z)) z := fun z hz =>
    (h_loc_13942.1 z hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨1 / C, by positivity, ?_⟩
  refine ContinuousPolynomialEval.separable_strip_estimate complex_real_eq polynomial_continuity_6 Q.S (u 0) (a t) (a (t + 1)) (β t) (fun z => b (0, z)) hk
    h_mem_2384 (fun T hT h_loc_17789 => (h_loc_12924 T hT h_loc_17789).1) hb₀ h' hh' (1 / C) ρ hρ ?_
  intro x y hx hxB hxy j j' hnot
  have h_loc_20686 : ∀ y', EquivariantDomainMap (u 0) x y' := fun y' => (h_loc_12924 ⟨x, y'⟩ (Ioo_subset_Icc_self hx)
    (fun h => hxB (by rw [← h]))).1
  obtain ⟨-, hcont, h_loc_19040⟩ := Q.S.line (u 0) x y h_loc_20686
  have h_mem_1760 : Tendsto (fun s => (u s, x)) (𝓝 0) (𝓝 (u 0, x)) := hu.prodMk_nhds tendsto_const_nhds
  have h_loc_12347 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y', EquivariantDomainMap (u s) x y' := h_mem_1760.eventually h_loc_19040
  have hY : ∀ i, Tendsto (fun s => Q.S.Y i (u s, x, y)) (𝓝 0) (𝓝 (Q.S.Y i (u 0, x, y))) := fun i =>
    (hcont i).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have h_loc_12384 : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (u 0, x, y)) ∈ (u 0).has_100 univ := by
    intro i
    have hi := (Q.S.line (u 0) x y h_loc_20686).1.mapsTo (mem_univ i)
    rw [mem_rootSet] at hi
    exact ⟨mem_univ _, h_loc_20686 y, by simpa [IsRoot, aeval_def] using hi.2⟩
  have hlim : Tendsto (fun s => C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) - b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖)
      (𝓝 0) (𝓝 (C * ‖b (0, (⟨x, y⟩, Q.S.Y j' (u 0, x, y))) - b (0, (⟨x, y⟩, Q.S.Y j (u 0, x, y)))‖)) := by
    have hb : ∀ i, Tendsto (fun s => b (s, (⟨x, y⟩, Q.S.Y i (u s, x, y)))) (𝓝 0)
        (𝓝 (b (0, (⟨x, y⟩, Q.S.Y i (u 0, x, y))))) := fun i =>
      (h_loc_13942.1 _ (h_loc_12384 i)).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY i)))
    exact ((hb j').sub (hb j)).norm.const_mul C
  have h_exists_170 : ∃ᶠ s in 𝓝 (0 : ℂ), C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) -
      b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖ ∈ Ici 1 := by
    refine (h_exists_106.and_eventually (hbound.and (hroots.and (h_loc_4251.and h_loc_12347)))).mono ?_
    rintro s ⟨⟨w, col, hw, hcol, h_mem_439⟩, noe_100, hat, ⟨h_loc_13090, hM⟩, hreg⟩
    rw [← hw] at noe_100 h_loc_13090 hM hreg ⊢
    obtain ⟨e, he₁, he₂⟩ := PolynomialSupport_5.ordered_column_relation group_bound_data continuous_polynomial_law Q w L a col t h' h_loc_11894.1 hcol h_mem_439
      (hat w col hw hcol) h_loc_13090 j
    have hmem : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (w.1, x, y)) ∈ w.1.has_100 (ball (β t) ρ) := by
      intro i
      have hi := (Q.S.line w.1 x y hreg).1.mapsTo (mem_univ i)
      rw [mem_rootSet] at hi
      exact ⟨hxy, hreg y, by simpa [IsRoot, aeval_def] using hi.2⟩
    have h_loc_24662 := he₂ x hx hreg y j
    have h_loc_5990 := he₂ x hx hreg y j'
    rw [hM] at h_loc_24662 h_loc_5990
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at h_loc_24662
    simp only [hnot, ite_false] at h_loc_5990
    have := noe_100 e w.2 he₁ _ (hmem j) _ (hmem j') rfl
    rw [h_loc_24662, h_loc_5990] at this
    simpa using this
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto h_exists_170 hlim
  rw [mem_Ici] at h1
  rw [div_le_iff₀ hC]
  linarith [h1]

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
