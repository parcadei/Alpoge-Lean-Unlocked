import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.admissible_weierstrass_coefficients
open Complex

variable {k d : ℕ}

private theorem exists_fin_enumeration_of_card {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) :
    ∃ Y : Fin k → ℂ, m = Multiset.map Y Finset.univ.val := by
  subst hm
  refine ⟨fun j => m.toList.get (j.cast (by simp)), ?_⟩
  rw [Fin.univ_val_map]
  conv_lhs => rw [← Multiset.coe_toList m]
  congr 1
  apply List.ext_get <;> simp

private theorem coefficient_bound_of_det_lower_bound {k : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = k) (g : ℂ → Fin k → ℂ)
    (f : Fin k → ℂ) (M D : ℝ) (hM : 1 ≤ M) (hD : 0 < D) (hg : ∀ Y ∈ m, ‖g Y‖ ≤ M)
    (he : ∀ Y ∈ m, ‖∑ a, f a * g Y a‖ ≤ 1)
    (dif_105 : D ≤ ‖(Matrix.of fun a a' => (m.map fun Y => g Y a * g Y a').sum).det‖) :
    ‖f‖ ≤ k.factorial * M ^ k / Real.sqrt D := by
  obtain ⟨Y, rfl⟩ := exists_fin_enumeration_of_card m hm
  set A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j a => g (Y j) a with hA
  have h_loc_3952 : (Matrix.of fun a a' => ((Multiset.map Y Finset.univ.val).map fun Y => g Y a * g Y a').sum) =
      A.transpose * A := by
    ext a a'
    simp [hA, Matrix.mul_apply, Finset.sum_eq_multiset_sum]
    rfl
  rw [h_loc_3952, Matrix.det_mul, Matrix.det_transpose, norm_mul] at dif_105
  have hsq : Real.sqrt D ≤ ‖A.det‖ := by
    rw [Real.sqrt_le_left]
    · nlinarith [norm_nonneg A.det]
    · exact norm_nonneg _
  have h_lt_824 : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  set e : Fin k → ℂ := A.mulVec f with lie_bracket_eq_zero_of_ne
  have h_loc_16502 : A.cramer e = A.det • f := by
    rw [Matrix.cramer_eq_adjugate_mulVec, lie_bracket_eq_zero_of_ne, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hentry : ∀ a i j, ‖A.updateCol a e i j‖ ≤ M := by
    intro a i j
    rw [Matrix.updateCol_apply]
    split_ifs
    · have := he (Y i) (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _)))
      simp only [lie_bracket_eq_zero_of_ne, Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
      calc _ = ‖∑ a, f a * g (Y i) a‖ := by rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        _ ≤ 1 := this
        _ ≤ M := hM
    · exact (norm_le_pi_norm (g (Y i)) j).trans (hg _ (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  have hdl : ‖(A.updateCol a e).det‖ ≤ k.factorial * M ^ k := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := A.updateCol a e) (x := M)
      (by intro i j; simpa using hentry a i j)
    simpa [NormedField.toAbsoluteValue_apply, nsmul_eq_mul] using this
  have period_pairing_add_left_1 : A.det * f a = (A.updateCol a e).det := by
    rw [← Matrix.cramer_apply, h_loc_16502]; simp
  rw [le_div_iff₀ h_lt_824]
  calc ‖f a‖ * Real.sqrt D ≤ ‖f a‖ * ‖A.det‖ := by gcongr
    _ = ‖(A.updateCol a e).det‖ := by rw [← period_pairing_add_left_1, norm_mul, mul_comm]
    _ ≤ _ := hdl

private theorem eventually_bounded_on_separable_roots (complex_real_eq : IndexedResidueComparison) (hk : 0 < k) (u : ℂ → GaloisEquivariantPlaneData k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (T₀ : ℂ) (hsep : ((u 0).F T₀).Separable)
    (hb : ∀ Y, ((u 0).F T₀).IsRoot Y → ContinuousAt b (0, T₀, Y)) :
    ∃ M, ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ Y, ((u z.1).F z.2).IsRoot Y → ‖b (z.1, z.2, Y)‖ ≤ M := by
  obtain ⟨hcov, -, -⟩ := complex_real_eq k d hk
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := hcov (u 0, T₀) hsep
  classical
  let G : _ → GaloisEquivariantPlaneData k d × ℂ → ℂ := fun i y => if h : y ∈ U then (H.symm (⟨y, h⟩, i)).1.1.2 else 0
  have h_loc_14936 : ∀ y (hy : y ∈ U) Y, (y.1.F y.2).IsRoot Y → ∃ i, G i y = Y := by
    intro y hy Y hY
    let z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨(y, Y), hY⟩
    have hz : z ∈ (fun z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U := hy
    refine ⟨(H ⟨z, hz⟩).2, ?_⟩
    have hq : ((⟨y, hy⟩ : U), (H ⟨z, hz⟩).2) = H ⟨z, hz⟩ := Prod.ext (Subtype.ext (by rw [hH])) rfl
    simp only [G, hq, Homeomorph.symm_apply_apply, z]
    simp [hy]
  have h_cont_110 : ∀ i, ContinuousAt (G i) (u 0, T₀) := by
    intro i
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hxU)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun y : U => (H.symm (y, i)).1.1.2 by fun_prop).congr ?_
    intro y
    simp [G, y.2]
  have h_ne_zero_1114 : ∀ i, ((u 0).F T₀).IsRoot (G i (u 0, T₀)) := by
    intro i
    have h1 := (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.2
    have h2 : (H.symm (⟨(u 0, T₀), hxU⟩, i)).1.1.1 = (u 0, T₀) := by
      have := hH (H.symm (⟨(u 0, T₀), hxU⟩, i))
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm
    simp only [G, hxU, ↓reduceDIte]
    rw [h2] at h1
    exact h1
  have hfin : Finite ((fun z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u 0, T₀)}) := by
    have eva_108 : (u 0).F T₀ ≠ 0 := hsep.ne_zero
    have hrf : Set.Finite {Y | ((u 0).F T₀).IsRoot Y} := Polynomial.finite_setOfPred_isRoot eva_108
    have := hrf.to_subtype
    refine Finite.of_injective (β := {Y | ((u 0).F T₀).IsRoot Y})
      (fun i => ⟨i.1.1.2, by
        have h := i.1.2
        have he : i.1.1.1 = (u 0, T₀) := i.2
        rw [he] at h; exact h⟩) ?_
    intro i j hij
    have hi : i.1.1.1 = (u 0, T₀) := i.2
    have hj : j.1.1.1 = (u 0, T₀) := j.2
    have h2 : i.1.1.2 = j.1.1.2 := congrArg Subtype.val hij
    exact Subtype.ext (Subtype.ext (Prod.ext (hi.trans hj.symm) h2))
  have := Fintype.ofFinite ((fun z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹'
    {(u 0, T₀)})
  refine ⟨∑ i, (‖b (0, T₀, G i (u 0, T₀))‖ + 1), ?_⟩
  have h_mem_1760 : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
    (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
  have h_loc_23198 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), (u z.1, z.2) ∈ U := h_mem_1760.preimage_mem_nhds (hU.mem_nhds hxU)
  have szp_100 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ∀ i, ‖b (z.1, z.2, G i (u z.1, z.2))‖ < ‖b (0, T₀, G i (u 0, T₀))‖ + 1 := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun z : ℂ × ℂ => b (z.1, z.2, G i (u z.1, z.2))) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => (z.1, z.2, G i (u z.1, z.2))) (0, T₀) :=
        continuousAt_fst.prodMk (continuousAt_snd.prodMk (ContinuousAt.comp (g := G i) (f := fun z : ℂ × ℂ => (u z.1, z.2)) (h_cont_110 i) h_mem_1760))
      exact ContinuousAt.comp (g := b) (hb _ (h_ne_zero_1114 i)) h1
    exact hc.norm.eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [h_loc_23198, szp_100] with z hz hz' Y hY
  obtain ⟨i, rfl⟩ := h_loc_14936 _ hz Y hY
  refine (hz' i).le.trans ?_
  exact Finset.single_le_sum (f := fun i => ‖b (0, T₀, G i (u 0, T₀))‖ + 1)
    (fun j _ => by positivity) (Finset.mem_univ i)

private theorem continuous_monic_eval : Continuous fun p : (Fin d → ℂ) × ℂ => (monic_of_monic_specializations p.1).eval p.2 := by
  simp only [monic_of_monic_specializations, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  fun_prop

private theorem uniform_bound_on_compact_root_family (complex_real_eq : IndexedResidueComparison) (hk : 0 < k) (u : ℂ → GaloisEquivariantPlaneData k d) (hu : ContinuousAt u 0)
    (b : ℂ × ℂ × ℂ → Fin k → ℂ) (K : Set ℂ) (hK : IsCompact K)
    (h_loc_19512 : ∀ T ∈ K, ((u 0).F T).Separable ∧ (monic_of_monic_specializations (u 0).2).eval T ≠ 0)
    (hb : ∀ z ∈ (u 0).has_100 univ, ContinuousAt b (0, z)) :
    ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ K, ((u s).F T).Separable ∧
      m ≤ ‖(monic_of_monic_specializations (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M, ∃ m > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ), ∀ T ∈ S,
      ((u s).F T).Separable ∧ m ≤ ‖(monic_of_monic_specializations (u s).2).eval T‖ ∧ ∀ Y, ((u s).F T).IsRoot Y → ‖b (s, T, Y)‖ ≤ M)
    ⟨0, 1, one_pos, Filter.Eventually.of_forall fun _ T hT => absurd hT (Set.notMem_empty T)⟩ ?_ ?_ ?_
  · rintro S S' h_loc_12597 ⟨M, m, hm, h⟩
    exact ⟨M, m, hm, h.mono fun s hs T hT => hs T (h_loc_12597 hT)⟩
  · rintro S S' ⟨M, m, hm, h⟩ ⟨M', m', hm', h'⟩
    refine ⟨max M M', min m m', lt_min hm hm', ?_⟩
    filter_upwards [h, h'] with s hs hs' T hT
    rcases hT with hT | hT
    · obtain ⟨h1, h2, h3⟩ := hs T hT
      exact ⟨h1, (min_le_left _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := hs' T hT
      exact ⟨h1, (min_le_right _ _).trans h2, fun Y hY => (h3 Y hY).trans (le_max_right _ _)⟩
  · intro T₀ hT₀
    obtain ⟨h_loc_20619, h_ne_188⟩ := h_loc_19512 T₀ hT₀
    obtain ⟨M, hM⟩ := eventually_bounded_on_separable_roots complex_real_eq hk u hu b T₀ h_loc_20619 fun Y hY => hb (T₀, Y) ⟨trivial, h_loc_20619, hY⟩
    have h_mem_1760 : ContinuousAt (fun z : ℂ × ℂ => (u z.1, z.2)) (0, T₀) :=
      (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst).prodMk continuousAt_snd
    have h_loc_22869 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ((u z.1).F z.2).Separable :=
      h_mem_1760.preimage_mem_nhds ((complex_real_eq k d hk).2.1.mem_nhds h_loc_20619)
    have h_monic_17 : ContinuousAt (fun z : ℂ × ℂ => (monic_of_monic_specializations (u z.1).2).eval z.2) (0, T₀) := by
      have h1 : ContinuousAt (fun z : ℂ × ℂ => ((u z.1).2, z.2)) (0, T₀) :=
        (continuousAt_snd.comp (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℂ), T₀)) hu continuousAt_fst)).prodMk
          continuousAt_snd
      exact ContinuousAt.comp (g := fun p : (Fin d → ℂ) × ℂ => (monic_of_monic_specializations p.1).eval p.2)
        continuous_monic_eval.continuousAt h1
    have hpos : 0 < ‖(monic_of_monic_specializations (u 0).2).eval T₀‖ / 2 := by positivity
    have h_loc_20552 : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, T₀), ‖(monic_of_monic_specializations (u 0).2).eval T₀‖ / 2 < ‖(monic_of_monic_specializations (u z.1).2).eval z.2‖ :=
      h_monic_17.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr h_ne_188]))
    have szp_100 := (hM.and (h_loc_22869.and h_loc_20552))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at szp_100
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := szp_100
    refine ⟨{T | pb T}, mem_nhdsWithin_of_mem_nhds hpb, M, _, hpos, ?_⟩
    filter_upwards [hpa] with s hs T hT
    obtain ⟨h1, h2, h3⟩ := hp hs hT
    exact ⟨h2, h3.le, h1⟩

private theorem card_specialized_roots (complex_real_eq : IndexedResidueComparison) (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (T : ℂ) :
    Multiset.card (u.F T).roots = k := by
  have h := ((complex_real_eq k d hk).2.2 u).1 T
  exact IsAlgClosed.card_roots_eq_natDegree.trans h.2

theorem lifted_basis_isolation_estimate (complex_real_eq : IndexedResidueComparison) (generated_cotangent_of_homogeneous_system : analytic_regularity_hypothesis_2) (u : ℂ → GaloisEquivariantPlaneData k d)
    (B : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) (hk : 0 < k) (hu : ContinuousAt u 0) (hframe : GaloisEquivariantPlaneData.IntegralDifferentialBasis u B b)
    (ρ₀ : ℝ) (h_le_1312 : 0 < ρ₀)
    (hiso : ∀ T ∈ closedBall B ρ₀, T ≠ B → ((u 0).F T).Separable ∧ (monic_of_monic_specializations (u 0).2).eval T ≠ 0)
    (O : Set ℂ) (hO : IsOpen O) (h_loc_21923 : B ∈ O) :
    ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ball B ρ ⊆ O ∧ ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e : ℂ × ℂ → ℂ, (u s).Num_100 →
      (∀ z ∈ (u s).has_100 O, ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[(u s).has_100 univ] z, e z' = e z) →
      ∀ z ∈ (u s).has_100 (ball B ρ), ∀ z' ∈ (u s).has_100 (ball B ρ), z'.1 = z.1 →
        ‖e z' - e z‖ ≤ C * ‖b (s, z') - b (s, z)‖ := by
  obtain ⟨χ, h_loc_7550, h_le_4882, exi_115⟩ := hframe
  set c₀ := ‖χ (0, B)‖ / 2 with hc₀
  have h_lt_923 : 0 < c₀ := by have := norm_pos_iff.mpr h_le_4882; positivity
  have h_diff_32 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, B), c₀ < ‖χ p‖ :=
    h_loc_7550.norm.eventually (Ioi_mem_nhds (by linarith [norm_pos_iff.mpr h_le_4882]))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_diff_32
  obtain ⟨pa, hpa, pb, hpb, h_loc_447⟩ := h_diff_32
  obtain ⟨ε, hε, h_le_5051⟩ := Metric.mem_nhds_iff.mp hpb
  obtain ⟨ε', hε', h_arg_12534⟩ := Metric.isOpen_iff.mp hO B h_loc_21923
  set r := min (min ε ε') (min ρ₀ 1) with hr
  have h_loc_24420 : 0 < r := lt_min (lt_min hε hε') (lt_min h_le_1312 one_pos)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h_le_4262 : r ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have h_le_3167 : r ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := r / 4 with hρ
  have h_lt_112 : 0 < ρ := by positivity
  have h_subset_146 : ball B (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans h_arg_12534
  have hb₀ : ∀ z ∈ (u 0).has_100 univ, ContinuousAt b (0, z) := fun z hz => (exi_115.self_of_nhds.1 z hz).continuousAt
  have h_ne_zero_412 : ∀ T ∈ sphere B ρ, ((u 0).F T).Separable ∧ (monic_of_monic_specializations (u 0).2).eval T ≠ 0 := by
    intro T hT
    refine hiso T (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hT) ?_
    rintro rfl
    simp at hT
    exact h_lt_112.ne hT
  obtain ⟨M, m, hm, hK⟩ := uniform_bound_on_compact_root_family complex_real_eq hk u hu b _ (isCompact_sphere B ρ) h_ne_zero_412 hb₀
  set M₁ := max M 1
  set D := m * c₀ ^ 2
  have hD : 0 < D := by positivity
  set ChainMatrixConditions := (k.factorial : ℝ) * M₁ ^ k / Real.sqrt D
  have hCf : 0 ≤ ChainMatrixConditions := by positivity
  refine ⟨ρ, h_lt_112, k * ChainMatrixConditions + 1, by positivity, (ball_subset_ball (by linarith)).trans h_subset_146, ?_⟩
  filter_upwards [exi_115, hK, hpa] with s ⟨h_arg_12346, ⟨analytic_polynomial_bound_3, hMb⟩, dif_105⟩ h_loc_20819 hχs e hlo_168 he z hz z' hz' h_arg_8691
  have h_lt_811 : ∀ T ∈ ball B (r / 2), c₀ < ‖χ (s, T)‖ := fun T hT =>
    h_loc_447 hχs (h_le_5051 (ball_subset_ball (by linarith) hT))
  obtain ⟨f, hfd, hfe⟩ := generated_cotangent_of_homogeneous_system k d (u s) (ball B (r / 2)) (fun z => b (s, z)) e (c₀ ^ 2) (max analytic_polynomial_bound_3 1) hk
    isOpen_ball (by positivity) hlo_168
    (fun z hz => ⟨(h_arg_12346 z ⟨trivial, hz.2⟩).comp (analyticAt_const.prod analyticAt_id),
      (hMb z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩).trans (le_max_left _ _),
      (he z ⟨h_subset_146 hz.1, hz.2⟩).1.trans (le_max_right _ _), (he z ⟨h_subset_146 hz.1, hz.2⟩).2⟩)
    (fun T hT hsep => by
      rw [dif_105 T hsep, norm_mul, norm_pow, mul_comm]
      gcongr
      exact (h_lt_811 T hT).le)
  have pairing_sub_left : ∀ T ∈ sphere B ρ, ‖f T‖ ≤ ChainMatrixConditions := by
    intro T hT
    obtain ⟨h_le_5203, h_le_4108, h_loc_2699⟩ := h_loc_20819 T hT
    have hle_123 : T ∈ ball B (r / 2) := sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)) hT
    refine coefficient_bound_of_det_lower_bound ((u s).F T).roots (card_specialized_roots complex_real_eq hk (u s) T) (fun Y => b (s, T, Y)) (f T) M₁ D
      (le_max_right _ _) hD (fun Y hY => (h_loc_2699 Y (isRoot_of_mem_roots hY)).trans (le_max_left _ _)) ?_ ?_
    · intro Y hY
      have hY' : ((u s).F T).IsRoot Y := isRoot_of_mem_roots hY
      have hz : ((T, Y) : ℂ × ℂ) ∈ (u s).has_100 (ball B (r / 2)) := ⟨hle_123, h_le_5203, hY'⟩
      have h_mem_1253 : ((T, Y) : ℂ × ℂ) ∈ (u s).has_100 O := ⟨h_subset_146 hle_123, h_le_5203, hY'⟩
      have h1 := hfe (T, Y) hz
      have h2 := (he _ h_mem_1253).1
      rw [h1] at h2
      exact h2
    · have h3 := dif_105 T h_le_5203
      refine le_of_le_of_eq ?_ (congrArg norm h3).symm
      rw [norm_mul, norm_pow]
      exact mul_le_mul h_le_4108 (pow_le_pow_left₀ h_lt_923.le (h_lt_811 T hle_123).le 2) (by positivity) (norm_nonneg _)
  have hfb : ∀ T ∈ closedBall B ρ, ‖f T‖ ≤ ChainMatrixConditions := by
    intro T hT
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ?_ ?_ (by rwa [closure_ball B h_lt_112.ne'])
    · refine DifferentiableOn.diffContOnCl (hfd.mono ?_)
      rw [closure_ball B h_lt_112.ne']
      exact closedBall_subset_ball (by linarith)
    · rwa [frontier_ball B h_lt_112.ne']
  have h_loc_23941 := hfe z' ⟨ball_subset_ball (by linarith) hz'.1, hz'.2⟩
  have h_le_5623 := hfe z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  rw [h_loc_23941, h_le_5623, h_arg_8691, ← Finset.sum_sub_distrib]
  have hfz := hfb z.1 (ball_subset_closedBall hz.1)
  calc ‖∑ a, (f z.1 a * b (s, z') a - f z.1 a * b (s, z) a)‖
      ≤ ∑ a : Fin k, ChainMatrixConditions * ‖b (s, z') - b (s, z)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (f z.1) a).trans hfz)
          (norm_le_pi_norm (b (s, z') - b (s, z)) a) (norm_nonneg _) hCf
    _ = k * ChainMatrixConditions * ‖b (s, z') - b (s, z)‖ := by simp [mul_assoc]
    _ ≤ (k * ChainMatrixConditions + 1) * ‖b (s, z') - b (s, z)‖ := by gcongr; linarith

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.admissible_weierstrass_coefficients
