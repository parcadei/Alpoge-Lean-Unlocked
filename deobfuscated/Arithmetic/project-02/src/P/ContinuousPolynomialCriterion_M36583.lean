import P.Curves_M28213

noncomputable section

open Set Filter Topology Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open BoxMeasureSpace

variable {k D : ℕ}

private lemma plane_eval_expansion (u : GaloisEquivariantPlaneData k D) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : PairedCoordinateIndices k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [GaloisEquivariantPlaneData.F, eval_finsetSum]

private lemma continuous_plane_eval_1 : Continuous fun w : GaloisEquivariantPlaneData k D × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [plane_eval_expansion]
  fun_prop

private lemma eventually_separable_on_strip (hp : IndexedResidueComparison) (hk : 0 < k) (u₀ : GaloisEquivariantPlaneData k D) (x δ : ℝ)
    (h : ∀ T : ℂ, |T.re - x| ≤ δ → (u₀.F T).Separable) :
    ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - x| ≤ δ → (u.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hp k D hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -⟩ := hu u₀
  have hK : IsCompact ({T : ℂ | |T.re - x| ≤ δ} ∩ Metric.closedBall 0 ρ) :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  have h_loc_19040 := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun (u : GaloisEquivariantPlaneData k D) (T : ℂ) => (u.F T).Separable) fun T hT => hopen.mem_nhds (h T hT.1)
  filter_upwards [hρ, h_loc_19040] with u h1 h2 T hT
  by_cases hT' : ρ < ‖T‖
  · exact h1 T hT'
  · exact h2 T ⟨hT, by simpa using not_lt.1 hT'⟩

private lemma monodromy_eq_one_of_regular (hc : small_range_local_constancy) (hk : 0 < k) (S : Frame k D) (u : GaloisEquivariantPlaneData k D) (a b h : ℝ)
    (hadm : SmallRangeSequence u a b h) (hreg : ∀ x ∈ Icc a b, ∀ t, EquivariantDomainMap u x t) : S.M u a b h = 1 := by
  obtain ⟨h₀, hei_109, hle⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have h_loc_15934 : SmallRangeSequence u a b h₀ := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx h₀⟩
  rw [(hc k D S u a b h₀ hk h_loc_15934).2.1 h hle fun x hx t _ => hreg x hx t]
  exact hei_109 a b h_loc_15934

private lemma exists_separable_strip {u₀ : GaloisEquivariantPlaneData k D} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ}
    (h_loc_11894 : ValuedChartConditions u₀ L a β) {t : ℕ} (ht : t < L) (hsep : (u₀.F (β t)).Separable) :
    ∃ δ > 0, ∀ T : ℂ, |T.re - (β t).re| ≤ δ → (u₀.F T).Separable := by
  obtain ⟨hmono, combine_arithmetic_bounds, commuting_matrix_polynomial_relation⟩ := h_loc_11894
  obtain ⟨h1, h2⟩ := combine_arithmetic_bounds t ht
  refine ⟨min ((β t).re - a t) (a (t + 1) - (β t).re) / 2,
    half_pos (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  by_contra hns
  obtain ⟨t', ht', rfl⟩ := commuting_matrix_polynomial_relation T (Or.inl hns)
  have hT := abs_le.1 hT
  have hm1 := min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)
  have par_101 := min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)
  obtain ⟨h_loc_21736, h2'⟩ := combine_arithmetic_bounds t' ht'
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have : a (t' + 1) ≤ a t := hmono.monotone (by omega)
    linarith
  · exact hns hsep
  · have : a (t + 1) ≤ a t' := hmono.monotone (by omega)
    linarith

private lemma local_regularity_of_separable_strip (wed_100 : unique_plane_branch_and_eventual_transport) (hc : small_range_local_constancy) (hk : 0 < k) (S : Frame k D)
    (u₀ : GaloisEquivariantPlaneData k D) (z₀ : ℂ × ℂ) (hz₀ : z₀ ∈ u₀.has_100 univ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - z₀.1.re| ≤ δ → (u.F T).Separable) :
    ∃ v₀, ∀ᶠ w in 𝓝 (u₀, z₀), w.2 ∈ w.1.has_100 univ → ∀ v, plane_branch_condition S w.1 w.2 v → v = v₀ := by
  obtain ⟨⟨v₀, hv₀, -⟩, h_loc_11455⟩ := wed_100 k D S u₀ hk z₀ hz₀
  obtain ⟨b, hb, h_loc_14671⟩ :=
    ((h_loc_11455 v₀ hv₀).and (Ioo_mem_nhdsGT (by linarith : z₀.1.re < z₀.1.re + δ))).exists
  refine ⟨v₀, ?_⟩
  have hI : Ioo (z₀.1.re - δ) b ∈ 𝓝 z₀.1.re := isOpen_Ioo.mem_nhds ⟨by linarith, h_loc_14671.1⟩
  have twisted_real_part_cosine_bound : ∀ᶠ w : GaloisEquivariantPlaneData k D × ℂ × ℂ in 𝓝 (u₀, z₀), w.2.1.re ∈ Ioo (z₀.1.re - δ) b :=
    ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).tendsto (u₀, z₀)).eventually hI
  filter_upwards [hb, twisted_real_part_cosine_bound, (continuous_fst.tendsto (u₀, z₀)).eventually hreg] with w hw h_lt_828 h_arg_7279 hwc v hvx
  obtain ⟨b', ⟨hadm, hM⟩, hb'⟩ := ((hw hwc v hvx).and (Ioo_mem_nhdsGT h_lt_828.2)).exists
  have bounded_field_representation_one : S.M w.1 b' b w.2.1.im = 1 := monodromy_eq_one_of_regular hc hk S w.1 b' b _ hadm fun x hx t => h_arg_7279 ⟨x, t⟩ (by
    show |x - z₀.1.re| ≤ δ
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hb'.1, h_lt_828.1, h_loc_14671.2])
  rw [bounded_field_representation_one] at hM
  simpa using hM

theorem continuous_polynomial_criterion : core_postulate := by
  intro exists_bounded_integral_vectors continuous_polynomial_eq_1 k d n Q u₀ L a β h_loc_11894
  have hk := Q.pos
  have h_le_549 : ∀ i i', ∀ᶠ x in 𝓝 u₀, (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
      x.2 i ∈ x.1.has_100 univ → x.2 i' ∈ x.1.has_100 univ → ∀ v v', plane_branch_condition Q.S x.1 (x.2 i) v →
        plane_branch_condition Q.S x.1 (x.2 i') v' → v = v' := by
    intro i i'
    by_cases hs : (u₀.1.F (u₀.2 i).1).Separable
    swap
    · exact Eventually.of_forall fun _ h => absurd h hs
    by_cases he : u₀.2 i = u₀.2 i'
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h he
    have hci : Continuous fun x : analytic_family_type k (d + 2) n => (x.1, x.2 i) := by fun_prop
    have h_loc_18304 : Continuous fun x : analytic_family_type k (d + 2) n => (x.1, x.2 i') := by fun_prop
    by_cases hr : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · obtain ⟨t, ht, hβ⟩ := h_loc_11894.2 i
      obtain ⟨δ, hδ, h_loc_6021⟩ := exists_separable_strip h_loc_11894.1 ht (hβ ▸ hs)
      rw [← hβ] at h_loc_6021
      obtain ⟨v₀, hv₀⟩ := local_regularity_of_separable_strip continuous_polynomial_eq_1 exists_bounded_integral_vectors.polynomial_continuity_spec hk Q.S u₀.1 (u₀.2 i)
        ⟨mem_univ _, hs, hr⟩ δ hδ (eventually_separable_on_strip exists_bounded_integral_vectors.complex_real_eq hk u₀.1 _ δ h_loc_6021)
      have h_loc_13659 : Tendsto (fun x : analytic_family_type k (d + 2) n => (x.1, x.2 i')) (𝓝 u₀) (𝓝 (u₀.1, u₀.2 i)) := by
        rw [he]
        exact h_loc_18304.tendsto u₀
      filter_upwards [(hci.tendsto u₀).eventually hv₀, h_loc_13659.eventually hv₀] with x hx hx' _ _ hc hc' v v' wed_100 hv'
      rw [hx hc v wed_100, hx' hc' v' hv']
    · have hcont : Continuous fun x : analytic_family_type k (d + 2) n => (x.1.F (x.2 i).1).eval (x.2 i).2 :=
        continuous_plane_eval_1.comp hci
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hr] with x hx _ _ hc
      exact absurd hc.2.2 hx
  obtain ⟨O, hO, h_loc_12228⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => h_le_549 i i').exists_mem
  refine ⟨O, hO, fun u hu i i' hs he => ?_⟩
  obtain ⟨v, wed_100, hε⟩ := (Q.point u i).2
  obtain ⟨v', hv', hε'⟩ := (Q.point u i').2
  rw [hε, hε', h_loc_12228 u.1 hu i i' hs he (u.2.2.1 i) (u.2.2.1 i') v v' wed_100 hv']

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
