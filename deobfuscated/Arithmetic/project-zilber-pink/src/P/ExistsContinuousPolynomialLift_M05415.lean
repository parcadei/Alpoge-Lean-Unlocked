import P.ImaginaryUnitSmulTwice_M98841
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)

theorem analytic_continuity_condition_holds_6 : analytic_continuity_condition_5 := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem continuous_valuation_extension : number_field_valuation_of_dehomogenization := by
  intro analytic_condition_after_extension g d e _ _ h S Γ hc c R f hR hf eva_108 q hq
  have hI : ∀ u ∈ matrix_point_compatibility, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ matrix_point_compatibility, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have hlo_118 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ matrix_point_compatibility := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have h_mem_563 : I ∈ matrix_point_compatibility := by show 0 < I.im; simp
  obtain ⟨β, hβ, h_ne_zero_1056, h_loc_5999⟩ := analytic_condition_after_extension g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => eva_108 _ (hφ u hu)) I h_mem_563 q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [hlo_118] using h_ne_zero_1056,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := h_loc_5999 _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem residue_subgroup_theorem : residue_subgroup := by
  intro d Φ _ _ h S hc
  set U : Set (d → ℂ) := {w | eval w h ≠ 0} with hU
  have local_orbit_comparison := hc.2.isCoveringMap_restrictPreimage
  set p : S → d → ℂ := fun p => p.1.1 with hp
  refine ⟨fun f q hf hq => ?_, fun H a c hH h1 hac ha hcc => ?_⟩
  · obtain ⟨Γ, hΓ, h0⟩ := local_orbit_comparison.exists_path_lifts ⟨fun t => ⟨f t, hf t⟩, by fun_prop⟩ ⟨⟨(f 0, q), hq⟩, hf 0⟩ rfl
    refine ⟨⟨fun t => (Γ t).1.1.2, by fun_prop⟩, by simp [h0], fun t => ?_⟩
    have : (Γ t).1.1.1 = f t := congrArg Subtype.val (congrFun hΓ t)
    rw [← this]
    exact (Γ t).1.2
  · let H' : C(ima_100 × ima_100, U) := ⟨fun x => ⟨H (x.2, x.1), hH _⟩, by fun_prop⟩
    let a' : C(ima_100, p ⁻¹' U) := ⟨fun s => ⟨⟨(H (s, 0), a s), ha s⟩, hH _⟩, by fun_prop⟩
    let c' : ima_100 → p ⁻¹' U := fun t => ⟨⟨(H (0, t), c t), hcc t⟩, hH _⟩
    have hc' : Continuous c' := by fun_prop
    let L := local_orbit_comparison.liftHomotopy H' a' (fun _ => rfl)
    have hL : ∀ x, U.restrictPreimage p (L x) = H' x := congrFun (local_orbit_comparison.liftHomotopy_lifts H' a' fun _ => rfl)
    have h_lt_325 : ∀ s, L (0, s) = a' s := local_orbit_comparison.liftHomotopy_zero H' a' fun _ => rfl
    have e1 : (fun t => L (t, 0)) = c' := by
      refine local_orbit_comparison.eq_of_comp_eq (by fun_prop) hc' (funext fun t => hL (t, 0)) 0 ?_
      rw [h_lt_325]
      exact Subtype.ext (Subtype.ext (Prod.ext rfl hac))
    have e2 : L (1, 1) = L (1, 0) := by
      refine local_orbit_comparison.const_of_comp (g := fun s => L (1, s)) (by fun_prop) (fun s s' => ?_) 1 0
      rw [hL, hL]
      exact Subtype.ext ((h1 s).trans (h1 s').symm)
    refine ⟨⟨fun t => (L (t, 1)).1.1.2, by fun_prop⟩, ?_, ?_, fun t => ?_⟩
    · show (L (0, 1)).1.1.2 = a 1
      rw [h_lt_325]; rfl
    · show (L (1, 1)).1.1.2 = c 1
      rw [e2, congrFun e1 1]
    · have : (L (t, 1)).1.1.1 = H (1, t) := congrArg Subtype.val (hL (t, 1))
      rw [← this]
      exact (L (t, 1)).1.2

theorem exc_100 (hl : residue_subgroup) {d Φ : Type} [Fintype d] [TopologicalSpace Φ] {h : MvPolynomial d ℂ} {S : Set ((d → ℂ) × Φ)}
    (hc : IterateGrowthBounds h S) (H : ima_100 → ima_100 → d → ℂ) (a c : ima_100 → Φ) (cH : Continuous fun x : ima_100 × ima_100 => H x.1 x.2)
    (coeff_add_2 : Continuous a) (cc : Continuous c) (h0 : ∀ s t, eval (H s t) h ≠ 0) (h1 : ∀ s, H s 1 = H 0 1)
    (h2 : a 0 = c 0) (h3 : ∀ s, (H s 0, a s) ∈ S) (h4 : ∀ t, (H 0 t, c t) ∈ S) :
    ∃ c' : C(ima_100, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H 1 t, c' t) ∈ S :=
  (hl d Φ h S hc).2 ⟨_, cH⟩ ⟨a, coeff_add_2⟩ ⟨c, cc⟩ (fun x => h0 x.1 x.2) h1 h2 h3 h4

theorem analytic_continuity_hypothesis_holds_1 : valuation_extension_of_residue_and_polynomial := by
  intro hl push d Φ _ _ h S b o o' ρ q q' hc hfin hsep h_loc_3150 ⟨γ, hγ⟩
  obtain ⟨r, hr, hr0, hr1⟩ := push _ ρ hfin hsep
  have hq : (b, q) ∈ S := by simpa using (hγ 0).2
  have hn : ∀ t, (γ t).1 ∉ homogeneous_pullback_vanishing h b o := fun t h0 => hc.1 _ (hγ t).2 h0
  have hrc : Continuous fun t => r (γ t).1 := hr.comp_continuous (by fun_prop) hn
  have h_cont_115 : Continuous fun x : ima_100 × ima_100 => r (γ x.2).1 := hrc.comp continuous_snd
  obtain ⟨c1, hlo_156, h_loc_5274, h12⟩ := exc_100 hl hc
    (fun s t => b + ((((1 - (s : ℝ) : ℝ) : ℂ) * (γ t).1 + ((s : ℝ) : ℂ) * r (γ t).1) • o))
    (fun _ => q) (fun t => (γ t).2) (continuous_const.add (Continuous.smul (Continuous.add (by fun_prop)
      (Continuous.mul (by fun_prop) h_cont_115)) continuous_const)) continuous_const (by fun_prop)
    (fun s t => by have := (hr1 _ (hn t)).2 s s.2; simpa only [homogeneous_pullback_vanishing, Set.mem_setOf_eq] using this)
    (fun s => by simp [hr0]) (by simp) (fun s => by simpa [hr0] using hq) (fun t => by simpa using (hγ t).2)
  obtain ⟨c2, h_le_6587, h21, h_loc_5346⟩ := exc_100 hl hc (fun s t => b + r (γ t).1 • ((1 - (s : ℝ)) • o + (s : ℝ) • o'))
    (fun _ => q) c1 (continuous_const.add (Continuous.smul h_cont_115 (by fun_prop))) continuous_const c1.2
    (fun s t => by have := h_loc_3150 s s.2 _ (hr1 _ (hn t)).1; simpa only [homogeneous_pullback_vanishing, Set.mem_setOf_eq] using this)
    (fun s => by simp [hr0]) (by simpa using hlo_156.symm) (fun s => by simpa [hr0] using hq)
    (fun t => by simpa using h12 t)
  refine ⟨⟨⟨fun t => (r (γ t).1, c2 t), hrc.prodMk c2.2⟩, ?_, ?_⟩, fun t => ⟨(hr1 _ (hn t)).1, ?_⟩⟩
  · simpa [hr0] using h_le_6587
  · simpa [hr0] using h21.trans h_loc_5274
  · simpa using h_loc_5346 t

theorem analytic_regularity_condition_holds_1 : analytic_regularity_condition_4 := by
  intro polynomial_condition_7 scaled_ball_mean_le_integral root move d Φ _ _ h D S b q q' hc hb hD o o' ho ho'
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have hfin : ∀ o, (homogeneous_pullback_vanishing h b o).Finite := fun o => ((scaled_ball_mean_le_integral d h b hb).1 o).1
  refine (polynomial_condition_7 d D hD0).isPreconnected.induction₂'
    (fun o o' => JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q') → JoinedIn (exists_invariant_of_bounded_degree S b o' Set.univ) (0, q) (0, q'))
    (fun x hx => ?_) (fun x y z _ _ _ h1 h2 a => h2 (h1 a)) ho ho'
  obtain ⟨ρ, ε, hε, H⟩ := root d h b x hb hfin (hD x hx)
  have key : ∀ u ∈ ball x ε, ∀ v ∈ ball x ε, JoinedIn (exists_invariant_of_bounded_degree S b u Set.univ) (0, q) (0, q') →
      JoinedIn (exists_invariant_of_bounded_degree S b v Set.univ) (0, q) (0, q') := by
    intro u hu v wed_100 a
    refine (move d Φ h S b u v ρ q q' hc (hfin u) (H u hu).1 (fun s hs t ht => (H u hu).2 _ ?_ t ht) a).mono
      fun z hz => ⟨trivial, hz.2⟩
    exact convex_ball x ε hu wed_100 (sub_nonneg.2 hs.2) hs.1 (by ring)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)] with y hy
  exact ⟨key x (mem_ball_self hε) y hy, key y hy x (mem_ball_self hε)⟩

theorem analytic_continuation_property_1 : continuous_family_hypothesis := by
  intro hl scaled_ball_mean_le_integral d Φ _ _ h S b w r σ hc hb hr hσ hS
  have hfin := ((scaled_ball_mean_le_integral d h b hb).1 (w - b)).1
  have hrank : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
  have hw := hS w (mem_ball_self hr)
  obtain ⟨c, commute_adjoin_of_commute_pow⟩ := (hfin.countable.isPathConnected_compl_of_one_lt_rank hrank).joinedIn 1
    (by simpa [homogeneous_pullback_vanishing] using hc.1 _ hw) 0 (by simpa [homogeneous_pullback_vanishing] using hb)
  obtain ⟨c1, hlo_156, h12⟩ := (hl d Φ h S hc).1 ⟨fun t => b + c t • (w - b), by fun_prop⟩ (σ w) commute_adjoin_of_commute_pow
    (by simpa using hw)
  refine ⟨c1 1, ?_⟩
  have exi_115 : ∀ᶠ x in 𝓝 w, ∀ t ∈ (Set.univ : Set ima_100), eval (b + c t • (x - b)) h ≠ 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have : Continuous fun z : (d → ℂ) × ima_100 => eval (b + c z.2 • (z.1 - b)) h :=
      (MvPolynomial.continuous_eval h).comp (by fun_prop)
    exact this.continuousAt.eventually_ne (commute_adjoin_of_commute_pow t)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (exi_115.and (ball_mem_nhds w hr))
  filter_upwards [ball_mem_nhds w hε] with x hx
  have hs : ∀ s : ima_100, (1 - (s : ℝ)) • w + (s : ℝ) • x ∈ ball w ε := fun s =>
    convex_ball w ε (mem_ball_self hε) hx (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  obtain ⟨c2, h_le_6587, h21, h_loc_5346⟩ := (hl d Φ h S hc).2
    ⟨fun z => b + c z.2 • ((1 - (z.1 : ℝ)) • w + (z.1 : ℝ) • x - b), by fun_prop⟩
    ⟨fun s => σ ((1 - (s : ℝ)) • w + (s : ℝ) • x), hσ.comp_continuous (by fun_prop) fun s => (hball _ (hs s)).2⟩
    c1 (fun z => (hball _ (hs z.1)).1 z.2 trivial) (fun s => by simp) (by simpa using hlo_156.symm)
    (fun s => by simpa using hS _ (hball _ (hs s)).2) (fun t => by simpa using h12 t)
  refine ⟨⟨⟨fun t => (c t, c2 t), by fun_prop⟩, ?_, ?_⟩, fun t => ⟨trivial, ?_⟩⟩
  · simpa using h_le_6587
  · simpa using h21
  · simpa using h_loc_5346 t

end SiegelGeometry.weighted_degree_sequence_condition
