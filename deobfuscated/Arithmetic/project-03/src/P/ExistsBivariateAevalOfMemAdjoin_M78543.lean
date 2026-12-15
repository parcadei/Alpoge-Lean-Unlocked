module
public import P.ExtendEqDiv_M09085
public import P.ExistsLiftedFieldBasis_M65004
public import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

theorem exists_bivariate_aeval_of_mem_adjoin {F E : Type} [Field F] [Field E] [Algebra F E] {x y z : E}
    (hz : z ∈ Algebra.adjoin F {x, y}) : ∃ p : F[X][Y], aevalAeval x y p = z := by
  have hle : Algebra.adjoin F {x, y} ≤ (aevalAeval x y : F[X][Y] →ₐ[F] E).range := by
    rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, aevalAeval_X x y⟩, ⟨Y, aevalAeval_Y x y⟩⟩
  exact hle hz

theorem exists_bivariate_fraction_of_adjoin_top {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}
    (htop : adjoin F {x, y} = ⊤) (g : E) :
    ∃ p q : F[X][Y], aevalAeval x y q ≠ 0 ∧ g = aevalAeval x y p / aevalAeval x y q := by
  have hg : g ∈ adjoin F {x, y} := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hg
  obtain ⟨p, rfl⟩ := exists_bivariate_aeval_of_mem_adjoin ha
  obtain ⟨q, rfl⟩ := exists_bivariate_aeval_of_mem_adjoin hb
  by_cases hq : aevalAeval x y q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem plane_presentation_base_change (V : ValuationSubring k) (r : V →+* analytic_growth_bound_of_local_estimates) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) {G : V[X][Y]} {x y : L} {filtration_height_data yb : ArithmeticCompatibility}
    (h : PlaneFunctionFieldPresentation x y (G.map (mapRingHom (algebraMap V k))))
    (hb : PlaneFunctionFieldPresentation filtration_height_data yb (G.map (mapRingHom r))) :
    ∃ R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility, R.base_valuation_subring = V ∧ (∀ a : V, R.constant_growth_data a = r a) ∧ y ∈ R.W ∧
      R.exists_surjective_residue_map_1 x = filtration_height_data ∧ R.exists_surjective_residue_map_1 y = yb ∧ R.DegreePreservingParameter x := by
  set f : V →+* k := algebraMap V k with hf
  have hinj : Function.Injective (mapRingHom f) :=
    map_injective f (show Function.Injective (fun a : V => (a : k)) from Subtype.val_injective)
  have h_measurable_43 : G.Monic := monic_of_injective hinj h.monic
  have h_le_6216 : (G.map (mapRingHom f)).natDegree = G.natDegree := h_measurable_43.natDegree_map _
  have h_loc_15043 : (G.map (mapRingHom r)).natDegree = G.natDegree := h_measurable_43.natDegree_map _
  let ev : V[X][Y] →+* L :=
    (aevalAeval x y : k[X][Y] →ₐ[k] L).toRingHom.comp (mapRingHom (mapRingHom f))
  let norm_eval_homogeneous_le : V[X][Y] →+* ArithmeticCompatibility :=
    (aevalAeval filtration_height_data yb : analytic_growth_bound_of_local_estimates[X][Y] →ₐ[analytic_growth_bound_of_local_estimates] ArithmeticCompatibility).toRingHom.comp (mapRingHom (mapRingHom r))
  have exi_115 : ∀ u, ev u = aevalAeval x y (u.map (mapRingHom f)) := fun _ => rfl
  have h_loc_8974 : ∀ u, norm_eval_homogeneous_le u = aevalAeval filtration_height_data yb (u.map (mapRingHom r)) := fun _ => rfl
  have exists_det_difference_representation : ∀ u, ev u = 0 → norm_eval_homogeneous_le u = 0 := by
    intro u hu
    have height_ratio_le := modByMonic_add_div u G
    have orbit_height : (u %ₘ G).map (mapRingHom f) = 0 := by
      apply h.eq_zero_of_degree_lt_and_eval_zero
      · rw [degree_map_eq_of_injective hinj, h_le_6216]
        exact (degree_modByMonic_lt _ h_measurable_43).trans_eq (degree_eq_natDegree h_measurable_43.ne_zero)
      · have h1 := congrArg ev height_ratio_le
        rw [map_add, map_mul, hu, exi_115 G, h.aeval_eq_zero, zero_mul, add_zero] at h1
        rw [← exi_115]
        exact h1
    rw [Polynomial.map_eq_zero_iff hinj] at orbit_height
    rw [← height_ratio_le, orbit_height, zero_add, map_mul, h_loc_8974 G, hb.aeval_eq_zero, zero_mul]
  let A : Subring L := ev.range
  have hsurj : Function.Surjective ev.rangeRestrict := RingHom.rangeRestrict_surjective ev
  have h_loc_19213 : RingHom.ker ev.rangeRestrict ≤ RingHom.ker norm_eval_homogeneous_le := fun u hu => by
    rw [RingHom.mem_ker] at hu ⊢
    exact exists_det_difference_representation u (congrArg Subtype.val hu)
  let ρ : A →+* ArithmeticCompatibility := ev.rangeRestrict.liftOfSurjective hsurj ⟨norm_eval_homogeneous_le, h_loc_19213⟩
  have hρ : ∀ u, ρ (ev.rangeRestrict u) = norm_eval_homogeneous_le u := fun u =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have h_loc_22423 : ∀ a : V, ev (C (C a)) = algebraMap k L a := fun a => by
    rw [exi_115]; simp [hf]
  have h_loc_4455 : ∀ a : V, norm_eval_homogeneous_le (C (C a)) = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (r a) := fun a => by
    rw [h_loc_8974]; simp
  have h_le_2823 : ∀ a : V, algebraMap k L a ∈ A := fun a => ⟨C (C a), h_loc_22423 a⟩
  have h_loc_18951 : ∀ a : V, ρ ⟨algebraMap k L a, h_le_2823 a⟩ = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (r a) := fun a => by
    rw [← h_loc_4455, ← hρ]
    congr 1
    exact Subtype.ext (h_loc_22423 a).symm
  have h_ne_zero_1086 : ∀ g : ArithmeticCompatibility, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b := by
    intro g
    obtain ⟨p, q, hq, rfl⟩ := exists_bivariate_fraction_of_adjoin_top hb.adjoin_eq_top_of_consecutive_orders g
    have hs := map_surjective (mapRingHom r) (map_surjective r hr)
    obtain ⟨P, rfl⟩ := hs p
    obtain ⟨Q, rfl⟩ := hs q
    refine ⟨ev.rangeRestrict P, ev.rangeRestrict Q, ?_, ?_⟩
    · rw [hρ, h_loc_8974]; exact hq
    · rw [hρ, hρ, h_loc_8974, h_loc_8974]
  have eval_weighted_homogeneous_smul_1 : ∀ p : k[X][Y], aevalAeval x y p ≠ 0 →
      ∃ (c : k) (u : V[X][Y]), norm_eval_homogeneous_le u ≠ 0 ∧ aevalAeval x y p = algebraMap k L c * ev u := by
    intro p hp
    set BoundedAnalyticChart := G.map (mapRingHom f) with h_loc_16545
    set p' := p %ₘ BoundedAnalyticChart with h_arg_8972
    have hp' : aevalAeval x y p' = aevalAeval x y p := by
      have h1 := congrArg (aevalAeval x y : k[X][Y] →ₐ[k] L) (modByMonic_add_div p BoundedAnalyticChart)
      rw [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero] at h1
      exact h1
    have h_ne_zero_691 : p' ≠ 0 := fun h0 => hp (by rw [← hp', h0, map_zero])
    have h_loc_11556 : p'.degree < G.natDegree := by
      rw [← h_le_6216]
      exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    let s : Finset (Σ _ : ℕ, ℕ) := p'.support.sigma fun j => (p'.coeff j).support
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, p'.coeff j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h_ne_zero_691 (Polynomial.ext hc)
      obtain ⟨i, hi⟩ : ∃ i, (p'.coeff j).coeff i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (Polynomial.ext hc)
      exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 hi⟩⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmax⟩ :=
      s.exists_max_image (fun matrix_factor_eq_of_mul_eq => V.valuation ((p'.coeff matrix_factor_eq_of_mul_eq.1).coeff matrix_factor_eq_of_mul_eq.2)) hs
    set c := (p'.coeff j₀).coeff i₀ with h_arg_12545
    have hc : c ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
    have hle : ∀ j i, V.valuation ((p'.coeff j).coeff i) ≤ V.valuation c := by
      intro j i
      by_cases h0 : (p'.coeff j).coeff i = 0
      · rw [h0, map_zero]; exact zero_le
      · have hj : p'.coeff j ≠ 0 := fun h1 => h0 (by rw [h1, coeff_zero])
        exact hmax ⟨j, i⟩ (Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 h0⟩)
    set q := C (C c⁻¹) * p' with h_arg_1052
    have hqc : ∀ j i, (q.coeff j).coeff i = c⁻¹ * (p'.coeff j).coeff i := fun j i => by
      rw [h_arg_1052, coeff_C_mul, coeff_C_mul]
    have hqV : ∀ j i, (q.coeff j).coeff i ∈ V := fun j i => by
      rw [← V.valuation_le_one_iff, hqc, map_mul, map_inv₀]
      have wed_100 : V.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (V.valuation c)⁻¹ * V.valuation ((p'.coeff j).coeff i)
          ≤ (V.valuation c)⁻¹ * V.valuation c := by gcongr; exact hle j i
        _ = 1 := inv_mul_cancel₀ wed_100
    obtain ⟨Q, hQ⟩ : ∃ Q : V[X][Y], Q.map (mapRingHom f) = q := by
      refine (mem_lifts (f := mapRingHom f) q).1 ((lifts_iff_coeff_lifts q).2 fun j => ?_)
      obtain ⟨P, hP⟩ := (mem_lifts (f := f) (q.coeff j)).1
        ((lifts_iff_coeff_lifts (q.coeff j)).2 fun i => ⟨⟨_, hqV j i⟩, rfl⟩)
      exact ⟨P, hP⟩
    have h_loc_3705 : (Q.coeff j₀).coeff i₀ = 1 := by
      have h1 := congrArg (fun P : k[X][Y] => (P.coeff j₀).coeff i₀) hQ
      simp only [coeff_map, coe_mapRingHom] at h1
      rw [hqc, inv_mul_cancel₀ hc] at h1
      exact Subtype.ext h1
    refine ⟨c, Q, ?_, ?_⟩
    · intro h0
      rw [h_loc_8974] at h0
      have hz := hb.eq_zero_of_degree_lt_and_eval_zero ?_ h0
      · have h2 := congrArg (fun P : analytic_growth_bound_of_local_estimates[X][Y] => (P.coeff j₀).coeff i₀) hz
        simp only [coeff_map, coe_mapRingHom, h_loc_3705, map_one, coeff_zero] at h2
        exact one_ne_zero h2
      · rw [h_loc_15043]
        calc (Q.map (mapRingHom r)).degree ≤ Q.degree := degree_map_le
          _ = q.degree := by rw [← hQ, degree_map_eq_of_injective hinj]
          _ = p'.degree := by rw [h_arg_1052, degree_C_mul (C_ne_zero.2 (inv_ne_zero hc))]
          _ < G.natDegree := h_loc_11556
    · rw [exi_115, hQ, h_arg_1052, map_mul, ← hp', aevalAeval_C, aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  have hL : ∀ g : L, g ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ g = algebraMap k L c * a / b := by
    intro g hg
    obtain ⟨p, q, hq, rfl⟩ := exists_bivariate_fraction_of_adjoin_top h.adjoin_eq_top_of_consecutive_orders g
    have hp : aevalAeval x y p ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
    obtain ⟨c₁, u₁, hu₁, e₁⟩ := eval_weighted_homogeneous_smul_1 p hp
    obtain ⟨c₂, finite_index_system_data, hu₂, e₂⟩ := eval_weighted_homogeneous_smul_1 q hq
    rw [e₂] at hq
    obtain ⟨hc₂, hv₂⟩ := mul_ne_zero_iff.1 hq
    refine ⟨c₁ / c₂, ev.rangeRestrict u₁, ev.rangeRestrict finite_index_system_data, by rwa [hρ], by rwa [hρ], ?_⟩
    rw [e₁, e₂, map_div₀]
    simp only [RingHom.coe_rangeRestrict]
    field_simp
  obtain ⟨R, h_subset_63, h_le_7125, hRA⟩ := valuation_reduction_compatibility V r hr hr₀ A ρ h_le_2823 h_loc_18951 hL h_ne_zero_1086
  have hres : ∀ u, ev u ∈ R.W ∧ R.exists_surjective_residue_map_1 (ev u) = norm_eval_homogeneous_le u := fun u => by
    have := hRA (ev.rangeRestrict u)
    rwa [hρ] at this
  have hx : ev (C X) = x := by rw [exi_115]; simp
  have hy : ev Y = y := by rw [exi_115]; simp
  have hxb : norm_eval_homogeneous_le (C X) = filtration_height_data := by rw [h_loc_8974]; simp
  have hyb : norm_eval_homogeneous_le Y = yb := by rw [h_loc_8974]; simp
  obtain ⟨hxW, hxr⟩ := hres (C X)
  obtain ⟨h_loc_1835, hyr⟩ := hres Y
  rw [hx] at hxW hxr
  rw [hxb] at hxr
  rw [hy] at h_loc_1835 hyr
  rw [hyb] at hyr
  refine ⟨R, h_subset_63, h_le_7125, h_loc_1835, hxr, hyr, hxW, hxr ▸ hb.transcendental, ?_⟩
  rw [hxr, ← hb.natDegree_eq, ← h.natDegree_eq, h_loc_15043, h_le_6216]

end w_arith.scalar_extension_condition_1
