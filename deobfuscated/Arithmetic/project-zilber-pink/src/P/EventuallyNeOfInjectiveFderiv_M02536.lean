import Mathlib
import P.SmallRangeSequence_M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z Filter Topology

theorem lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.toEquiv.symm
  exact Set.countable_coe_iff.mp this

theorem eventually_ne_of_injective_fderiv (L : PeriodPair) (c : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c := by
  have h1 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) 0 :=
    (((continuous_pow 2).continuousAt.mul h1).add continuousAt_const).sub
      ((continuous_pow 2).continuousAt.mul continuousAt_const)
  have ht : Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) (𝓝 0)
      (𝓝 1) := by
    have := hc.tendsto
    simpa using this
  have exi_115 := (ht.eventually_ne one_ne_zero).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  filter_upwards [exi_115, self_mem_nhdsWithin] with z hz h_loc_8439 heq
  apply hz
  have h := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem z
  rw [if_neg (show z ≠ 0 from h_loc_8439)] at h
  have h2 : (z - 0) ^ 2 / (0 : ℂ) ^ 2 = 0 := by simp
  rw [h2] at h
  linear_combination -h + z ^ 2 * heq

theorem eventually_weierstrass_p_ne (L : PeriodPair) (c : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c ∧ L.weierstrassP (2 * z) ≠ c := by
  have height_pair_one : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => 2 * z) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  exact (eventually_ne_of_injective_fderiv L c).and (height_pair_one.eventually (eventually_ne_of_injective_fderiv L c))

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

theorem prime_ideal_property : Z.multivariate_polynomial_criterion_55 := by
  intro l Λ p hp J Γ
  classical
  have key : ∀ i : Fin 4, ∃ t : ℂ, (∀ γ ∈ Γ, 2 * (t + γ i) ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) ∧
      ∀ c : ℂ, definable_exists_coordinates i - MvPolynomial.C c ∈ p →
        2 * t ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice ∧ Λ.period_coordinate_eq_ratio i t ≠ c ∧ Λ.period_coordinate_eq_ratio i (2 * t) ≠ c := by
    intro i
    obtain ⟨c', hc'⟩ : ∃ c' : ℂ, ∀ c, definable_exists_coordinates i - MvPolynomial.C c ∈ p → c = c' := by
      by_cases hex : ∃ c0, definable_exists_coordinates i - MvPolynomial.C c0 ∈ p
      · obtain ⟨c0, hc0⟩ := hex
        refine ⟨c0, fun c hc => ?_⟩
        by_contra eva_108
        have hd : MvPolynomial.C (c0 - c) ∈ p := by
          have := p.sub_mem hc hc0
          rwa [show (definable_exists_coordinates i - MvPolynomial.C c) - (definable_exists_coordinates i - MvPolynomial.C c0) =
            MvPolynomial.C (c0 - c) by rw [map_sub]; ring] at this
        have hu : IsUnit (MvPolynomial.C (c0 - c) : GeneratedDegreeBound) :=
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm eva_108))).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)
      · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ hex⟩
    have exi_115 := eventually_weierstrass_p_ne (Λ.eval_sum_elim_eq_algebra_map_mul i) (c' + exists_adjoin_generator_smul_sq l / 3)
    obtain ⟨U, hUo, h_loc_9203, h_loc_11555⟩ := mem_nhdsWithin.mp exi_115
    let CoprimeTripleSequence : Set ℂ := ({0} ∪ {t | 2 * t ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice}) ∪
      ⋃ γ ∈ Γ, {t | 2 * (t + γ i) ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice}
    have h_loc_24408 : CoprimeTripleSequence.Countable := by
      have hL := lattice_countable (Λ.eval_sum_elim_eq_algebra_map_mul i)
      refine ((Set.countable_singleton 0).union ?_).union ?_
      · refine (hL.image fun s => s / 2).mono ?_
        intro t ht
        exact ⟨2 * t, ht, by ring⟩
      · refine Set.Countable.biUnion Γ.countable_toSet fun γ _ => ?_
        refine (hL.image fun s => s / 2 - γ i).mono ?_
        intro t ht
        exact ⟨2 * (t + γ i), ht, by ring⟩
    obtain ⟨t, h_loc_9423, htU⟩ := (h_loc_24408.dense_compl ℂ).exists_mem_open hUo ⟨0, h_loc_9203⟩
    have exc_101 : t ≠ 0 := fun h => h_loc_9423 (Or.inl (Or.inl (Set.mem_singleton_iff.mpr h)))
    have hP := h_loc_11555 ⟨htU, exc_101⟩
    refine ⟨t, fun γ hγ hmem => h_loc_9423 (Or.inr (Set.mem_iUnion₂.mpr ⟨γ, hγ, hmem⟩)),
      fun c hc => ⟨fun hm => h_loc_9423 (Or.inl (Or.inr hm)), ?_, ?_⟩⟩
    · rw [hc' c hc]
      intro h
      apply hP.1
      simp only [PeriodPairCorrespondence.period_coordinate_eq_ratio] at h
      linear_combination h
    · rw [hc' c hc]
      intro h
      apply hP.2
      simp only [PeriodPairCorrespondence.period_coordinate_eq_ratio] at h
      linear_combination h
  choose t ht using key
  refine ⟨fun i => if i ∈ J then t i else 0, ?_, fun i hi => ?_⟩
  · intro i hi
    simp [hi]
  · simp only [if_pos hi]
    exact ht i

end residue_matrix_condition_6.WeierstrassPolynomials_1
