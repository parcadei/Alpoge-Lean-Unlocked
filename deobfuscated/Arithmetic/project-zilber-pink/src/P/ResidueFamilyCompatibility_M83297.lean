module
public import P.ConeSumLeAdd_M60117

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field GaloisGroupOrder

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

def lift_galois_coordinates (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) (V₀ : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D (ST.h ^ 2))
    (H : characteristic_locus → ∀ _ : σ, mem_of_coordinate_extension w.D ST.h) (Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α)) :
    characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def galois_family_element (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) (s₀ : ℝ≥0) (G : characteristic_locus → ST.invariant_pair_family) : w.W.M.F :=
  (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal)
        (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • witt_lift_matrix_condition w.W G

def paired_sum_scale (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) : ℝ :=
  exists_uniform_approximation_exponent (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.ultrascale.τ) ST.ultrascale.T

private theorem residue_family_compatibility (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) {G : characteristic_locus → ST.invariant_pair_family} (hG : siegel_uniformization_1 G) :
    (siegel_uniformization_1 fun ω α => (G ω).1 α) ∧
      siegel_uniformization_1 fun ω α => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.invariant_pair_family →
      (∀ α, mem_of_coordinate_extension w.D (ST.exponents α)) × ((∀ α, mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) × (∀ _ : σ, mem_of_coordinate_extension w.D ST.h)) :=
    fun p => (p.1, fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_loc_12741⟩ := he
      subst hu h_loc_12741
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have height_ratio_le := congrArg (· / ST.D α) e1
        have orbit_height := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α j).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α j).val_lt, zero_add] at height_ratio_le
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α j).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α j).val_lt] at orbit_height
        have wed_100 := ZMod.val_injective _ height_ratio_le
        exact ⟨add_right_cancel wed_100, ZMod.val_injective _ orbit_height⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => funext fun j => (key α j).1)
        (Prod.ext rfl (funext fun α => funext fun j => (key α j).2)))
    · simp only [GaloisApproximationFamily.invariant_pair_family, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      ring
  have hf := FiniteMeasureModels.siegel_uniformization_comp_equiv hG (Equiv.ofBijective f hfb)
  exact ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hf, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right hf)⟩

theorem galois_family_polar_and_bounded (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (galois_family_element ST s₀) ∧ ∀ G : characteristic_locus → ST.invariant_pair_family, siegel_uniformization_1 G → mem_polar_cone_1 (galois_family_element ST s₀ G) ∧ bou_100 G (galois_family_element ST s₀ G) := by
  refine ⟨fun transfer_invariant_valuation_predicate G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := residue_family_compatibility ST hG
    have e1 := FlatUltrafilterModel.weighted_approximation_coordinates w ST.MatrixParameterBounds (fun α => (s α).toNNReal) transfer_invariant_valuation_predicate (fun ω α => (G ω).1 α) hu
    have e2 := FlatUltrafilterModel.weighted_approximation_coordinates w ST.local_section_transform (fun α => (s α).toNNReal) transfer_invariant_valuation_predicate
      (fun ω α => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold galois_family_element
    rw [smul_box_add, smul_box_add, smul_comm transfer_invariant_valuation_predicate s₀, smul_local_observable transfer_invariant_valuation_predicate hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := residue_family_compatibility ST hG
    have hC := w.toMaskedCoefficientBounds.toExt.polar_cone_smul_add
    refine ⟨?_, ?_⟩
    · unfold galois_family_element
      exact hC.2.1 _ _ (hC.2.1 _ _ (FlatUltrafilterModel.invariant_approximation_mem_polar_cone w _ _ hu) (FlatUltrafilterModel.invariant_approximation_mem_polar_cone w _ _ hy))
        (hC.2.2 _ _ (mem_polar_cone_of_local hG.1))
    · unfold galois_family_element
      have h1 : bou_100 G (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (FlatUltrafilterModel.bounded_parameters_of_uniformization w ST.MatrixParameterBounds _ hu).mono fun ω ω' h => by simp only [h]
      have h2 : bou_100 G (w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) fun α ω =>
          lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (FlatUltrafilterModel.bounded_parameters_of_uniformization w ST.local_section_transform _ hy).mono fun ω ω' h => by funext α j; simp only [lift_galois_coordinates, h]
      have h3 : bou_100 G (s₀ • witt_lift_matrix_condition w.W G) := (box_cone_and_is_closed_of_bounded_parameters G).1.smul _ _ (bounded_parameter_set_of_loc hG.1)
      exact (box_cone_and_is_closed_of_bounded_parameters G).1.box _ ((box_cone_and_is_closed_of_bounded_parameters G).1.box _ h1 _ h2) _ h3

theorem galois_scale_weight_estimate (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (hX : siegel_uniformization_1 fun ω α => X α ω) :
    isi_100 (w.invariant_approximation_element J X) ≤ 3 * sc.T := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  have hc : ∀ α, mem_polar_cone_1 ((J α).Y (X α)) ∧ bou_100 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).preserved_under_nonneg_shift (X α) ((joint_iff_marginals_and_independence.mp hX).1 α), (J α).fix (X α) ((joint_iff_marginals_and_independence.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep (h := w.toMaskedCoefficientBounds) hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hsq : isi_100 (w.invariant_approximation_element J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold FlatUltrafilterModel.invariant_approximation_element
    rw [hn]
    calc ∑ α, isi_100 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w (J α) ((joint_iff_marginals_and_independence.mp hX).1 α)
          have h0 := matrix_norm_nonneg ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := matrix_norm_nonneg (w.invariant_approximation_element J X)
  nlinarith

theorem scale_separation_estimate_1 (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.exponents α)) (hU : siegel_uniformization_1 fun ω α => U α ω)
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)) (hY : siegel_uniformization_1 fun ω α => Y α ω) :
    isi_100 (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      isi_100 (w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hqz : ∀ α, Real.log (q α) ≤ z := fun α =>
    le_of_card_mul_le w (by linarith [one_le_log_modulus ST α]) (hq α)
  have hg : ∀ α (k : ℕ), profile_comparison ST.ultrascale.n (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (rank_one_scale_bound g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.ultrascale.e * ST.ultrascale.T ≤ 2 * z :=
    fun α k => (rank_one_scale_comparison ST hf hs0 α k).trans (by linarith [hqz α])
  exact ⟨profile_comparison_transfer w ST.MatrixParameterBounds hs' (fun α => hg α 0) U hU, profile_comparison_transfer w ST.local_section_transform hs' (fun α => hg α 1) Y hY⟩

theorem galois_approximation_family_bound_1 (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (h_loc_5753 : ∀ α, 1 ≤ Ω α) {h_loc_1304 : σ → Type} [∀ α, Fintype (h_loc_1304 α)]
    [∀ α, Nonempty (h_loc_1304 α)] [∀ α, DecidableEq (h_loc_1304 α)] (wed_100 : ∀ α, Real.log (Fintype.card (h_loc_1304 α)) ≤ z)
    (X : characteristic_locus → ∀ α, mem_of_coordinate_extension w.D (q α)) (Rx : characteristic_locus → ∀ α, h_loc_1304 α) (G : characteristic_locus → ST.invariant_pair_family)
    (hU : siegel_uniformization_1 (exi_114 (exi_114 X Rx) G)) :
    isi_100 ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.W
              (fun ω => (Ideal.Quotient.mk 𝔫 (w.conjugate_integer_family scaled_pair_sum (fun o => X o α) ω), optional_coordinate_row (Ω α) (X ω α), Rx ω α))) ⊞₂
            galois_family_element ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      isi_100 (galois_family_element ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : siegel_uniformization_1 G := FiniteMeasureModels.uniformization_right hU
  have hXR : siegel_uniformization_1 (exi_114 X Rx) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU
  obtain ⟨hu, hy⟩ := residue_family_compatibility ST hG
  obtain ⟨ha, hb⟩ := scale_separation_estimate_1 ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := valuation_norm_le_sqrt ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.W
      (fun ω => (Ideal.Quotient.mk 𝔫 (w.conjugate_integer_family scaled_pair_sum (fun o => X o α) ω), optional_coordinate_row (Ω α) (X ω α), Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) :=
    galois_encoding_card_bound w hq wed_100 hs'
      (fun α pr => (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) pr.1), optional_coordinate_row (Ω α) pr.1, pr.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have h_le_7863 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h_loc_16773 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : isi_100 (galois_family_element ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold galois_family_element
    have e1 := cone_sum_le_add
      (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal)
        (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • witt_lift_matrix_condition w.W G)
    have e2 := cone_sum_le_add (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal)
        (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [gauss_valuation_smul] at e1
    rw [h2] at ha hb
    have spe_100 : (s₀ : ℝ) * isi_100 (witt_lift_matrix_condition w.W G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_loc_16773
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_loc_16773 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have finite_prime_condition_of_max_valuation_diff := cone_sum_le_add (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.W
    (fun ω => (Ideal.Quotient.mk 𝔫 (w.conjugate_integer_family scaled_pair_sum (fun o => X o α) ω), optional_coordinate_row (Ω α) (X ω α), Rx ω α)))
    (galois_family_element ST s₀ G)
  linarith

end com_125.Field.Quantitative_1
