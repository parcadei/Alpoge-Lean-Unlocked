import P.CutOutInWeight_M09808
import P.AutomorphismFixesBase_M49490

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField ValuedLinearIndependence
open scoped NNReal

theorem intermediate_submodule_valuation : valued_field_compatibility_condition := by
  intro hA h_arg_6916 h_loc_2340 h_arg_4026 h_loc_10724
  unfold weighted_subspace_height_inequality weighted_equivalence_condition
  intro L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  obtain ⟨h_le_7686, h_arg_12724, h_mem_1820, h_arg_4777, h_arg_5676, h_arg_11468⟩ := h_arg_4026 L Ω t hB N σ V V' r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have h_loc_14836 : Isn_100 (extension_weight_1 N σ) := (h_arg_6916 L Ω t hB N).1 σ hT.mat_109
  obtain ⟨N', hNN', -, hG⟩ := hM.level N ∅
  obtain ⟨h_loc_13817, h_arg_11925⟩ := h_arg_11468 N' hNN' hG
  have hσ : ∀ c ∈ N.1, σ c ∈ N'.1 := fun c hc => automorphism_mem_of_galois_1 hNN' hG σ hc
  have hloc := h_loc_10724 L Ω t hB N σ V V' r j ν ν' e hT
  have valuation_parameter_space := hA.degree L Ω t hB (V × V') V V
  have valuation_subring_family_condition := hA.degree L Ω t hB V V' V
  have h_loc_23483 := hA.degree L Ω t hB V' V V
  have hμ : is_bounded_subspace (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) ∧
      weighted_subspace_height (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) =
        weighted_subspace_height ν (.span Ω (Set.range e)) + weighted_subspace_height ν' (.span Ω (Set.range (j ∘ e))) :=
    valuation_subring_family_condition.prod ν ν' _ _ hT.valuation_group_data h_arg_12724
  have hP : is_bounded_subspace (paired_coordinate_norm N σ j ν ν' e) (both Ω j e) := by
    refine ⟨fun b => (hloc b).2.1, N', r + r, paired_vectors j e, span_range_eq_both j e,
      semilinear_weight_transport hNN' hσ hT.map_aeval_eq_aeval_map_of_compatible hT.ind h_le_7686 h_loc_13817 h_arg_11925 fun b => (hloc b).1, ?_⟩
    obtain ⟨-, -, -, h₁⟩ := valuation_subring_family_condition.basis ν r e hT.valuation_group_data hT.ind
    obtain ⟨-, -, -, h₂⟩ := h_loc_23483.basis ν' r (j ∘ e) h_arg_12724 h_le_7686
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (hM.both _ _ h₁ h₂) h_loc_14836.2
    refine ⟨c, hc, fun b hb => ?_⟩
    obtain ⟨⟨hb₁, hb₂⟩, h_mem_2249⟩ := hp b hb
    refine (valued_family_product hb₁ hb₂).congr fun p hp => ?_
    rw [span_range_eq_both] at hp
    obtain ⟨-, -, -, hle⟩ := hloc b
    refine le_antisymm (hle p hp).1 ?_
    have h := (hle p hp).2
    rw [h_mem_2249, neg_zero, Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have h_loc_14014 : (fun b => drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e)) =
      fun b => (r : ℝ) * extension_weight_1 N σ b := funext fun b => (hloc b).2.2.1
  have eval2_smul_of_is_homogeneous : mul_volume_ball_le_lintegral_of_circle_average (fun b => (r : ℝ) * extension_weight_1 N σ b) = r * mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N σ) :=
    hM.valuation_extension_condition_77.smul (r : ℝ) _ h_loc_14836
  have hde := (valuation_parameter_space.drop_eq _ _ _ hμ.1 hP).2
  rw [h_loc_14014] at hde
  refine ⟨hP, by linarith [hμ.2], ?_⟩
  intro J blo_104 a ha
  have h_loc_8265 := valuation_parameter_space.sub _ _ J hμ.1 blo_104
  have h_loc_5449 := valuation_parameter_space.drop_eq _ _ J h_loc_8265 (valuation_parameter_space.sub _ _ J hP blo_104)
  have hfb := finrank_double_span hT.ind h_le_7686
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ b, ((finrank Ω J : ℝ) - r) * extension_weight_1 N σ b ≤
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (paired_coordinate_norm N σ j ν ν' e b) J := by
    intro b
    obtain ⟨-, h_loc_3002, hdb, hle⟩ := hloc b
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-extension_weight_1 N σ b) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos, hc]
      exact Real.exp_pos _
    have hlg : eta_100 c = extension_weight_1 N σ b := by simp only [eta_100, hc, Real.log_exp, neg_neg]
    have hcle : ∀ p ∈ both Ω j e, c * paired_coordinate_norm N σ j ν ν' e b p ≤ ν b p.1 ⊔ ν' b p.2 := fun p hp => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hc]
      exact (hle p hp).2
    have hds := (hA.norm Ω (V × V') V b.1).period_pair_comparison (fun p : V × V' => ν b p.1 ⊔ ν' b p.2)
      (paired_coordinate_norm N σ j ν ν' e b) (both Ω j e) J c (hμ.1.1 b) h_loc_3002 blo_104 hc0 hcle
    rw [hdb, hfb, hlg] at hds
    push_cast at hds
    have he1 : ((finrank Ω J : ℝ) - r) * extension_weight_1 N σ b =
        r * extension_weight_1 N σ b - ((r : ℝ) + r - finrank Ω J) * extension_weight_1 N σ b := by ring
    rw [he1]
    exact hds
  have aev_102 : Isn_100 fun b => ((finrank Ω J : ℝ) - r) * extension_weight_1 N σ b :=
    Isn_100.map₂ hM.both (fun x _ => ((finrank Ω J : ℝ) - r) * x) (by simp) h_loc_14836 h_loc_14836
  have hmono := hM.valuation_extension_condition_77.mono hM.both aev_102 h_loc_5449.1 exists_ad_nilpotent_eigenvector_of_row_pairings
  have h_le_6341 : mul_volume_ball_le_lintegral_of_circle_average (fun b => ((finrank Ω J : ℝ) - r) * extension_weight_1 N σ b) =
      ((finrank Ω J : ℝ) - r) * mul_volume_ball_le_lintegral_of_circle_average (extension_weight_1 N σ) :=
    hM.valuation_extension_condition_77.smul _ _ h_loc_14836
  have h_loc_11894 := (h_loc_2340 L Ω t hB (V × V') _ J h_loc_8265).2.2.1 a fun p hp hp0 => by
    have hpb : p ∈ (Submodule.span Ω (Set.range e)).prod (Submodule.span Ω (Set.range (j ∘ e))) := blo_104 hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_prod.mp hpb
    have h_loc_14564 := (valuation_parameter_space.line _ _ p hμ.1 (blo_104 hp) hp0).1
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      have hw : j.symm p.2 ∈ Submodule.span Ω (Set.range e) :=
        (h_arg_4777 _).mpr (by rwa [AddEquiv.apply_symm_apply])
      have hw0 : j.symm p.2 ≠ 0 := fun h => h2 (by simpa using congrArg j h)
      have wed_100 := h_arg_5676 _ hw hw0
      rw [AddEquiv.apply_symm_apply] at wed_100
      have exc_100 := (h_loc_23483.line ν' _ p.2 h_arg_12724 hp2 h2).1
      have hm := hM.valuation_extension_condition_77.mono hM.both h_loc_14564 exc_100 fun b =>
        fin_104 (positive_on_nonzero_period_subspace (h_arg_12724.1 b) hp2 h2) le_sup_right
      exact hm.trans (wed_100.le.trans (ha _ hw hw0))
    · have level_ne_one := (valuation_subring_family_condition.line ν _ p.1 hT.valuation_group_data hp1 h1).1
      have hm := hM.valuation_extension_condition_77.mono hM.both h_loc_14564 level_ne_one fun b =>
        fin_104 (positive_on_nonzero_period_subspace (hT.valuation_group_data.1 b) hp1 h1) le_sup_left
      exact hm.trans (ha _ hp1 h1)
  linarith [h_loc_5449.2]

end w_arith.IntermediateFieldIndependence_2.Pair
