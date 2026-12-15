import P.CoefficientBoundOfAlgebraicIndependenc_M87277

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

namespace ValuationSubmodule

open Module
open scoped NNReal

section Local
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem exists_valued_family_expansion (h : PeriodPairCorrespondence b ν W) {v : V} (wed_100 : v ∈ W) :
    ∃ (r : ℕ) (e : Fin r → V) (a : Fin r → Ω), valued_family_condition b ν e ∧ ∑ i, a i • e i = v := by
  obtain ⟨r, e, hs, he⟩ := h
  rw [← hs] at wed_100
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 wed_100
  exact ⟨r, e, a, he, ha⟩

theorem valuation_smul_of_correspondence (h : PeriodPairCorrespondence b ν W) {v : V} (wed_100 : v ∈ W) (c : Ω) : ν (c • v) = b c * ν v := by
  obtain ⟨r, e, a, he, rfl⟩ := exists_valued_family_expansion h wed_100
  have h1 := he fun i => c * a i
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [h1, he, NNReal.mul_finset_sup]
  simp only [map_mul]

theorem integral_frame_root_estimate (h : PeriodPairCorrespondence b ν W) {v : V} (wed_100 : v ∈ W) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨r, e, a, he, rfl⟩ := exists_valued_family_expansion h wed_100
  rw [he] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hi := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [h0] at hi
    exact b.zero_iff.1 (le_zero_iff.1 hi)
  simp [ha]

end Local

theorem ratio_multiplier_antitone {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : eta_100 y ≤ eta_100 x := by
  unfold eta_100
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem projection_coloring_mono {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hm : ValuationActionHypotheses L t)
    {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) (hψ : Isn_100 ψ) (h : ∀ b, φ b ≤ ψ b) : mul_volume_ball_le_lintegral_of_circle_average φ ≤ mul_volume_ball_le_lintegral_of_circle_average ψ := by
  have hd : Isn_100 fun b => ψ b - φ b := hm.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have e : ψ = (fun b => ψ b - φ b) + φ := funext fun b => by simp
  rw [e, hm.valuation_extension_condition_77.add _ _ hd hφ]
  have := hm.valuation_extension_condition_77.nonneg _ hd fun b => sub_nonneg.2 (h b)
  linarith

end ValuationSubmodule

open Module ValuationSubmodule
open scoped NNReal

theorem analytic_regularity_condition_holds_2 : analytic_regularity_condition_2 := by
  unfold analytic_regularity_condition_2 meromorphic_derivative_condition
  intro hA L Ω _ _ _ t ht V _ _ ν W l φ hW hl hφ
  have hm := hA.mean L Ω t ht
  have hd := hA.degree L Ω t ht V Ω Ω
  have h_loc_6300 := hA.degree L Ω t ht Ω Ω Ω
  have h1 : (1 : Ω) ∈ W.map l := by
    obtain ⟨v, wed_100, hlv⟩ := hl
    exact Submodule.mem_map.2 ⟨(l v)⁻¹ • v, W.smul_mem _ wed_100, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hq : ∀ b : AbsoluteValueExtensionPoint L t, ∃ v ∈ W, l v = 1 ∧ ν b v = exists_factor_cyclic_quotient (ν b) l W 1 := fun b =>
    ((hA.norm Ω V Ω b.1).period_pair_map (ν b) l W (hW.1 b)).2 1 h1
  have h_le_7927 : ∀ (b : AbsoluteValueExtensionPoint L t) v, v ∈ W → l v ≠ 0 → exists_factor_cyclic_quotient (ν b) l W 1 * b.1 (l v) ≤ ν b v := by
    intro b v wed_100 hlv
    have hb : b.1 (l v) ≠ 0 := fun h0 => hlv (b.1.zero_iff.1 h0)
    have hle : exists_factor_cyclic_quotient (ν b) l W 1 ≤ ν b ((l v)⁻¹ • v) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, W.smul_mem _ wed_100, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv], rfl⟩
    rw [valuation_smul_of_correspondence (hW.1 b) wed_100, map_inv₀] at hle
    calc exists_factor_cyclic_quotient (ν b) l W 1 * b.1 (l v) ≤ (b.1 (l v))⁻¹ * ν b v * b.1 (l v) := by gcongr
      _ = ν b v := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have h_mem_1226 : ∀ b : AbsoluteValueExtensionPoint L t, 0 < exists_factor_cyclic_quotient (ν b) l W 1 := fun b => by
    obtain ⟨v, wed_100, hlv, he⟩ := hq b
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [← he] at h0
    have := integral_frame_root_estimate (hW.1 b) wed_100 h0
    simp [this] at hlv
  have h_loc_24405 : ∀ b : AbsoluteValueExtensionPoint L t, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) → φ b ≤ exists_factor_cyclic_quotient (ν b) l W 1 := by
    intro b h
    obtain ⟨v, wed_100, hlv, he⟩ := hq b
    have := h v wed_100
    rwa [hlv, map_one, one_mul, he] at this
  have h_loc_7009 : ∀ b : AbsoluteValueExtensionPoint L t, (∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) → exists_factor_cyclic_quotient (ν b) l W 1 ≤ φ b := by
    rintro b ⟨v, wed_100, hlv, height_linear_forms_le⟩
    have hb : 0 < b.1 (l v) := pos_iff_ne_zero.2 fun h0 => hlv (b.1.zero_iff.1 h0)
    exact le_of_mul_le_mul_right ((h_le_7927 b v wed_100 hlv).trans (height_linear_forms_le.trans_eq (mul_comm _ _))) hb
  have hQ := hd.derivation_ratio_eq_shift ν l W hW
  have h_loc_17868 := h_loc_6300.line (fun b => exists_factor_cyclic_quotient (ν b) l W) (W.map l) 1 hQ.1 h1 one_ne_zero
  have htop : W.map l = Ω ∙ (1 : Ω) :=
    le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have exists_weighted_homogeneous_monic_relation : weighted_subspace_height ν W - weighted_subspace_height ν (W ⊓ LinearMap.ker l) = mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (exists_factor_cyclic_quotient (ν b) l W 1) := by
    rw [← hQ.2, htop, h_loc_17868.2]
    rfl
  refine ⟨fun h => ?_, fun hS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : (fun b => eta_100 (φ b)) = fun b => eta_100 (exists_factor_cyclic_quotient (ν b) l W 1) :=
      funext fun b => congrArg eta_100 (le_antisymm (h_loc_24405 b (h b).1) (h_loc_7009 b (h b).2))
    rw [e]
    exact h_loc_17868.1
  · rw [exists_weighted_homogeneous_monic_relation]
    exact projection_coloring_mono hm h_loc_17868.1 hS fun b => ratio_multiplier_antitone (pos_iff_ne_zero.2 (hφ b)) (h_loc_24405 b (h b))
  · rw [exists_weighted_homogeneous_monic_relation]
    exact projection_coloring_mono hm hS h_loc_17868.1 fun b => ratio_multiplier_antitone (h_mem_1226 b) (h_loc_7009 b (h b))

end w_arith.IntermediateFieldIndependence_2.Height
