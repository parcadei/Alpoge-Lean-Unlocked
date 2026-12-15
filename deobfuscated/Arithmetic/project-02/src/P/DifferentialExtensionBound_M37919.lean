import P.SeriesEquivMapSmul_M86866
import P.AnalyticPairDecompositionBound_M64413
import P.PlaneCoordinateInterpolation_M61981

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem differential_extension_bound : differential_span_condition := by
  intro cl admissible_polynomial_family_estimate pf sc nm sp eventually_one_le_weighted_norm_sq g k d N e C C' a y hg hd hM hb hy
  obtain ⟨hN, r, hr, hc, hC', Φ, hΦ, hiso⟩ := hM
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have exi_115 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s₀, hs₀⟩ := exi_115.exists
  have hμ : ∀ n : ℤ, ContinuousOn (fun s : ℂ => s ^ n) (ball 0 r \ {0}) := fun n =>
    continuousOn_id.zpow₀ n fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, μ = s ^ e ∧ (C (s ^ N)).OrderedFamilyIso (C' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hyp : ∀ s, plane_coordinate_condition (C s) a 0 (y s) := fun s φ f hφ hf => (hy s).2.2 φ f hφ (hf.trans (shift_zero_eq_value _ _))
  have hκ : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ^ (-e) ≠ 0 := fun s hs => zpow_ne_zero _ hs.2
  have line := differentiable_normalized_gap_family pf hk hg' hd hO ⟨s₀, hs₀⟩ (C := C') (G := (C' 0).card_mul_error_le)
    (fun s hs => (hC' s hs.1).symm) (fun j w => (hc j w).continuousOn.mono sdiff_subset)
    (continuous_on_rescaled_coeff (C := fun s => C (s ^ N)) hΦ (hμ e) a)
    (continuous_on_rescaled_coeff (C := fun s => C (s ^ N)) hΦ (hμ e) (0 : Fin (k + 1) → ℂ))
  have start : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∀ v : GaloisEquivariantPlaneData k d, plane_coordinate_condition (C' s)
      (tower_transform (Φ s) (s ^ e) k (shift (C (s ^ N)) k a))
      (tower_transform (Φ s) (s ^ e) (k + 1) (shift (C (s ^ N)) (k + 1) 0)) v →
        v.eval_weighted_homogeneous_scale (s ^ (-e)) = y (s ^ N) ∧ (monic_of_monic_specializations v.2).Separable := fun s hs v wed_100 => by
    obtain ⟨μ, hμ, hI⟩ := hI s hs
    have h := plane_coordinate_condition.ordered_family_jet_extension cl sc (hy _).1 (hC' s hs.1).2 hI hk hg' (hμ ▸ wed_100)
    have h₁ : v.eval_weighted_homogeneous_scale (s ^ (-e)) = y (s ^ N) := by
      rw [zpow_neg, ← hμ]
      exact plane_coordinate_condition.plane_interpolation_bound cl pf (hy _).1 hk hg' hd h (hyp _)
    refine ⟨h₁, (sc k d _ v (hκ s hs) hk).1.1 ?_⟩
    rw [h₁]
    exact (hy _).2.1.2
  obtain ⟨v₀, hv₀⟩ := line a
  have h₀ := (hv₀ s₀ hs₀ 0).2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  obtain ⟨b, u, hu, hcusp, height_linear_forms_le, hsep⟩ :=
    differentiable_laurent_family cl admissible_polynomial_family_estimate pf sp eventually_one_le_weighted_norm_sq hg hd hr hc hC' hb hs₀.1 h₀ (start s₀ hs₀ _ h₀).2
  obtain ⟨v, wed_100⟩ := line b
  refine ⟨u, ⟨hN, hu, fun p => (v p).eval_weighted_homogeneous_scale (p.1 ^ (-e)), ?_⟩, hcusp,
    (height_linear_forms_le 0 (mem_ball_self hr)).related_images_iff_integral cl admissible_polynomial_family_estimate nm (hC' 0 (mem_ball_self hr)).2 hk hg'⟩
  filter_upwards [exi_115, hsep] with s hs hsep
  have com_102 := (hC' s hs.1).2
  have hn : IsIntegrallyClosed (C' s).ring := (integrally_closed_iff_of_ordered_iso (hI s hs).choose_spec.2).1
    (((hyp _).related_images_iff_integral cl admissible_polynomial_family_estimate nm (hy _).1 hk hg').1 (hy _).2.1.1)
  have hnorm : ∀ l, ((v (s, l)).eval_weighted_homogeneous_scale (s ^ (-e))).RelatedMatrixImages := fun l =>
    (sc k d _ _ (hκ s hs) hk).2.1.2 (((wed_100 s hs l).2.related_images_iff_integral cl admissible_polynomial_family_estimate nm com_102 hk hg').2 hn)
  have h₀ := (wed_100 s hs 0).2
  have h₁ := (wed_100 s hs 1).2
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  refine ⟨fun l => ⟨continuous_weighted_evaluation ?_ (wed_100 s hs l).1, hnorm l⟩, ?_, (start s hs _ h₀).1, ?_,
    ((height_linear_forms_le s hs.1).related_images_iff_integral cl admissible_polynomial_family_estimate nm com_102 hk hg').2 hn, hsep⟩
  · exact ((hμ (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl
  · refine (plane_coordinate_interpolation_1 cl pf com_102 hk hg' hd (fun l => (wed_100 s hs l).2) (start s hs _ h₀).2).subset ?_
    exact fun l hl h => hl ⟨hnorm l, (sc k d _ _ (hκ s hs) hk).1.2 h⟩
  · rw [plane_coordinate_condition.plane_interpolation_bound cl pf com_102 hk hg' hd h₁ (height_linear_forms_le s hs.1)]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
