import P.AnalyticInterpolationOfHeightBound_M01273
import P.ExistsLipschitzRemainder_M83621

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem frames_exist : number_field_valuation_comparison_2 := by
  intro cl admissible_polynomial_family_estimate fl dl cusp_norm_bounds fa g k d C a u β φ f hk hg ⟨r, hr, hd, wed_100⟩ hφ hf
  have h₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp := (wed_100 0 h₀).2.2 φ f hφ hf
  have hA := admissible_polynomial_family_estimate.1 g _ (wed_100 0 h₀).2.1
  obtain ⟨⟨h, hh⟩, -, -, hlo_133⟩ := fl _ g k φ f hA hk hp.1 hp.2.1
  obtain ⟨χ, E, P, H, han, h_loc_107, hH⟩ :=
    analytic_interpolation_of_height_bound cl cusp_norm_bounds fa d h₀ hd (fun s hs => ⟨(wed_100 s hs).1, (wed_100 s hs).2.1⟩) hk hg a h
  have h_loc_13184 := (hH 0 h₀).2 φ f h (u 0) hφ hf (fun i => (h_loc_107 i).symm) hp
  refine ⟨fun z i => (∑ j, P i j (z.1, z.2.1) * z.2.2 ^ (j : ℕ)) / E (z.1, z.2.1), h,
    ⟨χ, (han (0, β) h₀).1.continuousAt, ?_, ?_⟩, fun w hw i => ?_⟩
  · obtain ⟨c, hc, h_ne_zero_817⟩ := (dl _ g k φ f hA hk hp.1 hp.2.1).2.2.1 _ h hp.2.2.2 hh
    refine ne_zero_of_eventually_sq_eq (χ := fun T => χ (0, T)) (specialization_monic (u 0).2).ne_zero hc
      ((han (0, β) h₀).1.continuousAt.comp (Continuous.prodMk_right (0 : ℂ)).continuousAt) ?_
    filter_upwards [(hlo_133 d (u 0) hp.2.2.1).1] with T hT
    obtain ⟨-, exists_weighted_homogeneous_monic_relation, hb⟩ := (hlo_133 d (u 0) hp.2.2.1).2 T
    rw [← h_ne_zero_817 T (ncard_fiber_eq_nat_degree hT exists_weighted_homogeneous_monic_relation (hb hT)), (h_loc_13184 T hT).1]
  · filter_upwards [isOpen_ball.mem_nhds h₀] with s hs
    obtain ⟨-, hC, mat_106⟩ := wed_100 s hs
    let φ' : (C s).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
    let f' : (C s).ring := ⟨(C s).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
    let h' : Fin k → (C s).ring := fun i => ⟨H s i, (hH s hs).1 i⟩
    have hp' := mat_106 φ' f' rfl rfl
    have key := (hH s hs).2 φ' f' h' (u s) rfl rfl (fun _ => rfl) hp'
    obtain ⟨⟨b', hb'⟩, -, -, h_loc_22972⟩ := fl _ g k φ' f' (admissible_polynomial_family_estimate.1 g _ hC) hk hp'.1 hp'.2.1
    have hbij := (h_loc_22972 d (u s) hp'.2.2.1).2
    have hx : ∀ T, ((u s).F T).Separable → ∀ x ∈ homogeneous_system_of_integral_extension φ' T, ∀ i,
        (∑ j, P i j (s, T) * x f' ^ (j : ℕ)) / E (s, T) = x (h' i) := fun T hT x hx i => by
      rw [← (key T hT).2.2 x hx i, mul_div_cancel_left₀ _ (key T hT).2.1]
    refine ⟨fun z hz => analytic_at_rational_system z.2 (han (s, z.1) hs).2.1 (han (s, z.1) hs).2.2 (key z.1 hz.2.1).2.1, ?_,
      fun T hT => ?_⟩
    · choose M hM using fun i => hb'.exists_lipschitz_remainder (h' i) β 1
      refine ⟨∑ i, |M i|, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      obtain ⟨x, h_loc_6446, hxz⟩ := ((hbij z.1).2.2 hz.2.1).surjOn
        (mem_rootSet.2 ⟨(hbij z.1).1.ne_zero, by simpa using hz.2.2⟩)
      have hxi := hx z.1 hz.2.1 x h_loc_6446 i
      simp only at hxz ⊢
      rw [← hxz, hxi]
      exact ((hM i x (h_loc_6446.symm ▸ hz.1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
    · rw [← (key T hT).1]
      exact matrix_of_root_evaluations hT ((hbij T).2.2 hT) h'
        (fun Y i => (∑ j, P i j (s, T) * Y ^ (j : ℕ)) / E (s, T)) (hx T hT)
  · simp only
    rw [← (h_loc_13184 _ hw).2.2 w rfl i, mul_div_cancel_left₀ _ (h_loc_13184 _ hw).2.1]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
