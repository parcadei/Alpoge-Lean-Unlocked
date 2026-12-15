import Mathlib
import P.ExistsColumnChoiceForDetProduct_M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set

theorem EffectiveFiberHypotheses.flat_bound_of_surjective_tests {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set X}
    {H : X → V} {v d : V} {a b c : ℝ} {σ σ' : ℝ → X} (h : Lift U H v d a b σ) (h' : Lift U H v d b c σ')
    (e : σ b = σ' b) : Lift U H v d a c fun t => if t ≤ b then σ t else σ' t :=
  ⟨((h.1.congr fun t ht => if_pos ht.2).union_of_isClosed (h'.1.congr fun t ht => by
      rcases ht.1.eq_or_lt with rfl | h1
      exacts [(if_pos le_rfl).trans e, if_neg h1.not_ge]) isClosed_Icc isClosed_Icc).mono
    Icc_subset_Icc_union_Icc, fun t ht => by
      beta_reduce
      split_ifs with h1
      exacts [h.2 t ⟨ht.1, h1⟩, h'.2 t ⟨le_of_not_ge h1, ht.2⟩]⟩

theorem effective_fiber_hypotheses_of_bounds : coordinate_field → differentiability_condition_46 → differential_continuity_condition_1 → EffectiveFiberHypotheses := by
  classical
  intro shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq matrix_norm_estimate_1 X V _ _ _ _ _ _ C M b ξ F u E hN hC hF hL hE
  obtain ⟨ρ, r1, -, r2⟩ := hN.homogeneous_dehomogenization_bound
  have add_le_mul_add_div := (shifted_commutator_sandwich_eq_zero X C).1 hN.smooth ℝ M ρ (((shifted_commutator_sandwich_eq_zero X C).2.2.2.2.1 M ρ).2 r1)
  obtain ⟨mul_106, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := scaled_product_le_scaled_sq X _ _ _ hL
  obtain ⟨ε, hε, hs⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection E E.finite_toSet.isCompact fun x hx => (hE x hx).1
  obtain ⟨R₀, hR₀⟩ := (E.finite_toSet.image ρ).bddAbove
  obtain ⟨R, -, -, h1⟩ := matrix_norm_estimate_1 X _ _ _ ρ R₀ E Subtype.val (fun _ => (0, 1)) hL add_le_mul_add_div r2
    fun x => ⟨(hE x x.2).1, hR₀ ⟨x, x.2, rfl⟩, by simp⟩
  have h2 : ∀ x : E, ∃ c σ, u x < c ∧ Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (u x - ε / 2) c σ ∧
      σ (u x) = x ∧ is_regular_within_at C.U (fun x => (F x, ρ x - R)) (σ c) := fun x => by
    obtain ⟨τ, σ, h2, h3, h4, h5, ζ, abv_100, h7⟩ := h1 x
    obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := hs x x.2
    rw [(hE x x.2).2] at s1 s2 mul_vec_eq_zero_of_det_ne_zero h3
    have h_loc_9582 : ∀ t ∈ Icc (u x - ε / 2) (u x), ((0, t) : V × ℝ) ∈ ball (0, u x) ε := fun t ht => by
      rw [mem_ball, dist_prod_same_left, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h_loc_102 : ∀ t ∈ Icc (u x) (u x + τ), t - u x ∈ Icc 0 τ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨u x + τ, _, by linarith, EffectiveFiberHypotheses.flat_bound_of_surjective_tests (σ := fun t => s (0, t)) (σ' := fun t => σ (t - u x))
      ⟨s1.comp (by fun_prop) h_loc_9582, fun t ht => by simpa using mul_vec_eq_zero_of_det_ne_zero _ (h_loc_9582 t ht)⟩
      ⟨h3.1.comp (by fun_prop) h_loc_102, fun t ht => by simpa using h3.2 _ (h_loc_102 t ht)⟩ (by simp [s2, h4]),
      (if_pos le_rfl).trans s2, ?_⟩
    rw [if_neg (by linarith), add_sub_cancel_left]
    obtain ⟨hlo_156, h_loc_5274⟩ := h3.2 τ ⟨h2.le, le_rfl⟩
    have h12 := hL.1.mem_nhds hlo_156
    have h13 := hL.2.2 _ hlo_156
    refine ⟨hlo_156, Prod.ext (by simpa using congrArg Prod.fst h_loc_5274) (sub_eq_zero.2 h5), ?_⟩
    rw [(((hL.2.1.differentiableOn one_ne_zero).hasFDerivAt h12).fst.prodMk
      (((add_le_mul_add_div.differentiableOn one_ne_zero).hasFDerivAt h12).sub_const R)).fderiv]
    generalize fderiv ℝ (fun x => (F x, u x)) (σ τ) = L at abv_100 h13
    have h_le_3817 : Function.Injective (((ContinuousLinearMap.fst ℝ V ℝ).comp L).prod (fderiv ℝ ρ (σ τ))) :=
      (injective_iff_map_eq_zero _).2 fun η h => by
        have h_le_3817 : η = (L η).2 • ζ := h13.1 (Prod.ext (by simpa [abv_100] using congrArg Prod.fst h) (by simp [abv_100]))
        have h_lt_190 : fderiv ℝ ρ (σ τ) η = 0 := congrArg Prod.snd h
        rw [h_le_3817, map_smul, smul_eq_zero_iff_left h7] at h_lt_190
        rw [h_le_3817, h_lt_190, zero_smul]
    exact ⟨h_le_3817, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.ofBijective L.toLinearMap h13).finrank_eq (f := ContinuousLinearMap.toLinearMap _)).1 h_le_3817⟩
  choose c σ h3 h4 h5 abv_100 using h2
  let Z := Finset.univ.image fun x => σ x (c x)
  choose x x1 deformed_anticommutator using fun z : Z => Finset.exists_min_image (Finset.univ.filter fun x => σ x (c x) = z)
    (fun x => u x) (by simpa [Z, Finset.filter_nonempty_iff] using Finset.mem_image.1 z.2)
  refine ⟨Z.card, _, _, fun j => σ (x (Z.equivFin.symm j)), hC _ _ (fun l => ?_) Z
    (Finset.forall_mem_image.2 fun x _ => abv_100 x), fun j => h4 _, fun y hy => ?_⟩
  · refine .congr (fun y _ => ?_) ((hF (l.comp (.inl ℝ V ℝ))).add (zero_add M ▸ (GeneratedDegreeBound.const (l (0, 1))).mul
      (r1.add ((GeneratedDegreeBound.const (-R)).mono M.zero_le))))
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ContinuousLinearMap.comp_apply, ← map_add]
    simp [sub_eq_add_neg]
  · let z : Z := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨y, hy⟩)⟩
    have h7 := deformed_anticommutator z ⟨y, hy⟩ (by simp [z])
    have h_loc_9582 : σ (x z) (c (x z)) = σ ⟨y, hy⟩ (c ⟨y, hy⟩) := (Finset.mem_filter.1 (x1 z)).2
    have h_loc_102 : ∀ x, u (σ x (c x)) = c x := fun x => by
      simpa using congrArg Prod.snd ((h4 x).2 _ ⟨by linarith [h3 x], le_rfl⟩).2
    have hlo_156 : c ⟨y, hy⟩ = c (x z) := by rw [← h_loc_102, ← h_loc_9582, h_loc_102]
    have h_loc_5274 := h3 ⟨y, hy⟩
    have h12 := h4 ⟨y, hy⟩
    rw [hlo_156] at h_loc_9582 h_loc_5274 h12
    have h13 : Icc (u y - ε / 2) (c (x z)) ⊆ Icc (u (x z) - ε / 2) _ := Icc_subset_Icc_left (by linarith)
    refine ⟨Z.equivFin z, u y, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨⟨by linarith, h_loc_5274⟩, (mul_106 _ _ _ _ ((h4 _).1.mono h13) h12.1 (fun t ht => ⟨((h4 _).2 t (h13 ht)).1,
      (h12.2 t ht).1, ((h4 _).2 t (h13 ht)).2.trans (h12.2 t ht).2.symm⟩) ⟨_, ⟨by linarith, le_rfl⟩, h_loc_9582⟩ _
      ⟨by linarith, h_loc_5274.le⟩).trans (h5 ⟨y, hy⟩)⟩

end ContinuousDifferentiability_1.K
