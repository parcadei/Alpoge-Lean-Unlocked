import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open IntermediateField
open scoped Classical NNReal

noncomputable def h_arg_2645.conj {Ω : Type} [Field Ω] (γ : Ω ≃+* Ω) (d : Derivation ℤ Ω Ω) : Derivation ℤ Ω Ω :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun c => γ.symm (d (γ c)), map_zero' := by simp, map_add' := by simp }) fun a b => by simp

theorem integral_matrix_criterion_6 : boundary_flag_growth_of_matrix_lifting := by
  intro ad nm pa ld coordinate_evaluation_condition ib L Ω F _ _ _ _ _ _ t ht hg C b d a ha hd q hq
  rcases hd with hd | ⟨hG, hL, hN⟩
  · obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
    exact (coordinate_evaluation_condition L Ω F t ht hg C.X b S M hM d a hd ha q hq).1
  obtain ⟨r, e, he, hon, hinv⟩ := ib L Ω F t ht hg C b hG
  obtain ⟨S, M, hM, hS, -⟩ := hG
  obtain ⟨lift, θ, hθ, -, -, move⟩ := pa Ω F C.X
  obtain ⟨u0, ⟨w, h_loc_12717, hw⟩, scaled_ball_mean_le_integral⟩ := (ad.mean L Ω t ht).eventually_norm_sub_fderiv_le_second_variable C.N b
  have wei_121 : w ≠ 0 := fun h => by simp [← hw, h, eta_100] at u0
  have h_ne_zero_471 : b.1 w ≠ 0 := by simpa using wei_121
  have tez_100 : b.1 w < 1 := (ratio_multiplier_pos_iff h_ne_zero_471).1 (hw ▸ u0)
  have log : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (algebraMap L Ω c) = 0) → b.1 (δ w) ≤ b.1 w → valuation_derivation_compatible b.1 δ :=
    fun δ h h' => (ld L Ω t ht b δ w (fun c => ⟨0, by simp [h]⟩) wei_121 tez_100 h').1
  have zero : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (algebraMap L Ω c) = 0) → δ w = 0 → ∀ c, δ c = 0 := by
    intro δ h h' c
    by_contra hc
    have c0 : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using fun e : c = 0 => hc (by simp [e]))
    have := log ((c / w / δ c) • δ) (by simp [h]) (by simp [h']) c
    rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc, map_div₀,
      div_le_iff₀ (pos_iff_ne_zero.2 h_ne_zero_471)] at this
    exact absurd (mul_lt_of_lt_one_right c0 tez_100) (not_lt.2 this)
  have em : ∀ i, e i ∈ C.X.R 2 0 := fun i => he ▸ Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ i, b.1 (θ d ⟨e i, em i⟩) ≤ 1 := by
    intro i
    by_cases h0 : d w = 0
    · rw [show d = 0 from Derivation.ext (zero d hL h0)]
      simp
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (w / d w) • d := ⟨_, rfl⟩
    have h_loc_20475 : ∀ c, δ (algebraMap L Ω c) = 0 := by simp [hδ, hL]
    have h_loc_3031 : δ w = w := by simp [hδ, h0]
    obtain ⟨a', ⟨ha', -⟩, -⟩ := lift δ 0
    have lt := (coordinate_evaluation_condition L Ω F t ht hg C.X b S M hM δ a' (log δ h_loc_20475 (by rw [h_loc_3031])) ha' _ (em i)).2
      (fun c => by simp [h_loc_20475]) hS ((unit_norm_and_coeff_le hon).1 i).le
    rw [hθ δ a' ha' ⟨e i, em i⟩] at lt
    have mem : θ δ ⟨e i, em i⟩ ∈ C.N.1 := by
      have := ht.char
      have := ht.closed
      have := ht.alg
      have : CharZero C.N.1 := charZero_of_injective_algebraMap (algebraMap L C.N.1).injective
      have : Algebra.IsAlgebraic C.N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) _
      have : IsAlgClosure C.N.1 Ω := ⟨inferInstance, inferInstance⟩
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C.N.1) (θ δ ⟨e i, em i⟩)).2 fun γ => by
        refine (move (C.ρ γ) γ.toRingEquiv (C.map_aeval_eq_aeval_map_of_compatible γ) δ δ (fun c => ?_) _ _ (by simp [hinv, C.fix, C.X.hD])).symm
        have h_loc_23309 : γ w = w := γ.commutes ⟨w, h_loc_12717⟩
        have h_loc_17482 : ∀ c, γ (algebraMap L Ω c) = algebraMap L Ω c := fun c => γ.commutes (algebraMap L C.N.1 c)
        have := zero (h_arg_2645.conj γ.toRingEquiv δ - δ) (fun c => by simp [h_arg_2645.conj, h_loc_17482, h_loc_20475])
          (by simpa [h_arg_2645.conj, h_loc_23309, h_loc_3031, sub_eq_zero] using γ.symm_apply_eq.2 h_loc_23309.symm) c
        exact γ.symm_apply_eq.1 (by simpa [h_arg_2645.conj, sub_eq_zero] using this)
      exact hy ▸ y.2
    have le : b.1 (θ δ ⟨e i, em i⟩) ≤ b.1 w := by
      by_cases z : b.1 (θ δ ⟨e i, em i⟩) = 0
      · simp [z]
      obtain ⟨m, hm⟩ := scaled_ball_mean_le_integral _ mem
      have m0 : (0 : ℝ) < m := (mul_pos_iff_of_pos_right u0).1 (hm ▸ (ratio_multiplier_pos_iff z).2 lt)
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast m0)
      rw [← multiplier_le_iff h_ne_zero_471 z, hm, hw]
      nlinarith
    rw [hδ, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_div₀, div_mul_eq_mul_div,
      div_le_iff₀ (pos_iff_ne_zero.2 (by simpa using h0))] at le
    exact (le_of_mul_le_mul_left le (pos_iff_ne_zero.2 h_ne_zero_471)).trans (hN w h_loc_12717 tez_100.le)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq)
  rw [hθ d a ha ⟨_, hq⟩, show (⟨_, hq⟩ : C.X.R 2 0) = ∑ i, c i • ⟨e i, em i⟩ from Subtype.ext (by simp), map_sum]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_right' (key i)).trans ((unit_norm_and_coeff_le hon).2 c i)

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
