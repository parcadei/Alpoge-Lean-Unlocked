module

public import P.ContinuousMatrixCondition_M37677
public import P.PolynomialDegreeConditionHolds_M83496
public import P.RealMatrixCondition_M11308
public import P.PolynomialFactorConditionHolds_M15187

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

private lemma exists_finite_congruence_representatives {g : ℕ} (L : ℕ) (hL : 0 < L) :
    ∃ R : Finset (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ ρ ∈ R, ρ ∈ symplecticGroup (Fin g) ℤ) ∧
      ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∃ ρ ∈ R, matrix_congruence_condition_2 L (ρ * γ) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  set red := (Int.castRingHom (ZMod L)).mapMatrix (m := Fin g ⊕ Fin g) with h_loc_10644
  let pick : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod L) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun m =>
    if h : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m then h.choose else 0
  refine ⟨(Finset.univ.filter fun m => ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m).image pick,
    ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hρ
    have h := (Finset.mem_filter.1 hm).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec.1
  · intro γ hγ
    let γi : symplecticGroup (Fin g) ℤ := (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹
    have hinv : (γi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
      exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))
    have hex : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = red γi := ⟨γi, γi.2, rfl⟩
    refine ⟨pick (red γi), Finset.mem_image.2 ⟨red γi, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hex⟩, rfl⟩, ?_⟩
    have h_mem_2091 : red (pick (red γi)) = red γi := by
      simp only [pick, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have house_zero_2 : red (pick (red γi) * γ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, h_mem_2091, ← map_mul, hinv, map_one, sub_self]
    intro i j
    have := congrFun (congrFun house_zero_2 i) j
    simp only [h_loc_10644, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 this

private lemma siegel_of_period_matrix_bound {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hr : period_matrix_bound_2 c τ) : Siegel_1 τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.map_apply, star_trivial]
    rw [hs.apply i j]
  · intro x hx
    simp only [star_trivial]
    obtain ⟨h1, -, h3, -⟩ := hr
    have key := h3 x
    have hpos : 0 < c * ∑ i, (τ i i).im * x i ^ 2 := by
      apply mul_pos hc
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i => (τ i i).im * x i ^ 2)
        (fun i _ => mul_nonneg (hc.le.trans (h1 i)) (sq_nonneg _)) (Finset.mem_univ k))
      exact mul_pos (hc.trans_le (h1 k)) (by simpa using sq_pos_of_ne_zero hk)
    linarith

private lemma compact_period_matrix_set {g : ℕ} {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ period_matrix_bound_2 c τ ∧ ∑ i, (τ i i).im ≤ B} := by
  have h_loc_576 : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ period_matrix_bound_2 c τ ∧ ∑ i, (τ i i).im ≤ B} := by
    simp only [period_matrix_bound_2, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (h_loc_576 i i))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (h_loc_576 i j)).abs)
        ((Complex.continuous_im.comp (h_loc_576 i i)).min (Complex.continuous_im.comp (h_loc_576 j j)))
    · exact isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (h_loc_576 i i)).mul continuous_const))
        (continuous_const.dotProduct
          ((continuous_id.matrix_map Complex.continuous_im).matrix_mulVec continuous_const))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (h_loc_576 i j)).abs continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (h_loc_576 i i))
        continuous_const
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall (0 : ℂ) (1 / 2 + |B| / c)).of_isClosed_subset nonvanishing_on_closed_ball_of_frequently ?_
  rintro τ ⟨-, ⟨h1, h2, -, h4⟩, trace_bound_of_entry_bounds⟩ i - j -
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (τ k k).im ≤ |B| := by
    intro k
    refine le_trans ?_ (trace_bound_of_entry_bounds.trans (le_abs_self B))
    exact Finset.single_le_sum (f := fun i => (τ i i).im)
      (fun i _ => hc.le.trans (h1 i)) (Finset.mem_univ k)
  have has_fderiv_at_im_of_has_deriv_at : |(τ i j).im| ≤ |B| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h2 i j).trans ((min_le_left _ _).trans (hdiag i))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) has_fderiv_at_im_of_has_deriv_at)


private lemma continuous_on_siegel_transform {g : ℕ} (hA : siegel_transform_action_laws)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (siegel_transform γ) {τ : Matrix (Fin g) (Fin g) ℂ | Siegel_1 τ} := by
  intro τ hτ
  have dif_105 : IsUnit (period_matrix_action γ τ).det := (hA g γ hγ τ hτ).1
  have hnum : Continuous (siegel_matrix_transform γ) := by
    unfold siegel_matrix_transform
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hden : Continuous (period_matrix_action γ) := by
    unfold period_matrix_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (period_matrix_action γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (period_matrix_action γ τ).det := by
      have := NormedRing.inverse_continuousAt dif_105.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have : ContinuousAt (siegel_transform γ) τ := by
    unfold siegel_transform
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt


private lemma exists_positive_norm_lower_bound {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (hS : IsCompact S) {F : X → ι → ℂ} (hF : ContinuousOn F S)
    (eva_108 : ∀ x ∈ S, F x ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖F x‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x₀, hx₀, stable_subspace_of_commuting_span⟩ := hS.exists_isMinOn h (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, norm_pos_iff.2 (eva_108 x₀ hx₀), fun x hx => stable_subspace_of_commuting_span hx⟩

private lemma eval_rank_condition_polynomial {g M : ℕ} (x : Der_100 g M → ℂ)
    (T : Finset (Der_100 g M)) : eval x (rank_condition_polynomial_1 T) = ∏ c ∈ T, x c := by
  simp [rank_condition_polynomial_1]

private lemma theta_value_uniform_bounds {g M : ℕ} (hA : siegel_transform_action_laws)
    (h_loc_8922 : polynomial_factor_condition_6) (hM2 : 2 ∣ M) (hM : 0 < M) {c C δ : ℝ} (hδ : 0 < δ)
    (h_mem_1416 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
      (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
        ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {v : Der_100 g M → ℂ} {T : Finset (Der_100 g M)}
    (hT : admissible_rank_indices M T) (wed_100 : eval v (rank_condition_polynomial_1 T) ≠ 0) :
    ∃ B : ℝ, ∃ O ∈ nhds v, ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (s : ℂ)
      (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), Siegel_1 τ' →
      γ ∈ symplecticGroup (Fin g) ℤ → period_matrix_bound_2 c (siegel_transform γ τ') →
      s • period_coordinate_value M τ' ∈ O → ∑ i, ((siegel_transform γ τ') i i).im ≤ B := by
  set n := T.card with hn
  rw [eval_rank_condition_polynomial] at wed_100
  have h_loc_12792 : 0 < ‖∏ c ∈ T, v c‖ := norm_pos_iff.2 wed_100
  set η : ℝ := ‖∏ c ∈ T, v c‖ / (2 * (‖v‖ ^ n + 1)) with h_arg_14563
  have hη : 0 < η := by positivity
  refine ⟨-Real.log (η * δ ^ n / C) / δ,
    {x | η * ‖x‖ ^ n < ‖∏ c ∈ T, x c‖}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · show η * ‖v‖ ^ n < ‖∏ c ∈ T, v c‖
      rw [h_arg_14563, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 0 ≤ ‖v‖ ^ n := by positivity
      nlinarith
  · intro τ' s γ hτ' hγ h_loc_10644 hO
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, norm_mul, norm_smul, mul_pow, norm_prod] at hO
    rw [← hn] at hO
    have hs : 0 < ‖s‖ ^ n := by
      rcases (pow_nonneg (norm_nonneg s) n).lt_or_eq with h | h
      · exact h
      · rw [← h] at hO; simp at hO
    have h_loc_3471 : η * ‖period_coordinate_value M τ'‖ ^ n < ∏ c ∈ T, ‖period_coordinate_value M τ' c‖ := by
      have : ‖s‖ ^ n * (η * ‖period_coordinate_value M τ'‖ ^ n) < ‖s‖ ^ n * ∏ c ∈ T, ‖period_coordinate_value M τ' c‖ := by
        calc ‖s‖ ^ n * (η * ‖period_coordinate_value M τ'‖ ^ n)
            = η * (‖s‖ ^ n * ‖period_coordinate_value M τ'‖ ^ n) := by ring
          _ < _ := hO
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨π, ζ, hζ, h_loc_16457, complex_function_pairing⟩ := h_loc_8922 g M hM2 γ hγ
    obtain ⟨s₀, A, N, hs₀, -, hθ⟩ := complex_function_pairing τ' hτ'
    have h_ne_zero_1249 : ∀ c, period_coordinate_value M (siegel_transform γ τ') (π c) =
        s₀ * ζ c * period_coordinate_value M τ' c := by
      intro c
      have := hθ 0 c
      simpa [period_coordinate_value, theta_value_at_level, mulVec_zero] using this
    have h_loc_9076 : ∀ c, ‖ζ c‖ = 1 := fun c =>
      Complex.norm_eq_one_of_pow_eq_one (hζ c) (by positivity)
    have hnorm : ∀ c, ‖period_coordinate_value M (siegel_transform γ τ') (π c)‖ =
        ‖s₀‖ * ‖period_coordinate_value M τ' c‖ := by
      intro c; rw [h_ne_zero_1249, norm_mul, norm_mul, h_loc_9076, mul_one]
    have h_le_1139 := (hA g γ hγ τ' hτ').2.1
    obtain ⟨⟨c', hc'⟩, -, h_loc_1615⟩ := h_mem_1416 _ h_le_1139 h_loc_10644
    have hχ' := h_loc_1615 _ (h_loc_16457 T hT)
    rw [eval_rank_condition_polynomial, Finset.prod_map, norm_prod] at hχ'
    simp only [Equiv.toEmbedding_apply] at hχ'
    rw [Finset.prod_congr rfl (fun c _ => hnorm c), Finset.prod_mul_distrib, Finset.prod_const,
      ← hn] at hχ'
    have h_le_5794 : δ ≤ ‖s₀‖ * ‖period_coordinate_value M τ'‖ := by
      have h1 : ‖theta_value_at_level M (siegel_transform γ τ') c'‖ =
          ‖s₀‖ * ‖period_coordinate_value M τ' (π.symm c')‖ := by
        have := hnorm (π.symm c')
        rwa [Equiv.apply_symm_apply] at this
      calc δ ≤ _ := hc'
        _ = _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    have h_le_1979 : δ ^ n ≤ (‖s₀‖ * ‖period_coordinate_value M τ'‖) ^ n := pow_le_pow_left₀ hδ.le h_le_5794 n
    have h_lt_545 : 0 < ‖s₀‖ ^ n := pow_pos (norm_pos_iff.2 hs₀) n
    have hchain : η * δ ^ n < C * Real.exp (-(δ * ∑ i, ((siegel_transform γ τ') i i).im)) := by
      calc η * δ ^ n ≤ η * (‖s₀‖ ^ n * ‖period_coordinate_value M τ'‖ ^ n) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h_le_1979 hη.le
        _ = ‖s₀‖ ^ n * (η * ‖period_coordinate_value M τ'‖ ^ n) := by ring
        _ < ‖s₀‖ ^ n * ∏ c ∈ T, ‖period_coordinate_value M τ' c‖ := mul_lt_mul_of_pos_left h_loc_3471 h_lt_545
        _ ≤ _ := hχ'
    have h_lt_213 : 0 < C := by
      by_contra h
      replace h := not_lt.1 h
      have : C * Real.exp (-(δ * ∑ i, ((siegel_transform γ τ') i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      have : 0 < η * δ ^ n := by positivity
      linarith
    have hq : 0 < η * δ ^ n / C := by positivity
    have hlt : η * δ ^ n / C < Real.exp (-(δ * ∑ i, ((siegel_transform γ τ') i i).im)) := by
      rw [div_lt_iff₀ h_lt_213]; linarith
    have exh_100 := (Real.log_lt_iff_lt_exp hq).2 hlt
    rw [le_div_iff₀ hδ]
    linarith

private def extend_derivation_rank_1 {g M : ℕ} (K : ℕ) (hK : 0 < K) (c : Der_100 g M) :
    Der_100 g (M * K) :=
  (fun j => ⟨(c.1 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hK⟩,
    fun j => ⟨(c.2 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hK⟩)

private lemma theta_value_level_mul {g M K : ℕ} (hK : 0 < K)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : Der_100 g M) :
    the_102 (M * K) τ z (extend_derivation_rank_1 K hK c) = the_102 M τ z c := by
  have key : ∀ x : ℕ, ((x * K : ℕ) : ℂ) / ((M * K : ℕ) : ℂ) = (x : ℂ) / (M : ℂ) := by
    intro x
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    rw [mul_div_mul_right _ _ hK']
  simp only [the_102, extend_derivation_rank_1, key]

private lemma chart_compatible_level_mul {g M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c c' : Der_100 g M) :
    chart_compatible (M * K) M (extend_derivation_rank_1 K hK c) (extend_derivation_rank_1 K hK c') := by
  intro j
  rw [Nat.mul_div_cancel_left K hM]
  simp only [extend_derivation_rank_1]
  exact ⟨⟨((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ), by push_cast; ring⟩,
    ⟨((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ), by push_cast; ring⟩⟩

private lemma exists_reduced_siegel_matrix {g M : ℕ}
    (h_arg_1126 : matrix_group_generation_condition) (hA : siegel_transform_action_laws)
    (h_loc_11407 : uniformization_differentiability_condition) (hM : 0 < M) (hM2 : 2 ∣ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ ∈ symplecticGroup (Fin g) ℤ, matrix_congruence_condition_2 L δ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ A : Matrix (Fin g) (Fin g) ℂ,
        ∀ z : Fin g → ℂ, ∃ μ : ℂ, μ ≠ 0 ∧
          theta_coordinates M (siegel_transform δ τ) (A *ᵥ z) =
            μ • theta_coordinates M τ z := by
  have h_le_3343 : 2 ≤ M := Nat.le_of_dvd hM hM2
  obtain ⟨K, hK, hKM⟩ := h_arg_1126 g M h_le_3343
  refine ⟨M * K * M, by positivity, fun δ hδ hcong τ hτ => ?_⟩
  obtain ⟨ε, h_loc_4254, h_loc_20415⟩ := hKM (M * K) (by positivity) (dvd_mul_left K M) (dvd_mul_right M K)
    δ hδ hcong
  obtain ⟨A, h, -, hθ⟩ := h_loc_20415 τ hτ
  let c₀ : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  refine ⟨A, fun z => ?_⟩
  have weierstrass_root_parameters : theta_coordinates M (siegel_transform δ τ) (A *ᵥ z) =
      (h z * ε (extend_derivation_rank_1 K hK c₀)) • theta_coordinates M τ z := by
    funext c
    simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
    rw [← theta_value_level_mul hK, ← theta_value_level_mul hK τ z c,
      h_loc_4254 (extend_derivation_rank_1 K hK c₀) (extend_derivation_rank_1 K hK c)
        (chart_compatible_level_mul hM hK c₀ c)]
    exact hθ z (extend_derivation_rank_1 K hK c)
  refine ⟨h z * ε (extend_derivation_rank_1 K hK c₀), fun h0 => ?_, weierstrass_root_parameters⟩
  apply h_loc_11407 g M (siegel_transform δ τ) (A *ᵥ z) hM hM2 (hA g δ hδ τ hτ).2.1
  rw [weierstrass_root_parameters, h0, zero_smul]

private lemma exists_real_period_coordinates_1 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (z : Fin g → ℂ) : ∃ a b : Fin g → ℝ,
      z = τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) := by
  set Y := τ.map Complex.im with h_loc_21456
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hτ.2.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ fun j => (z j).im with h_loc_17518
  have ha : Y *ᵥ a = fun j => (z j).im := by
    rw [h_loc_17518, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨a, fun j => (z j).re - ∑ k, (τ j k).re * a k, ?_⟩
  funext i
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum]
  · have := congrFun ha i
    simp only [h_loc_21456, mulVec, dotProduct, Matrix.map_apply] at this
    simp [mulVec, dotProduct, Complex.im_sum, this]

private lemma theta_coordinates_projective_reduction {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (z : Fin g → ℂ) :
    ∃ a b : Fin g → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) M) ∧ (∀ j, b j ∈ Set.Icc (0 : ℝ) M) ∧
      ∃ μ : ℂ, μ ≠ 0 ∧ theta_coordinates M τ z =
        μ • theta_coordinates M τ (τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ)) := by
  obtain ⟨a₀, b₀, hz⟩ := exists_real_period_coordinates_1 hτ z
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h_loc_10337 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have height_bound_scaled_monomial : ∀ x : ℝ, x - M * ⌊x / M⌋ ∈ Set.Icc (0 : ℝ) M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hM'] at h1
    rw [div_lt_iff₀ hM'] at h2
    constructor <;> nlinarith
  set p : Fin g → ℤ := fun j => ⌊a₀ j / M⌋ with hp
  set q : Fin g → ℤ := fun j => ⌊b₀ j / M⌋ with hq
  set a : Fin g → ℝ := fun j => a₀ j - M * p j with ha
  set b : Fin g → ℝ := fun j => b₀ j - M * q j with hb
  set w : Fin g → ℂ := τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
  set P : Fin g → ℤ := fun j => (M : ℤ) * p j with hP
  set Q : Fin g → ℤ := fun j => (M : ℤ) * q j with hQ
  have hzw : z = w + weierstrass_uniformization_point τ P Q := by
    rw [hz]
    funext i
    simp only [hw, weierstrass_uniformization_point, ha, hb, hP, hQ, mulVec, dotProduct, Pi.add_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨a, b, fun j => height_bound_scaled_monomial _, fun j => height_bound_scaled_monomial _,
    Complex.exp (-(Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (P j : ℂ))) -
      2 * Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ w)), Complex.exp_ne_zero _, ?_⟩
  funext c
  simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [hzw, real_matrix_condition_1 g M τ w P Q c hτ.1]
  congr 1
  have h1 : (fun j => (P j : ℂ)) ⬝ᵥ (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) =
      (fun j => (P j : ℂ)) ⬝ᵥ w + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hP]
    push_cast
    field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (Q j : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  push_cast
  ring



private lemma norm_scalar_le_div {ι : Type*} [Fintype ι] {s : ℂ} {v : ι → ℂ} {m N : ℝ}
    (hm : 0 < m) (wed_100 : m ≤ ‖v‖) (h : ‖s • v‖ ≤ N) : ‖s‖ ≤ N / m := by
  rw [norm_smul] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg s]

private lemma period_norm_le_paired_theta_norm {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖s • period_coordinate_value M τ‖ ≤ ‖paired_theta_evaluation M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (paired_theta_evaluation M τ z s r) (Sum.inl c)

private lemma theta_norm_le_paired_theta_norm {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖r • theta_coordinates M τ z‖ ≤ ‖paired_theta_evaluation M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (paired_theta_evaluation M τ z s r) (Sum.inr c)

theorem matrix_continuity_of_differentiability (h_arg_9446 : continuous_matrix_condition_2)
    (h_arg_1126 : matrix_group_generation_condition) (h_loc_11407 : uniformization_differentiability_condition) :
    matrix_continuity_hypothesis := by
  have hA : siegel_transform_action_laws := matrix_group_condition_holds
  have h_loc_9872 : multivariate_polynomial_condition_70 := polynomial_condition_of_matrix_condition matrix_group_condition_holds
    polynomial_degree_condition_holds complex_matrix_property_1 polynomial_degree_condition_holds_9
  intro g
  obtain ⟨c, hc, h_loc_10644⟩ := h_loc_9872 g
  obtain ⟨M₁, hM₁⟩ := multivariate_relation g c hc
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM height_ratio_le τ z₀ hτ _ => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) height_ratio_le
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h_le_434 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM height_ratio_le
    omega
  obtain ⟨C, δ, hδ, h_mem_1416⟩ := hM₁ M h_le_434
  obtain ⟨T, hT, hχ⟩ := polynomial_degree_condition_holds_4 g M hM h4 τ hτ
  obtain ⟨B, O₁, h_loc_11790, hB⟩ :=
    theta_value_uniform_bounds hA polynomial_factor_condition_holds_1 h2 hM hδ h_mem_1416 hT hχ
  obtain ⟨L, hL, h_mem_2305⟩ := exists_reduced_siegel_matrix (g := g) h_arg_1126 hA h_loc_11407 hM h2
  obtain ⟨R, h_arg_7065, h_arg_2209⟩ := exists_finite_congruence_representatives (g := g) L hL
  set S₀ := {σ : Matrix (Fin g) (Fin g) ℂ | σ.IsSymm ∧ period_matrix_bound_2 c σ ∧
    ∑ i, (σ i i).im ≤ B} with h_arg_7666
  have h_loc_5334 : IsCompact S₀ := compact_period_matrix_set hc B
  have h_mem_2240 : ∀ σ ∈ S₀, Siegel_1 σ := fun σ hσ => siegel_of_period_matrix_bound hc hσ.1 hσ.2.1
  set h_loc_7049 := ⋃ ρ ∈ R, siegel_transform ρ '' S₀ with h_arg_11639
  have h_loc_24555 : IsCompact h_loc_7049 := R.isCompact_biUnion fun ρ hρ =>
    h_loc_5334.image_of_continuousOn ((continuous_on_siegel_transform hA (h_arg_7065 ρ hρ)).mono h_mem_2240)
  have h_mem_343 : ∀ σ ∈ h_loc_7049, Siegel_1 σ := by
    intro σ hσ
    obtain ⟨ρ, hρ, σ₀, h_ne_zero_819, rfl⟩ := Set.mem_iUnion₂.1 hσ
    exact (hA g ρ (h_arg_7065 ρ hρ) σ₀ (h_mem_2240 σ₀ h_ne_zero_819)).2.1
  set coordinate_lattice_pair : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) :=
    (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) × (Fin g → ℝ) =>
      (q.1, q.1 *ᵥ (fun j => (q.2.1 j : ℂ)) + fun j => (q.2.2 j : ℂ))) ''
      (h_loc_7049 ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M)) with h_arg_5266
  have h_le_7426 : IsCompact coordinate_lattice_pair := by
    refine (h_loc_24555.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))).image ?_
    refine continuous_fst.prodMk ((continuous_fst.matrix_mulVec ?_).add ?_)
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have h_subset_69 : coordinate_lattice_pair ⊆ {p | Siegel_1 p.1} := by
    rintro _ ⟨q, ⟨hq, -, -⟩, rfl⟩
    exact h_mem_343 _ hq
  have com_102 : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      paired_theta_evaluation M p.1 p.2 1 1) {p | Siegel_1 p.1} :=
    (h_arg_9446 g M).comp (by fun_prop : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (p.1, p.2, (1 : ℂ),   (1 : ℂ))).continuousOn fun p hp => hp
  have hF₁ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      period_coordinate_value M p.1) coordinate_lattice_pair :=
    ((continuous_pi fun c => continuous_apply (Sum.inl c)).comp_continuousOn
      (com_102.mono h_subset_69)).congr fun p _ => by funext c; simp [paired_theta_evaluation]
  have hF₂ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      theta_coordinates M p.1 p.2) coordinate_lattice_pair :=
    ((continuous_pi fun c => continuous_apply (Sum.inr c)).comp_continuousOn
      (com_102.mono h_subset_69)).congr fun p _ => by funext c; simp [paired_theta_evaluation, theta_coordinates]
  obtain ⟨m₁, hm₁, h_arg_13101⟩ := exists_positive_norm_lower_bound h_le_7426 hF₁ fun p hp =>
    h_loc_11407 g M p.1 0 hM h2 (h_subset_69 hp)
  obtain ⟨m₂, hm₂, h_arg_6620⟩ := exists_positive_norm_lower_bound h_le_7426 hF₂ fun p hp =>
    h_loc_11407 g M p.1 p.2 hM h2 (h_subset_69 hp)
  set p₀ := theta_coordinate_pair_1 M τ z₀ with hp₀
  refine ⟨(fun q : (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) × ℂ × ℂ =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) '' (coordinate_lattice_pair ×ˢ (Metric.closedBall 0 ((‖p₀‖ + 1) / m₁) ×ˢ
        Metric.closedBall 0 ((‖p₀‖ + 1) / m₂))), ?_, ?_,
    {x | (fun c => x (Sum.inl c)) ∈ O₁} ∩ Metric.ball p₀ 1, ?_, ?_⟩
  · exact (h_le_7426.prod (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact h_subset_69 hq
  · refine Filter.inter_mem ?_ (Metric.ball_mem_nhds _ one_pos)
    exact (continuous_pi fun c => continuous_apply (Sum.inl c)).continuousAt.preimage_mem_nhds
      h_loc_11790
  · intro τ' z s r hτ' hx
    have h1 : s • period_coordinate_value M τ' ∈ O₁ := hx.1
    have hxn : ‖paired_theta_evaluation M τ' z s r‖ < ‖p₀‖ + 1 := norm_lt_of_mem_ball hx.2
    obtain ⟨γ₀, h_loc_18427, h_arg_3657⟩ := h_loc_10644 τ' hτ'
    have h_mem_510 := hB τ' s γ₀ hτ' h_loc_18427 h_arg_3657 h1
    have h_mem_2051 : siegel_transform γ₀ τ' ∈ S₀ :=
      ⟨(hA g γ₀ h_loc_18427 τ' hτ').2.1.1, h_arg_3657, h_mem_510⟩
    obtain ⟨ρ, h_le_7878, hcong⟩ := h_arg_2209 γ₀ h_loc_18427
    have h_mem_1666 : ρ * γ₀ ∈ symplecticGroup (Fin g) ℤ := mul_mem (h_arg_7065 ρ h_le_7878) h_loc_18427
    have hact : siegel_transform (ρ * γ₀) τ' = siegel_transform ρ (siegel_transform γ₀ τ') :=
      (hA g γ₀ h_loc_18427 τ' hτ').2.2 ρ (h_arg_7065 ρ h_le_7878)
    have h_mem_1428 : siegel_transform (ρ * γ₀) τ' ∈ h_loc_7049 := by
      rw [hact]
      exact Set.mem_iUnion₂.2 ⟨ρ, h_le_7878, _, h_mem_2051, rfl⟩
    obtain ⟨A, h_loc_7099⟩ := h_mem_2305 (ρ * γ₀) h_mem_1666 hcong τ' hτ'
    obtain ⟨μ₀, hμ₀, h_ne_zero_1249⟩ := h_loc_7099 0
    obtain ⟨μ₁, hμ₁, h_loc_22105⟩ := h_loc_7099 z
    rw [mulVec_zero] at h_ne_zero_1249
    obtain ⟨a, b, ha, hb, μ₂, hμ₂, height_bound_scaled_monomial⟩ := theta_coordinates_projective_reduction hM (h_mem_343 _ h_mem_1428) (A *ᵥ z)
    set τ'' := siegel_transform (ρ * γ₀) τ' with h_loc_20515
    set w : Fin g → ℂ := τ'' *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
    have hwK : (τ'', w) ∈ coordinate_lattice_pair := ⟨(τ'', a, b), ⟨h_mem_1428, fun j _ => ha j, fun j _ => hb j⟩, rfl⟩
    have heq : paired_theta_evaluation M τ'' w (s * μ₀⁻¹) (r * μ₁⁻¹ * μ₂) = paired_theta_evaluation M τ' z s r := by
      funext x
      rcases x with c | c
      · have e := congrFun h_ne_zero_1249 c
        simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul] at e
        simp only [paired_theta_evaluation, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, period_coordinate_value,
          theta_value_at_level, e]
        field_simp
      · have e := congrFun h_loc_22105 c
        have e' := congrFun height_bound_scaled_monomial c
        simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul] at e e'
        simp only [paired_theta_evaluation, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc (r * μ₁⁻¹), ← e', e]
        field_simp
    refine ⟨(τ'', w, s * μ₀⁻¹, r * μ₁⁻¹ * μ₂), ⟨((τ'', w), s * μ₀⁻¹, r * μ₁⁻¹ * μ₂),
      ⟨hwK, ?_, ?_⟩, rfl⟩, heq⟩
    · rw [mem_closedBall_zero_iff]
      refine norm_scalar_le_div hm₁ (h_arg_13101 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact period_norm_le_paired_theta_norm τ'' w _ _
    · rw [mem_closedBall_zero_iff]
      refine norm_scalar_le_div hm₂ (h_arg_6620 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact theta_norm_le_paired_theta_norm τ'' w _ _

end w_arith.AbelianHeights_1
