module

public import P.PrimeResidueCondition_M38174
public import P.RealMatrixCondition_M11308
public import P.DifferentialIntegralConditionHolds_M75147

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex Filter Topology

variable {g : ℕ}

private def theta_summand_2 (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem theta_period_shift {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : Der_100 g M) :
    the_102 M τ (w + (M : ℂ) • weierstrass_uniformization_point τ a b) c =
      theta_summand_2 M a τ w * the_102 M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • weierstrass_uniformization_point τ a b = weierstrass_uniformization_point τ (M • a) (M • b) := by
    simp only [weierstrass_uniformization_point, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, real_matrix_condition_1 g M τ w _ _ c hτ, theta_summand_2, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem continuous_at_siegel_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ContinuousAt (siegel_action γ) τ := by
  have hden : Continuous (siegel_action_denominator γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (siegel_action_denominator γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (differential_integral_condition_holds g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (siegel_action_denominator γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem continuous_matrix_vector_term (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      theta_summand_2 M a x.1 x.2 := by
  unfold theta_summand_2
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem continuous_matrix_condition_8 : matrix_continuity_condition_8 := by
  intro hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 hX hC g
  obtain ⟨K, hK, h_mem_990⟩ := exists_common_matrix_level hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM height_ratio_le τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨h_loc_16948, bounded_complexity_polynomial_locus, s, r⟩ := p
  change Siegel_1 h_loc_16948 at hp
  have h_ne_209 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ height_ratio_le
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ height_ratio_le
  have h_loc_6092 : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ height_ratio_le
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h_ne_209
  have first_period_eq : M ≠ 0 := hM.ne'
  have h_loc_15793 : ∀ c, s * the_102 M h_loc_16948 0 c = the_102 M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [paired_theta_evaluation, theta_coordinate_pair_1, period_coordinate_value, theta_value_at_level] using this
  have h_loc_13279 : ∀ c, r * the_102 M h_loc_16948 bounded_complexity_polynomial_locus c = the_102 M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [paired_theta_evaluation, theta_coordinate_pair_1] using this
  let c₀ : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM h_ne_209 hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [theta_value_at_level]
    rw [← h_loc_15793 c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← h_loc_13279 c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, h_arg_4594⟩ := h_mem_990 M hM hKM h_loc_16948 τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, theta_value_at_level]
      rw [h_loc_15793 c]⟩
  obtain ⟨h_mem_216, A, h, h_loc_4254, hA, hh, hθ⟩ := hT M hM h_loc_6092 h_ne_209 γ hγ hcong
  have h_ne_zero_782 : ∀ τ', Siegel_1 τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (h_loc_16948, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (h_ne_zero_782 h_loc_16948 hp 0)
  have key : ∀ c, h_mem_216 c = e := by
    intro c
    obtain ⟨c', h_loc_19963, eva_108⟩ := hC g 2 M h_loc_16948 c le_rfl hM h_ne_209 hp
    rw [h_loc_4254 c c' h_loc_19963, he, eq_div_iff (h_ne_zero_782 h_loc_16948 hp 0)]
    simp only [theta_value_at_level] at eva_108
    apply mul_right_cancel₀ eva_108
    have := (hθ h_loc_16948 hp 0).2 c'
    rw [mulVec_zero, ← h_arg_4594] at this
    rw [h_loc_15793 c', this]
    ring
  have hθs : ∀ c, the_102 M τ (A h_loc_16948 *ᵥ bounded_complexity_polynomial_locus) c =
      h (h_loc_16948, bounded_complexity_polynomial_locus) * e / r * the_102 M τ z₀ c := by
    intro c
    have := (hθ h_loc_16948 hp bounded_complexity_polynomial_locus).2 c
    rw [← h_arg_4594, key c] at this
    rw [this, ← h_loc_13279 c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A h_loc_16948 *ᵥ bounded_complexity_polynomial_locus) hM2 hτ
    ⟨h (h_loc_16948, bounded_complexity_polynomial_locus) * e / r, div_ne_zero (mul_ne_zero (h_ne_zero_782 h_loc_16948 hp bounded_complexity_polynomial_locus) he0) hr,
      funext fun c => by
        simp only [theta_coordinates, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have h_loc_7890 : theta_summand_2 M a τ z₀ = h (h_loc_16948, bounded_complexity_polynomial_locus) * e / r := by
    have h₁ := hθs c₂
    rw [hab, theta_period_shift first_period_eq hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨h_arg_6223, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => siegel_action γ q.1 := ⟨_, rfl⟩
  obtain ⟨finite_of_separating_valuations, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • weierstrass_uniformization_point (h_arg_6223 q) a b := ⟨_, rfl⟩
  obtain ⟨fs, pairing_sub_left⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * theta_summand_2 M a (h_arg_6223 q) (finite_of_separating_valuations q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | Siegel_1 q.1} with h_loc_17124
  have hpS : (h_loc_16948, bounded_complexity_polynomial_locus, s, r) ∈ S := hp
  have h_loc_4505 : h_arg_6223 (h_loc_16948, bounded_complexity_polynomial_locus, s, r) = τ := by rw [hfτ, h_arg_4594]
  have mem_zero_locus_iff : finite_of_separating_valuations (h_loc_16948, bounded_complexity_polynomial_locus, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← h_arg_4594, hab, add_sub_cancel_right]
  have abs_sum_le_of_forall_le : fs (h_loc_16948, bounded_complexity_polynomial_locus, s, r) = 1 := by
    rw [pairing_sub_left]
    simp only
    rw [he]
    field_simp [h_ne_zero_782 h_loc_16948 hp 0]
  have vr : fr (h_loc_16948, bounded_complexity_polynomial_locus, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [h_loc_4505, mem_zero_locus_iff, h_loc_7890]
    field_simp [h_ne_zero_782 h_loc_16948 hp bounded_complexity_polynomial_locus]
  have card_ne_of_card_eq_succ : ContinuousWithinAt h_arg_6223 S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (h_loc_16948, bounded_complexity_polynomial_locus, s, r)) (continuous_at_siegel_action hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have isa_101 : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) :=
    (hA h_loc_16948 hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ContinuousWithinAt finite_of_separating_valuations S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (isa_101.prodMk continuous_snd.fst.continuousWithinAt)
    have h_loc_3002 : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => weierstrass_uniformization_point σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have h_cont_128 : ContinuousWithinAt (fun q => weierstrass_uniformization_point (h_arg_6223 q) a b) S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) :=
      h_loc_3002.continuousAt.comp_continuousWithinAt card_ne_of_card_eq_succ
    exact hmul.sub (h_cont_128.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (h_loc_16948, bounded_complexity_polynomial_locus, s, r))
      (hh (h_loc_16948, w (h_loc_16948, bounded_complexity_polynomial_locus, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) := by
    rw [pairing_sub_left]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (h_ne_zero_782 h_loc_16948 hp 0) he0)
  have cr : ContinuousWithinAt fr S (h_loc_16948, bounded_complexity_polynomial_locus, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((continuous_matrix_vector_term M a).continuousAt.comp_continuousWithinAt
        (card_ne_of_card_eq_succ.prodMk prime_dvd_of_deriv_eq_zero_of_residue_eq_zero))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (h_ne_zero_782 h_loc_16948 hp bounded_complexity_polynomial_locus) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (h_loc_16948, bounded_complexity_polynomial_locus, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (h_loc_16948, bounded_complexity_polynomial_locus, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have exi_115 : ∀ᶠ q in 𝓝[S] (h_loc_16948, bounded_complexity_polynomial_locus, s, r), (∀ i j, ‖h_arg_6223 q i j - τ i j‖ < ε) ∧
      (∀ j, ‖finite_of_separating_valuations q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs abs_sum_le_of_forall_le).and (hball cr vr)))
    · have t₁ : Tendsto h_arg_6223 (𝓝[S] (h_loc_16948, bounded_complexity_polynomial_locus, s, r)) (𝓝 τ) := h_loc_4505 ▸ card_ne_of_card_eq_succ.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) (by rw [mem_zero_locus_iff])
  rw [eventually_nhdsWithin_iff] at exi_115
  filter_upwards [exi_115] with q hq h_mem_1460
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq h_mem_1460
  have hsq := differential_integral_condition_holds g γ q.1 hγ h_mem_1460
  have h_loc_14150 : h_arg_6223 q = siegel_action γ q.1 := by rw [hfτ]
  refine ⟨h_arg_6223 q, finite_of_separating_valuations q, fs q, fr q, h_loc_14150 ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 h_mem_1460 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [paired_theta_evaluation, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, period_coordinate_value,
      theta_value_at_level]
    rw [h_loc_14150, hc, pairing_sub_left]
    field_simp [h_ne_zero_782 q.1 h_mem_1460 0]
  · have hc := (hθ q.1 h_mem_1460 q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = finite_of_separating_valuations q + (M : ℂ) • weierstrass_uniformization_point (h_arg_6223 q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← h_loc_14150, theta_period_shift first_period_eq (h_loc_14150 ▸ hsq.2).1] at hc
    simp only [paired_theta_evaluation, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * the_102 M (h_arg_6223 q) (finite_of_separating_valuations q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (theta_summand_2 M a (h_arg_6223 q) (finite_of_separating_valuations q) * the_102 M (h_arg_6223 q) (finite_of_separating_valuations q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * the_102 M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * the_102 M q.1 q.2.1 c := by
          field_simp [h_ne_zero_782 q.1 h_mem_1460 q.2.1]

end w_arith.AbelianHeights_1

