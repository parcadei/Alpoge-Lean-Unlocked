module
public import P.AuxiliaryRelationPolynomial_M00268

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module

private lemma Cone.jacobian_level_condition.mono' {𝒞 : Cone} {s N : ℕ} (h : 𝒞.jacobian_level_condition s) (hsN : s ≤ N) :
    𝒞.jacobian_level_condition N := by
  have int_109 : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard, h_mem_1227, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_1469⟩ := h
  refine ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard.trans hsN,
    fun G hG => ⟨(h_mem_1227 G hG).1.trans hsN, fun a => ((h_mem_1227 G hG).2 a).trans int_109⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans int_109⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans int_109⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans int_109⟩,
    fun α i => ⟨(h_mem_1469 α i).1.trans hsN, fun a => ((h_mem_1469 α i).2 a).trans int_109⟩⟩

private lemma cast_finsupp_weight (g : ℕ) (hg : 2 ≤ g) :
    ((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) = (g : ℝ) * matrix_size_bound_3 g - 2 := by
  have h2 : 2 ≤ g * matrix_size_bound_3 g := by
    have : 1 ≤ matrix_size_bound_3 g := by unfold matrix_size_bound_3; omega
    nlinarith
  push_cast [h2]
  ring

private lemma computable_matrix_size_bound_2 : Computable matrix_size_bound_3 := by
  have h : Primrec (fun g : ℕ => g * (g + 1) / 2 + 1 + 2 * (g + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id Primrec.succ) (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
  exact h.to_comp

private def specialization_degree_bound (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ) (g M d : ℕ) : ℕ :=
  s g M + g + (g * matrix_size_bound_3 g - 2) + b g M + p₀ g M (F (s g M) * d)

private lemma each_le_five_term_sum (A B E P Q : ℕ) :
    A ≤ A + B + E + P + Q ∧ B ≤ A + B + E + P + Q ∧ E ≤ A + B + E + P + Q ∧
      P ≤ A + B + E + P + Q ∧ Q ≤ A + B + E + P + Q := by
  omega

private lemma computable_ternary_composition {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    (hs : Computable₂ s) (hb : Computable₂ b)
    (hp₀ : Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2)) (hF : Computable F)
    {α : Type} [Primcodable α] {g M d : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hd : Computable d) :
    Computable (fun a => specialization_degree_bound s b p₀ F (g a) (M a) (d a)) := by
  have log_height_add_le_of_finrank_le : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hsub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hsg : Computable (fun a => s (g a) (M a)) := hs.comp hg hM
  have hD : Computable (fun a => F (s (g a) (M a)) * d a) := hmul.comp (hF.comp hsg) hd
  have hp : Computable (fun a => p₀ (g a) (M a) (F (s (g a) (M a)) * d a)) :=
    hp₀.comp (hg.pair (hM.pair hD))
  have he : Computable (fun a => g a * matrix_size_bound_3 (g a) - 2) :=
    hsub.comp (hmul.comp hg (computable_matrix_size_bound_2.comp hg)) (Computable.const 2)
  exact log_height_add_le_of_finrank_le.comp (log_height_add_le_of_finrank_le.comp (log_height_add_le_of_finrank_le.comp (log_height_add_le_of_finrank_le.comp hsg hg) he) (hb.comp hg hM)) hp

theorem computable_polynomial_family_bound_2 : skolem_positivity_criterion := by
  rintro ⟨M₀, s, b, p₀, h_loc_3537, hs, hb, hp₀, hθ⟩ ⟨BoundedProjectionData, hCs, hS⟩ ⟨F, hF, hA⟩ hR
  refine ⟨M₀, fun g n M d => d * BoundedProjectionData (specialization_degree_bound s b p₀ F g M d) (F (s g M) * d) n, h_loc_3537, ?_, ?_⟩
  · have hg : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Computable.fst
    have hn : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have hM : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hd : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
    have hN := computable_ternary_composition hs hb hp₀ hF hg hM hd
    have hD : Computable (fun x : ℕ × ℕ × ℕ × ℕ => F (s x.1 x.2.2.1) * x.2.2.2) :=
      hmul.comp (hF.comp (hs.comp hg hM)) hd
    exact hmul.comp hd (hCs.comp (hN.pair (hD.pair hn)))
  intro g hg
  obtain ⟨hpos, h_mem_1921⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, h_loc_2794, hsize, h_loc_3106⟩ := h_mem_1921 M hM hdvd
  have hg0 : 0 < g := by omega
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨h_arg_3538, h_arg_2257, value, c, hc, com_102⟩ := h_loc_2794.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_loc_18103⟩ := com_102 τ hτ
  have h_exists_166 : ∃ f, derivation_divergence M τ f ≠ 0 := by
    refine ⟨h_arg_2257 f₀, fun h => hf₀ ?_⟩
    rw [h_loc_18103 f₀, h, mul_zero]
  have hy' : embedded_coordinate_condition (i.comp (algebraMap L L')) (theta_value_at_level M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', index_equiv_3, frame_equiv, y'', κ, hi'', exists_weighted_homogeneous_monic_relation, hκ, hy0, hrel, hΔ, hW⟩ :=
    hA 𝒞 g M (s g M) h_loc_2794 hsize τ hτ h_exists_166 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_arg_3919, h_loc_22227⟩ := hw
  have h_ne_zero_532 : h_arg_3919 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_exists_166
    exact hf (by rw [h_loc_22227]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y'') (𝒞.W f) with hw₁
  have h_loc_16608 : relative_height L w₁ = relative_height L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i frame_equiv w₁ w (κ * h_arg_3919) hi'' (mul_ne_zero hκ h_ne_zero_532) ?_
    intro f
    rw [hw₁, hW f, h_loc_22227]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have h_loc_9470 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_loc_3154 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_le_2070 : finrank ℚ L'' ≤ F (s g M) * d := by
    rw [h_loc_3154, mul_comm (F (s g M))]
    exact Nat.mul_le_mul_left _ exists_weighted_homogeneous_monic_relation
  have exc_101 : y ∘ index_equiv_3 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (index_equiv_3.symm a)
    simpa using this
  obtain ⟨h1, h2, h3, h4, h5⟩ := each_le_five_term_sum (s g M) g (g * matrix_size_bound_3 g - 2) (b g M)
    (p₀ g M (F (s g M) * d))
  have hB := hS 𝒞 g (g * matrix_size_bound_3 g - 2) (b g M) (specialization_degree_bound s b p₀ F g M d) (p₀ g M)
    (hsize.mono' h1) hg0 h2 h3 h4 h_loc_3106 (F (s g M) * d) n h5 L L'' h_le_2070 (y ∘ index_equiv_3) y'' hrel hΔ exc_101
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (BoundedProjectionData (specialization_degree_bound s b p₀ F g M d) (F (s g M) * d) n : ℝ) with hK
  have h_loc_22722 : relative_height L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * relative_height L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_loc_24583 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_loc_22722, h_loc_3154]
    push_cast
    field_simp
  rw [← h_loc_16608, key]
  change _ ≤ _ + ((d * BoundedProjectionData (specialization_degree_bound s b p₀ F g M d) (F (s g M) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB h_loc_9470.le
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (d : ℝ) * ((((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * matrix_size_bound_3 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, cast_finsupp_weight g hg] at hB'
  linarith

end w_arith.AbelianHeights_1
