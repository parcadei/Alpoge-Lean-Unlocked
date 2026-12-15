import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

variable {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n}

private theorem torsion_criterion_pos (hU : L.ScaleSeparationBounds) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.hundred_le_u_of_scale_separation.1
  linarith [hU.size.2.2.2]

private theorem eventually_one_le_scale_mul (hU : L.ScaleSeparationBounds) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.hundred_le_u_of_scale_separation.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := torsion_criterion_pos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem weighted_log_sum_nonneg (hU : L.ScaleSeparationBounds) : 0 ≤ L.local_log_height := by
  unfold ArithmeticScaleData.local_log_height
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [eventually_one_le_scale_mul hU])) (Nat.cast_nonneg _)

private theorem estimate_of_scale_separation (hU : L.ScaleSeparationBounds) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_loc_15676 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.AffineRelationSystem z a (L.S.κ * D + k' * L.local_log_height) k := by
  refine ⟨hcard, h_loc_15676, ha, ?_, hk⟩
  have h_loc_270 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.hundred_le_u_of_scale_separation.1
  have blo_104 := eventually_one_le_scale_mul hU
  have h_loc_8506 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have h_mem_1392 : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_loc_8506 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.local_log_height ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold ArithmeticScaleData.local_log_height
    have h_loc_7893 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_mem_1392 h_loc_7893.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold ArithmeticScaleData.top
  nlinarith [mul_le_mul_of_nonneg_left h_loc_270 hl]

private theorem radial_contraction_growth_estimate_1 (order : arithmetic_mv_polynomial_condition) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (relation_of_nonmembership (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem constant_projective_direction (P : A.IntegralFieldRealization) : projective_direction_relation P (fun _ _ : Unit => (1 : A.Pol_101)) := by
  unfold projective_direction_relation IntegralDifferentialBasis
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem coordinate_nonmembership_relation (j : Fin n) :
    relation_of_nonmembership (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [relation_of_nonmembership]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [relation_of_nonmembership, h', h]

private theorem unit_weighted_order_condition (basic : prime_degree_condition_3) (h_arg_13048 : prime_number_field_hypothesis) (hU : L.ScaleSeparationBounds)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.weighted_order_bound (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.Pol_101)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (h_arg_13048 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.Pol_101)) (fun _ => 0) 0 0).1
        constant_projective_direction
    exact ((h_arg_13048 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := torsion_criterion_pos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← coordinate_nonmembership_relation] at hl
    unfold ArithmeticScaleData.weighted_order_bound
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := weighted_log_sum_nonneg hU
    push_cast
    linarith

private theorem unit_weighted_order_bound (basic : prime_degree_condition_3) (h_arg_13048 : prime_number_field_hypothesis) (hU : L.ScaleSeparationBounds)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.Pol_101) (hδ : δ ≠ 0)
    (exh_100 : log_residue_norm δ ≤ L.J) :
    L.weighted_order_bound (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := unit_weighted_order_condition basic h_arg_13048 hU hB m hm
  have hx := torsion_criterion_pos hU
  have dif_105 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((h_arg_13048 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [dif_105]; exact hδ) (by rw [dif_105]; exact exh_100)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.Pol_101)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem prime_place_comparison_of_distribution : uniform_bound_condition_8 := by
  intro house basic exists_entire_extension_of_bounded order mat_109 local_exponent_sum_sub_correction h_arg_13048 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh h_le_6454 h_le_5311 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := torsion_criterion_pos hU
  have blo_104 := eventually_one_le_scale_mul hU
  have h_mem_1528 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) h_le_6454
  have exh_100 : log_residue_norm δ ≤ L.J := (house δ δ).2.1.trans hlh
  have h_loc_20465 := hR.lie_102
  have hW := unit_weighted_order_bound basic h_arg_13048 hU hB (by omega) m hmn δ hδ exh_100
  have h_loc_15676 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.exi_138 l
    · change L.x ≤ 3 * L.x
      linarith
  have h_loc_22474 : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_loc_13249 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have h_mem_2128 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_loc_2816 : L.AffineRelationSystem (Sum.elim z fun _ : Unit => 3 * L.x) (relation_of_nonmembership (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.local_log_height) (c + 2) :=
    estimate_of_scale_separation hU _ _ _ _ _ (by omega) h_loc_15676 (radial_contraction_growth_estimate_1 order _ h_loc_13249 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have h_loc_5342 := ((h_arg_13048 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 h_loc_2816 hW
  have h_cont_63 : L.TranslatedFrame (Sum.elim z fun _ : Unit => 3 * L.x) (block_sum_weights w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine mat_109 L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, dimension_eq, dimension_eq_1⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact dimension_eq l
    · rw [dimension_eq_1 β]
      simp
  have h_loc_2028 : L.FiniteMeasureScaleBounds (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨h_loc_22474, h_loc_15676, h_loc_13249, h_mem_2128, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := local_exponent_sum_sub_correction L hU (Sum.elim z fun _ : Unit => 3 * L.x) (block_sum_weights w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) h_loc_2028 hm1 h_cont_63
    h_le_6454 h_le_5311 h_loc_5342
  have hrows : (block_sum_weights w fun _ _ : Unit => δ) =
      Sum.elim (fun β => block_sum_weights w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => block_sum_weights w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold ArithmeticScaleData.weighted_order_bound at hg
  rw [hrows] at hg
  have dif_105 : (Matrix.of fun b b' : Unit => gram_form_eq_quadratic_of_sum (fun b => block_sum_weights w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights]
  have hlo_119 :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have h_loc_7518 := estimate_of_scale_separation hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (relation_of_nonmembership (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) h_loc_15676
    (radial_contraction_growth_estimate_1 order _ (fun β => h_loc_13249 _) hlo_119) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := exists_entire_extension_of_bounded L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => block_sum_weights w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => block_sum_weights w (fun _ _ : Unit => δ) (Sum.inr b))
    (relation_of_nonmembership (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ h_loc_7518 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights])
    (by rw [dif_105]; exact hδ)
    (by rw [dif_105]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      relation_of_nonmembership (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = relation_of_nonmembership (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [relation_of_nonmembership]
    · simp [relation_of_nonmembership, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.weighted_order_bound (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => block_sum_weights w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold ArithmeticScaleData.weighted_order_bound
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := weighted_log_sum_nonneg hU
    push_cast
    linarith
  have h_loc_12675 : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have h_le_365 : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((h_arg_13048 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights]) h_loc_15676 (by omega) h_loc_12675
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
