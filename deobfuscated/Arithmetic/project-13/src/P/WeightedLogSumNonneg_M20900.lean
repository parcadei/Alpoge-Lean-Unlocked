import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

private theorem uniform_criterion_refl {𝒜 : Type} (Z : 𝒜 → augmented_index_sum) : uniform_polynomial_criterion Z Z 0 := by
  simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]

private theorem integer_row_evaluation {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [exponent_vector_bound σ] (α : σ) :
    weight_map_compatible (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (exponent_vector_bound.int α))
      (fun _ : Unit => K.exists_complementary_rank_minor σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [gram_form_eq_quadratic_of_sum, BlockMatrixModel.exists_complementary_rank_minor, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem coordinate_data_bound (h_arg_10365 : number_field_prime_condition_7) (h_le_3460 : prime_arithmetic_condition_3) (h_le_3359 : block_frame_and_weight_action_laws) {A : MaskedCoefficientBounds}
    {n : ℕ} {K : BlockMatrixModel A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ]
    (Z : σ × K.C → augmented_index_sum) (z : σ → ℝ) (h_loc_16461 : CharZeroCoordinateData Z (K.image_kernel_factorizations z) 0)
    (hsize : ∀ α, K.Pol_100 (exponent_vector_bound.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.ProbabilityAction (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.eval_append_rename_right 90 * K.lam * K.J)) y ∧
      K.S.hol_101 (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.weighted_realization_estimate P Z (K.exists_complementary_rank_minor σ) (Pi.single i t) y ((t : ℝ) * K.eval_append_rename_right 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : CharZeroCoordinateData (fun I => Z (α, I)) (fun I => z α + subset_parameter K.x I) 0 :=
    w_arith.E.RelationTerm.finite_measure_spec Z (K.image_kernel_factorizations z) 0 h_loc_16461 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, outside_exceptional_primes, hD⟩, B, hB, hrep⟩ := hK.one (exponent_vector_bound.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, h_finite_16, h_arg_1932, h_mem_1263, hdist⟩ := A.exists_scaled_filtration_approximation_1 hfin outside_exceptional_primes.exists_computable_growth_exponent t
  refine ⟨y, ⟨h_finite_16, h_arg_1932, h_mem_1263.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP h_loc_24806 => ?_⟩
  have hframe : projective_direction_relation P (K.exists_complementary_rank_minor σ) := ((h_le_3359 K).1 σ).frame P
  have h1 : K.S.weighted_realization_estimate P Z (fun _ : Unit => K.exists_complementary_rank_minor σ α) (Pi.single ((), j) 1) y₁ (K.eval_append_rename_right 90)
      (100 * K.π) := by
    have := (h_le_3460 K.S P _ _ _ _ _ _ hP (hrep P hP h_loc_24806)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (uniform_criterion_refl _) (integer_row_evaluation K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (h_le_3460 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (h_le_3460 K.S P _ _ _ _ _ _ hP h2).mab_100 y ((t : ℝ) * K.eval_append_rename_right 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (h_arg_10365 K.S P (K.exists_complementary_rank_minor σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE

private theorem remaining_size_bounds {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hN : K.ScaleSeparationBounds_1) {b : Bool} {z : ℝ}
    (h : K.Pol_100 b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, h_loc_11775, h_le_3757, hW, polynomial_compatibility_6, hx⟩ := hN.bounded_complexity_polynomial_locus
  have blo_104 := hN.scale_j_pos
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.scaled_div_pow_le blo_104.le (by norm_num)
  have h_le_2297 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self blo_104.le (hN.one_le_relation_prime_pow 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.prime_parameter_2 := by simpa [BlockMatrixModel.Pol_100] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.relation_scale + i * K.L := by
      simpa [BlockMatrixModel.Pol_100] using h
    have hL := hN.length_pos_1
    have h_loc_23023 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have h_loc_23611 : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right h_loc_23023 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.pow_mul_length_eq_scale, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left blo_104.le (hN.prime_pow_pos 12) (hN.base_pow_mono (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have h_le_5568 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg blo_104.le (hN.prime_pow_pos 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem affine_height_eq_sum {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affineHeight_1 z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [BlockMatrixModel.affineHeight_1, number_field_zeta_condition.paired_integrals_eq_diagonal, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem finite_number_field_criterion_2 : arithmetic_compatibility := by
  intro h_loc_21951 h_arg_10365 h_le_3460 h_loc_2605 h_le_3359 A n K hK σ _ _ _ Z z a h_loc_16461 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    coordinate_data_bound h_arg_10365 h_le_3460 h_le_3359 hK Z z h_loc_16461 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with h_loc_22791
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with h_loc_18331
  have h_loc_1709 : N ≤ K.Q ^ 16 := by
    rw [h_loc_22791, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.scale_error_le_fourth_pow
  have h_loc_16930 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast h_loc_1709
  have h_le_7006 : 1 ≤ K.ρ₁ := hN.dist_segment_le_max.2.1
  have hk : 1 ≤ K.k := (hN.one_le_q_pow 122).trans hN.nodes.1
  have h_le_5761 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have h_loc_19003 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ h_loc_1709
      _ = K.Q ^ 45 * K.ρ₁ := by rw [h_loc_18331]; ring
      _ ≤ K.ρ₀ := hN.dist_segment_le_max.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.one_le_q_pow 28) h_le_7006
    have hQ := hN.hundred_le_Q
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [h_loc_18331, this]
    nlinarith
  have blo_104 := hN.scale_j_pos
  have hL := hN.eventually_lambda_pos
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.eval_append_rename_right 90 * K.lam * K.J
    with h_arg_12545
  have h_loc_1111 : ∀ i, A.ProbabilityAction R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have h_loc_22266 : ∑ i, ((a i : ℝ) * c i + K.S.scaled_observable_preserves_invariant_tensors) =
      K.affineHeight_1 z a + (∑ i, (a i : ℝ)) * (K.eval_append_rename_right 90 * K.lam * K.J) + N * K.S.scaled_observable_preserves_invariant_tensors := by
    rw [affine_height_eq_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [h_arg_12545, mul_add]
    rfl
  have exists_homogeneous_specialization : (N : ℝ) * K.S.scaled_observable_preserves_invariant_tensors ≤ K.J := by
    calc (N : ℝ) * K.S.scaled_observable_preserves_invariant_tensors ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.scaled_observable_preserves_invariant_tensors (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (h_loc_16930.trans (hN.base_pow_mono (by norm_num)))
            (div_nonneg blo_104.le (hN.prime_pow_pos 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.prime_pow_pos 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have h_loc_13725 : (∑ i, (a i : ℝ)) * (K.eval_append_rename_right 90 * K.lam * K.J) ≤ K.eval_append_rename_right 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.eval_append_rename_right 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.eval_append_rename_right 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.scale_function_pos 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.eval_append_rename_right 90) * K.lam * K.J := by ring
      _ = K.eval_append_rename_right 62 * K.lam * K.J := by rw [hN.scale_pow_mul_shift (by norm_num : 90 = 62 + 28)]
  have h_le_5537 : 100 * K.eval_append_rename_right 62 ≤ K.eval_append_rename_right 60 := hN.hundred_mul_later_le_earlier (by norm_num)
  have h_loc_18083 : (100 : ℝ) ≤ K.lam := by
    have := hN.mul_pow_le_of_mul_le (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.scale_product_le_lambda
  have h_le_1898 : 1 ≤ K.eval_append_rename_right 60 := hN.one_le_eval_append_rename_right_of_le_sixty le_rfl
  have h_le_8273 : 100 * K.J ≤ K.eval_append_rename_right 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.eval_append_rename_right 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this blo_104.le
  have h_loc_2216 : ∑ i, ((a i : ℝ) * c i + K.S.scaled_observable_preserves_invariant_tensors) ≤ K.affineHeight_1 z a + K.eval_append_rename_right 60 * K.lam * K.J := by
    have h1 : 100 * (K.eval_append_rename_right 62 * K.lam * K.J) ≤ K.eval_append_rename_right 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right h_le_5537 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [h_loc_22266]
    linarith
  have h_loc_5629 : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.nat_cast_le_q
    obtain ⟨h_loc_8439, hz2⟩ := remaining_size_bounds hN (hsize i.1)
    have hκ := K.S.parameter_nonneg_4
    exact mul_le_mul (mul_le_mul hj hN.exists_integral_lift_of_integer.2 hκ hN.re_quadratic_form_pos.le) hz2 h_loc_8439 (by positivity)
  have h_le_1509 : K.affineHeight_1 z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [affine_height_eq_sum]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_loc_5629 i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.re_quadratic_form_pos; positivity)
  have h_le_6526 : K.affineHeight_1 z a + K.eval_append_rename_right 60 * K.lam * K.J ≤ K.D₁ := by
    have h_le_2620 : K.eval_append_rename_right 60 ≤ K.lam := (hN.weighted_valuation_bound (Nat.zero_le 60)).trans_eq BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have h_loc_21370 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.mul_pow_le_of_mul_le (by norm_num)
    have h1 := hN.one_le_relation_prime_pow 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.eval_append_rename_right 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right h_le_2620 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.dist_segment_le_max.2.2.1
    nlinarith
  have h_le_778 : K.D₁ ≤ K.D₀ := by
    have h_le_7410 : 0 ≤ K.D₁ := le_trans (by positivity) hN.dist_segment_le_max.2.2.1
    have h_loc_23798 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left h_le_7410 h_loc_23798).trans hN.nodes.2.2.1
  have h_loc_21879 : ∑ i, ((a i : ℝ) * c i + K.S.scaled_observable_preserves_invariant_tensors) ≤ K.S.auxiliary_matrix_minor := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.one_le_relation_prime_pow 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.one_le_power_representation
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.base_constant_pos.le h1
    linarith [hN.low.2.1]
  have h_le_8075 : N * R ≤ K.S.ThetaAdditionLaw :=
    (h_loc_19003.trans h_le_5761).trans ((Nat.le_mul_of_pos_left _ (hN.one_le_q_pow 200)).trans hN.low.1)
  have h_loc_22551 : K.S.hol_101 (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => projective_direction_relation P (K.exists_complementary_rank_minor σ) ∧
      ∀ i, K.S.weighted_realization_estimate P Z (K.exists_complementary_rank_minor σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.eval_append_rename_right 90 + 2)
        (100 * K.π) := by
    have := (h_loc_21951 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (h_loc_21951 K.S).mono this le_rfl fun P _ hP =>
      ⟨((h_le_3359 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨h_arg_11382, h_arg_5028, hxD⟩, h_arg_12435⟩ := h_loc_2605 K.S Z (K.exists_complementary_rank_minor σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.eval_append_rename_right 90 + 2) (100 * K.π) _ h_loc_1111 h_le_8075 h_loc_21879 h_loc_22551
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at h_arg_12435
  have hlo_101 : ∑ i, ((a i : ℝ) * K.eval_append_rename_right 90 + 2 + K.S.trdeg_of_independent_coordinate_polynomials) ≤ K.eval_append_rename_right 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.eval_append_rename_right 90 + 2 + K.S.trdeg_of_independent_coordinate_polynomials) =
        (∑ i, (a i : ℝ)) * K.eval_append_rename_right 90 + N * (2 + K.S.trdeg_of_independent_coordinate_polynomials) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← h_loc_22791]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.eval_append_rename_right 90 ≤ K.eval_append_rename_right 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.scale_function_pos 90).le).trans_eq
        (hN.scale_pow_mul_shift (by norm_num : 90 = 62 + 28))
    have h_le_1312 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.hundred_le_Q]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ h_le_7006)).trans hN.dist_segment_le_max.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast h_le_1312)
    have abv_100 := hN.dist_segment_le_max.2.2.2
    have h_loc_20251 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.base_pow_mono (by norm_num)
    have trace_bound_of_entry_bounds : 0 ≤ K.S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
    have size_le_theta_pow : (N : ℝ) * (2 + K.S.trdeg_of_independent_coordinate_polynomials) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul h_loc_16930 (by linarith [hN.valuation_bound_le_one]) (by positivity) (hN.prime_pow_pos 16).le
    have := hN.scale_function_pos 62
    linarith
  have h_le_2407 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.prime_density_constant ≤ K.μ := by
    have hμ := hN.first_scale_nonneg
    have hlo_200 := hN.prime_density_constant.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right h_loc_16930 (div_nonneg hμ (hN.prime_pow_pos 20).le)).trans_eq
        (hN.pow_mul_div_pow K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.scaled_div_pow_le hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.prime_density_constant ≤ (K.Q : ℝ) ^ 16 * K.S.prime_density_constant := mul_le_mul_of_nonneg_right h_loc_16930 hlo_200
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.mul_pow_le_of_mul_le (by norm_num)
    have h5 := hN.prime_density_constant.2.1
    have abv_100 : 100 * ((K.Q : ℝ) ^ 16 * K.S.prime_density_constant) ≤ (K.Q : ℝ) ^ 20 * K.S.prime_density_constant := by
      have := mul_le_mul_of_nonneg_right h4 hlo_200
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := h_arg_12435
  refine ⟨x, ⟨h_arg_11382, h_arg_5028.mono h_loc_19003, hxD.trans (h_loc_2216.trans h_le_6526)⟩,
    ⟨⟨h_arg_11382, h_arg_5028.mono (by rw [one_mul]; exact h_loc_19003.trans h_le_5761), ?_⟩, B, ?_, fun P hP h_loc_24806 => ?_⟩,
    hxD.trans h_loc_2216⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (h_loc_2216.trans h_le_6526)).trans h_le_778
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right h_le_2407 (zero_le_one.trans A.one_le_dim))
  · obtain ⟨hfr, hd⟩ := hq P hP h_loc_24806
    refine ⟨hfr, fun E hE => (hd E ?_).trans hlo_101⟩
    simpa using hE

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
