import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open NumberField Module w_arith.translated_modular_norm w_arith.F

namespace number_field_mv_polynomial_condition_1

variable {F : Type} [Field F] [NumberField F]

theorem one_le_number_field_log_bound_3 : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h

theorem log_height_le_of_place_bound {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : lie_hom_of_commutator x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold lie_hom_of_commutator
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem log_infinite_place_le (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ lie_hom_of_commutator x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold lie_hom_of_commutator
  exact Real.log_le_log hpos ((infinite_place_apply_le_house_1 w _).trans (le_max_right _ _))

theorem log_product_formula_1 (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = log_residue_norm x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold log_residue_norm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem sum_infinite_place_mult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

omit [NumberField F] in
theorem one_le_valuation_weight (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num

omit [NumberField F] in
theorem infinite_place_nat_cast_2 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end number_field_mv_polynomial_condition_1

open number_field_mv_polynomial_condition_1 in
theorem number_field_multivariate_condition_3 : number_field_mv_polynomial_condition_1 := by
  classical
  intro h_arg_7087 h_arg_3385 F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h_loc_23042 := (h_arg_3385 F y y).2.2.2.2.2.1 hy
  have lie_103 : 0 ≤ log_residue_norm y := h_loc_23042.1
  have h_le_8600 : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_3
  set g : InfinitePlace F → ℝ := fun w => (log_residue_norm y / finrank ℚ F - Real.log (w (y : F))) / r with h_arg_10410
  have h_loc_21209 : ∀ w : InfinitePlace F, (r : ℝ) * g w = log_residue_norm y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [h_arg_10410]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (log_residue_norm y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [h_arg_10410]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_infinite_place_mult, log_product_formula_1 y hy]
    have : (finrank ℚ F : ℝ) * (log_residue_norm y / finrank ℚ F) = log_residue_norm y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (number_field_log_bound F + g w) = finrank ℚ F * number_field_log_bound F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (number_field_log_bound F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * number_field_log_bound F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, sum_infinite_place_mult, hg, add_zero]
  have height_bound_prod : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top]
    simp
  obtain ⟨ζ, -, prime_measure_eq_1, hζ⟩ := h_arg_7087 F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) height_bound_prod
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast prime_measure_eq_1
  have h_loc_18820 : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ number_field_log_bound F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (number_field_log_bound F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h_loc_18820 w])
  have hsplit : log_residue_norm ζ = finrank ℚ F * number_field_log_bound F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (number_field_log_bound F + g w)) := by
    rw [← log_product_formula_1 ζ prime_measure_eq_1, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have h_loc_23497 : log_residue_norm ζ ≤ finrank ℚ F * number_field_log_bound F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have h_loc_8854 : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (number_field_log_bound F + g w')) ≤
        Real.log (w (ζ : F)) - (number_field_log_bound F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (number_field_log_bound F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := one_le_valuation_weight w
    have hneg : Real.log (w (ζ : F)) - (number_field_log_bound F + g w) ≤ 0 := by linarith [h_loc_18820 w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (number_field_log_bound F + g w)) ≤ Real.log (w (ζ : F)) - (number_field_log_bound F + g w) := by
      nlinarith
    linarith
  have form_nonneg_of_mem : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 prime_measure_eq_1
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have h_loc_4649 : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 form_nonneg_of_mem
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ h_loc_4649)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  have weight_difference_bound : 0 ≤ lie_hom_of_commutator y - log_residue_norm y / finrank ℚ F := by
    have : log_residue_norm y / finrank ℚ F ≤ lie_hom_of_commutator y := by
      rw [div_le_iff₀ hd, mul_comm]
      exact h_loc_23042.2
    linarith
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 form_nonneg_of_mem
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact h_loc_23497
  · refine log_height_le_of_place_bound (add_nonneg (div_nonneg lie_103 hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have h_lt_290 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log h_lt_290]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (h_loc_18820 w) hr'.le
    rw [mul_add, h_loc_21209 w] at h1
    linarith
  · refine log_height_le_of_place_bound (add_nonneg (div_nonneg weight_difference_bound hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have h_loc_174 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have h_lt_290 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have h_loc_17026 : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [infinite_place_nat_cast_2, hk]
    have h_loc_15409 : Real.log (w (α : F)) = log_residue_norm ζ - Real.log (w (ζ : F)) := by
      unfold log_residue_norm
      rw [← h_loc_17026, Real.log_mul h_loc_174.ne' h_lt_290.ne']
      ring
    have h_loc_18451 : -g w ≤ (lie_hom_of_commutator y - log_residue_norm y / finrank ℚ F) / r := by
      have h1 : Real.log (w (y : F)) ≤ lie_hom_of_commutator y := log_infinite_place_le y hy w
      have h3 : -g w = (Real.log (w (y : F)) - log_residue_norm y / finrank ℚ F) / r := by
        simp only [h_arg_10410]
        ring
      rw [h3]
      gcongr
    refine (Real.log_le_iff_le_exp h_loc_174).1 ?_
    have := h_loc_8854 w
    rw [h_loc_15409, hsplit]
    linarith

end w_arith.ridout_form_condition
