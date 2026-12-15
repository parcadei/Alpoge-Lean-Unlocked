import P.HomCongruenceOfTraceNondegenerate_M05927
import P.ResidueCongrMul_M48751

noncomputable section
namespace w_arith.NumberFieldNorms
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.number_field_polynomial_2 w_arith.MonotoneChainCompleteness

namespace number_field_valuation_reduction

theorem valuation_bound_of_curve_expansion {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) (n : ℕ) :
    z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, number_field_polynomial_2.val_100]
  | succ n ih => rw [pow_succ, pow_succ, number_field_polynomial_2.residue_congr_mul z (pow_mem hx n) hx, ih]

theorem map_inv_of_mem {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := number_field_polynomial_2.residue_congr_mul z hx hx'
  rw [mul_inv_cancel₀ h0, number_field_polynomial_2.val_100] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section Norms
variable (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
include hPL

theorem place_norm_one : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem norm_pow_eq_norm_combine (x : F) (n : ℕ) : w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, place_norm_one hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

theorem local_height_le_log_residue_norm {ι : Type} (x : ι → F) : local_height_1 w x ≤ w.log_residue_norm := by
  unfold local_height_1
  split_ifs
  · exact le_rfl
  · exact ((hPL F).2.1 w 1 1).2.2.1

end Norms

theorem neg_log_le_of_product_bound {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (blo_104 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have height_bound_prod : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have h_loc_16021 : 0 < J := by
    rcases blo_104.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at height_bound_prod
      exact absurd height_bound_prod (lt_irrefl 0)
  have h_le_3798 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at height_bound_prod
      exact absurd height_bound_prod (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have exh_100 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' height_bound_prod.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_le_3798.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at exh_100
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have mul_vec_mem_kernel : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_le_3798
          exact absurd h_le_3798 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log mul_vec_mem_kernel hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have has_matrix_derivative_at_ratio : (0 : ℝ) < den := by linarith
  have hle_127 : 0 ≤ Real.log B := Real.log_nonneg hB
  have h_loc_15222 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have h_loc_3471 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right has_matrix_derivative_at_ratio).1 h_loc_3471
  linarith

end number_field_valuation_reduction

open number_field_valuation_reduction in
theorem number_field_valuation_reduction_holds : number_field_valuation_reduction := by
  intro hPL h_loc_8440 h_le_7061 F _ _ 𝒢 a L s r Φ t φ κ c h j w N h_le_2285 hfin hcard hreg ht hφ hκ h_loc_4860 h_arg_9890 hw
  classical
  obtain ⟨hm, noe_100, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have h_loc_11455 : ∀ f, 𝒢.EquivariantDomainMap 2 L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.EquivariantDomainMap 2 (L + 1) f⁻¹ := fun f hf =>
    (h_loc_8440 F 𝒢 a 2 L).2.2.2.2.1 f h_le_2285 hf
  obtain ⟨⟨l₀, hl₀⟩, h_loc_22416⟩ := h_arg_9890
  have : Nonempty (Fin r) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (𝒢.z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_lt_36 : 0 < w.norm (𝒢.z.val (j l₀)) := hpos _ ((h_loc_11455 _ (hreg _ (h_loc_4860 l₀).2)).1 hl₀)
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, number_field_polynomial_2.place_val_zero, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  have h_loc_9930 : (⨆ l', w.norm (𝒢.z.val (j l'))) = w.norm (𝒢.z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (𝒢.z.val (j l'))) (Set.finite_range _).bddAbove l)
  let β := {x : 𝒢.K // x ∈ Φ ∧ ∃ (u : Fin 𝒢.s → 𝒢.K) (i : Fin r),
    x = (κ / (φ * j l)) ^ c.den * h i ^ c.num * der_108 𝒢.D u ^ c.den ∧ (∀ e, u e ∈ Φ) ∧ der_108 𝒢.D u ∈ Φ}
  haveI := hfin.to_subtype
  have hinj : Function.Injective fun x : β => (⟨x.1, x.2.1⟩ : Φ) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun p : Φ => (p : 𝒢.K)) hxy
    simpa using this
  haveI : Finite β := Finite.of_injective _ hinj
  letI : Fintype β := Fintype.ofFinite β
  have hβ : Fintype.card β ≤ Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ hinj
  obtain ⟨⟨bv, h_loc_23804, u, i, rfl, h_arg_1626, h_loc_2889⟩, analytic_polynomial_condition_of_special_linear, hle⟩ := h_le_7061 F (Fin s) β 𝒢 a L t (fun x : β => x.1) h_le_2285
    (by rw [Fintype.card_fin]; omega) (fun i => hreg _ (ht i)) (fun x => hreg _ x.2.1)
    (fun O hO => by
      obtain ⟨u, i, hu, blo_104, hb, wed_100⟩ := h_loc_22416 l hjl O hO
      exact ⟨⟨_, hb, u, i, rfl, hu, blo_104⟩, wed_100⟩) w N hw
  have hden := c.den_pos
  have h_loc_16021 : der_108 𝒢.D u ≠ 0 := fun h0 => analytic_polynomial_condition_of_special_linear (by simp only; rw [h0, zero_pow hden.ne', mul_zero])
  have h_le_170 : φ ≠ 0 := fun h0 => analytic_polynomial_condition_of_special_linear (by simp only; rw [h0, zero_mul, div_zero, zero_pow hden.ne', zero_mul, zero_mul])
  have h_loc_8506 : κ ≠ 0 := fun h0 => analytic_polynomial_condition_of_special_linear (by simp only; rw [h0, zero_div, zero_pow hden.ne', zero_mul, zero_mul])
  have hA : ∀ f ∈ Φ, f ∈ 𝒢.z.A := fun f hf => (hreg f hf).1
  have h_loc_2392 : φ⁻¹ ∈ 𝒢.z.A := ((h_loc_11455 φ (hreg φ hφ)).2).1
  have hji : (j l)⁻¹ ∈ 𝒢.z.A := ((h_loc_11455 _ (hreg _ (h_loc_4860 l).2)).2).1
  have h_mem_884 := hA κ hκ
  have hφA := hA φ hφ
  have h_inj_43 := hA _ (h_loc_4860 l).2
  have weighted_polynomial_element_1 := hA _ (h_loc_4860 i).1
  have hme_112 := hA _ h_loc_2889
  have hq : κ / (φ * j l) = κ * φ⁻¹ * (j l)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  have hlo_100 : κ * φ⁻¹ * (j l)⁻¹ ∈ 𝒢.z.A := mul_mem (mul_mem h_mem_884 h_loc_2392) hji
  have hbv : 𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * der_108 𝒢.D u ^ c.den) =
      (𝒢.z.val κ / 𝒢.z.val φ * (𝒢.z.val (j l))⁻¹) ^ c.den * 𝒢.z.val (h i) ^ c.num *
        𝒢.z.val (der_108 𝒢.D u) ^ c.den := by
    rw [hq, number_field_polynomial_2.residue_congr_mul _ (mul_mem (pow_mem hlo_100 _) (pow_mem weighted_polynomial_element_1 _)) (pow_mem hme_112 _),
      number_field_polynomial_2.residue_congr_mul _ (pow_mem hlo_100 _) (pow_mem weighted_polynomial_element_1 _), number_field_valuation_reduction.valuation_bound_of_curve_expansion _ hlo_100,
      number_field_valuation_reduction.valuation_bound_of_curve_expansion _ weighted_polynomial_element_1, number_field_valuation_reduction.valuation_bound_of_curve_expansion _ hme_112,
      number_field_polynomial_2.residue_congr_mul _ (mul_mem h_mem_884 h_loc_2392) hji, number_field_polynomial_2.residue_congr_mul _ h_mem_884 h_loc_2392,
      number_field_valuation_reduction.map_inv_of_mem _ hφA h_loc_2392 h_le_170, number_field_valuation_reduction.map_inv_of_mem _ h_inj_43 hji hjl, div_eq_mul_inv]
  have admissible_forms_criterion : w.norm (𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * der_108 𝒢.D u ^ c.den)) =
      (w.norm (𝒢.z.val κ / 𝒢.z.val φ) * (w.norm (𝒢.z.val (j l)))⁻¹) ^ c.den * w.norm (𝒢.z.val (h i)) ^ c.num *
        w.norm (𝒢.z.val (der_108 𝒢.D u)) ^ c.den := by
    rw [hbv, (hm w _ _).1, (hm w _ _).1, number_field_valuation_reduction.norm_pow_eq_norm_combine hPL, number_field_valuation_reduction.norm_pow_eq_norm_combine hPL,
      number_field_valuation_reduction.norm_pow_eq_norm_combine hPL, (hm w _ _).1,
      (hm w (𝒢.z.val (j l)) (𝒢.z.val (j l))).2.1]
  have hle' := hle
  simp only at hle'
  rw [admissible_forms_criterion] at hle'
  have h_loc_15533 := (h_loc_11455 κ (hreg κ hκ)).1 h_loc_8506
  have h_loc_2569 := (h_loc_11455 φ (hreg φ hφ)).1 h_le_170
  have h_ne_41 := (h_loc_11455 _ (hreg _ (h_loc_4860 l).2)).1 hjl
  have hH : w.norm (𝒢.z.val (h i)) ≤ ⨆ i', w.norm (𝒢.z.val (h i')) :=
    le_ciSup (f := fun i' => w.norm (𝒢.z.val (h i'))) (Set.finite_range _).bddAbove i
  have key := number_field_valuation_reduction.neg_log_le_of_product_bound (hpos _ (div_ne_zero h_loc_15533 h_loc_2569)) (hpos _ h_ne_41) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (noe_100 w _ 1).1 hden hle'
  have hch := number_field_valuation_reduction.local_height_le_log_residue_norm hPL w (𝒢.z.val ∘ u)
  refine ⟨u, h_arg_1626, h_loc_16021, ?_⟩
  rw [h_loc_9930, NNRat.cast_def]
  linarith

end w_arith.NumberFieldNorms
