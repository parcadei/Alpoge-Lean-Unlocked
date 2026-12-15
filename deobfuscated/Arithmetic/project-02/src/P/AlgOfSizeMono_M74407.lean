module
public import P.TwistedDerivative_M05115
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
open NumberField w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open Fintype (card)

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, exi_115⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, exi_115⟩

private theorem point_complexity_antitone {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : FieldValuedPoint K F} {e e' : ℕ}
    (h : e ≤ e') (hz : point_complexity_bound e' y z) : point_complexity_bound e y z := fun f hf => hz f (alg_111 h hf)

private theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [FieldValuedPoint.val, hx]

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]; exact map_zero z.φ

private theorem ne_zero_of_point_ne_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K}
    (h : z.val x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (place_val_zero z)

private theorem map_inv_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, place_val_zero, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hx', ← map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : z.A) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [h1, map_one]

private theorem abs_val_nat_eq_one_of_factorial {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {M N : ℕ} (hM : w (M.factorial : F) = 1) (hN : 0 < N) (hNM : N ≤ M) : w (N : F) = 1 := by
  have hle : ∀ n : ℕ, w (n : F) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
  have hmul : w (N : F) * w (k : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, ← hk, hM]
  refine le_antisymm (hle N) ?_
  nlinarith [hle k, w.nonneg (k : F), w.nonneg (N : F)]

private theorem absolute_value_bound_nonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : 0 ≤ etale_solution_of_coarsening w n := by
  unfold etale_solution_of_coarsening; split_ifs <;> positivity

private theorem coarsening_bound_mono {F : Type} [Field F] (w : AbsoluteValue F ℝ) {m n : ℕ} (h : m ≤ n) :
    etale_solution_of_coarsening w m ≤ etale_solution_of_coarsening w n := by
  unfold etale_solution_of_coarsening; split_ifs
  · exact le_rfl
  · exact_mod_cast h

private theorem derivation_size_bound_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (blo_104 : absolute_height_condition_1 G^[4]) {E : FinitelyIndexedField}
    {g s : ℕ} {D : Fin s → Derivation ℚ E.K E.K} {τ : Fin s → E.K} (b : Fin s) {f : E.K} (h_le_3157 : card E.τ ≤ g)
    (hs : s ≤ g) (hD : ∀ a i, Alg_102 g E.y (D a (E.y i))) (hτ : ∀ a, Alg_102 (G g) E.y (τ a))
    (hf : Alg_102 (G g) E.y f) :
    Alg_102 (G^[6] g) E.y (twisted_derivative D τ b f) ∧ Alg_102 (G^[7] g) E.y (twisted_derivative D τ b f)⁻¹ := by
  have hg : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have h_loc_2086 : ∀ u : Fin s → E.K, (∀ a, Alg_102 (G g) E.y (u a)) →
      Alg_102 (G^[5] g) E.y (der_108 D u) ∧ Alg_102 (G^[5] g) E.y (der_108 D u)⁻¹ := fun u hu =>
    blo_104 E (G g) s D u (h_le_3157.trans hg) (hs.trans hg) (fun a i => alg_111 hg (hD a i)) hu
  have height_linear_forms_le : ∀ a, Alg_102 (G g) E.y (Function.update τ b f a) := by
    intro a
    rcases eq_or_ne a b with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hτ a
  have eval_zero_combination_eq_sq : G^[6] g = G (G^[5] g) := Function.iterate_succ_apply' G 5 g
  have h_loc_14860 : G^[7] g = G (G^[6] g) := Function.iterate_succ_apply' G 6 g
  have hρ : Alg_102 (G^[6] g) E.y (twisted_derivative D τ b f) := by
    rw [twisted_derivative, div_eq_mul_inv, eval_zero_combination_eq_sq]
    exact (hL.1 E (G^[5] g) _ _ (h_loc_2086 _ height_linear_forms_le).1 (h_loc_2086 τ hτ).2).2.1
  exact ⟨hρ, by rw [h_loc_14860]; exact (hL.1 E _ _ _ hρ hρ).2.2.2.1⟩

theorem absolute_value_size_principle : twisted_derivative_bounds_of_height := by
  intro G hG hL hC h_mem_1980 h_mem_2328 blo_104 E g s γ _ c D τ b hc hs hD hτ h_mem_1880 F _ _ z w hz hzJ h_loc_2824 x h_loc_4679 hx
  have hg : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have hA : ∀ {i : ℕ} {f : E.K}, i ≤ 12 → Alg_102 (G^[i] g) E.y f → f ∈ z.A := fun hi hf =>
    hz _ (alg_111 (hG.iterate_le_size_add_mul hi le_rfl) hf)
  have hsize := fun f (hf : Alg_102 (G g) E.y f) =>
    derivation_size_bound_of_prime_power_window hG hL blo_104 b hc.1 hs hD (fun a => (hτ a).2) hf
  obtain ⟨hρ, h_integrable_55⟩ := hsize x (alg_111 hg hx)
  have h_le_5125 : twisted_derivative D τ b x ∈ z.A := hA (by norm_num) hρ
  have h_mem_454 : (twisted_derivative D τ b x)⁻¹ ∈ z.A := hA (by norm_num) h_integrable_55
  let S : Set E.K := {f | f ∈ gen c ∧ Alg_102 (G g) E.y f}
  have hS : ∀ f : S, f.1 ∈ gen c ∧ Alg_102 (G g) E.y f.1 := fun f => f.2
  have h_loc_2867 := hC E (G g) (hc.1.trans hg)
  have h_finite_95 : S.Finite := h_loc_2867.1.subset fun f hf => hf.2
  let _ : Fintype S := h_finite_95.fintype
  have h_le_2444 : card S ≤ G^[2] g := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun f hf => hf.2) h_loc_2867.1).trans h_loc_2867.2
  have h7 : ∀ {i : ℕ}, i ≤ 7 → G^[i] g ≤ G^[7] g := fun hi => hG.iterate_le_size_add_mul hi le_rfl
  have h_le_3157 : card E.τ ≤ G^[7] g := hc.1.trans (hG.le_iterate_of_growth 7 g)
  have h_loc_12721 : ∀ f : S, Alg_102 (G^[7] g) E.y (twisted_derivative D τ b f) := fun f =>
    alg_111 (h7 (by norm_num)) (hsize f.1 (hS f).2).1
  have differential_control_of_integrality : G^[8] g = G (G^[7] g) := Function.iterate_succ_apply' G 7 g
  have hgen : point_complexity_bound (G (G^[7] g)) E.y z := by
    rw [← differential_control_of_integrality]; exact point_complexity_antitone (hG.iterate_le_size_add_mul (by norm_num) le_rfl) hz
  have h_le_6503 : ∀ {N : ℕ}, N ≤ G (G^[7] g) → N ≤ G^[12] g := fun h =>
    h.trans (by rw [← differential_control_of_integrality]; exact hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have com_102 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      ∀ strict : Prop, (∀ f : S, valuation_le_one_and_strict_if_unit_value O strict (algebraMap E.K _ (twisted_derivative D τ b f)) (algebraMap E.K _ f)) →
        valuation_le_one_and_strict_if_unit_value O strict (algebraMap E.K _ (twisted_derivative D τ b x)) (algebraMap E.K _ x) :=
    fun O hO strict h => h_mem_2328 E g s γ c D τ b hc h_mem_1880 O hO strict
      (fun f hf pairing_sub_left => h ⟨f, (⟨hf, pairing_sub_left⟩ : f ∈ gen c ∧ Alg_102 (G g) E.y f)⟩) x h_loc_4679 hx
  have hilbert_function_bounds : ∃ N : ℕ, 0 < N ∧ N ≤ G^[12] g ∧
      w (N : F) * w (z.val (twisted_derivative D τ b x)) ≤ etale_solution_of_coarsening w (G^[12] g) := by
    by_cases h0 : z.val (twisted_derivative D τ b x) = 0
    · refine ⟨1, one_pos, by have := hG.add_le_iterate_succ_of_le_iterate_2 12 g; omega, ?_⟩
      rw [h0, map_zero, mul_zero]; exact absolute_value_bound_nonneg w _
    have eva_108 : twisted_derivative D τ b x ≠ 0 := ne_zero_of_point_ne_zero z h0
    have hr0 : algebraMap E.K (AlgebraicClosure E.K) (twisted_derivative D τ b x) ≠ 0 := (map_ne_zero _).2 eva_108
    obtain ⟨N, hN, lie_103, k, hk⟩ := h_mem_1980 E (G^[7] g) S Unit (fun f => twisted_derivative D τ b f)
      (fun _ => (twisted_derivative D τ b x)⁻¹)
      ⟨h_le_3157, h_le_2444.trans (h7 (by norm_num)), h_loc_12721⟩
      ⟨h_le_3157, by rw [Fintype.card_unit]; have := hG.add_le_iterate_succ_of_le_iterate_2 7 g; omega, fun _ => h_integrable_55⟩
      (fun O hO ha => ⟨(), by
        have hr := (com_102 O hO False fun f => ⟨(O.valuation_le_one_iff _).2 (ha f), fun h => h.elim⟩).1
        rw [map_inv₀]
        exact (O.valuation.one_le_val_iff (inv_ne_zero hr0)).2 (by rwa [inv_inv])⟩)
      F z w hgen (fun f => (h_loc_2824 f.1 (hS f).1 (hS f).2).1)
    rw [map_inv_of_mem z h_le_5125 h_mem_454, map_inv₀] at hk
    have hpos : 0 < w (z.val (twisted_derivative D τ b x)) := w.pos h0
    refine ⟨N, lie_103, h_le_6503 hN, ?_⟩
    calc w (N : F) * w (z.val (twisted_derivative D τ b x))
        ≤ etale_solution_of_coarsening w (G (G^[7] g)) * (w (z.val (twisted_derivative D τ b x)))⁻¹ * w (z.val (twisted_derivative D τ b x)) :=
          mul_le_mul_of_nonneg_right hk hpos.le
      _ = etale_solution_of_coarsening w (G (G^[7] g)) := inv_mul_cancel_right₀ hpos.ne' _
      _ ≤ etale_solution_of_coarsening w (G^[12] g) := coarsening_bound_mono w (h_le_6503 le_rfl)
  refine ⟨hilbert_function_bounds, fun hna hfac hx1 hτ1 => ?_⟩
  have hs1 : ∀ n : ℝ, etale_solution_of_coarsening w n = 1 := fun n => by simp [etale_solution_of_coarsening, hna]
  obtain ⟨N, lie_103, hNM, h_le_1960⟩ := hilbert_function_bounds
  rw [hs1, abs_val_nat_eq_one_of_factorial w hna hfac lie_103 hNM, one_mul] at h_le_1960
  refine lt_of_le_of_ne h_le_1960 fun h_le_5827 => ?_
  have eva_108 : twisted_derivative D τ b x ≠ 0 :=
    ne_zero_of_point_ne_zero z fun h => by rw [h, map_zero] at h_le_5827; exact zero_ne_one h_le_5827
  have h_loc_7303 : x ≠ 0 := ne_zero_of_point_ne_zero z fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hxA : x ∈ z.A := hA (i := 0) (by norm_num) hx
  have hxi : Alg_102 (G g) E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have h_mem_452 : x⁻¹ ∈ z.A := hA (i := 1) (by norm_num) hxi
  have hfi : ∀ f : S, Alg_102 (G^[2] g) E.y (f : E.K)⁻¹ := fun f =>
    (hL.1 E (G g) f f (hS f).2 (hS f).2).2.2.2.1
  let a : S ⊕ Unit ⊕ Unit ⊕ Unit → E.K := Sum.elim (fun f => twisted_derivative D τ b f)
    (Sum.elim (fun _ => x) (Sum.elim (fun _ => x⁻¹) fun _ => (twisted_derivative D τ b x)⁻¹))
  let small : S → E.K := fun f =>
    if w (z.val f) = 1 then twisted_derivative D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹
  have hFa : E.Inv_100 (G^[7] g) a := by
    refine ⟨h_le_3157, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit]
      have h3 := hG.add_le_iterate_succ_of_le_iterate_2 3 g
      have := hG.lev_100 (i := 3) (x := card S) (y := 3) (h_le_2444.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
        (by omega)
      have h4 : G^[3 + 1] g ≤ G^[7] g := h7 (by norm_num)
      omega
    · rintro (f | _ | _ | _)
      · exact h_loc_12721 f
      · exact alg_111 (hG.le_iterate_of_growth 7 g) hx
      · exact alg_111 (h7 (i := 1) (by norm_num)) hxi
      · exact h_integrable_55
  have h_ne_zero_193 : E.Inv_100 (G^[7] g) small := by
    refine ⟨h_le_3157, h_le_2444.trans (h7 (by norm_num)), fun f => ?_⟩
    show Alg_102 (G^[7] g) E.y
      (if w (z.val f) = 1 then twisted_derivative D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)
    split_ifs
    · exact h_loc_12721 f
    · exact alg_111 (h7 (i := 1) (by norm_num)) (hS f).2
    · exact alg_111 (h7 (by norm_num)) (hfi f)
  have h_loc_11361 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (small k)) := by
    intro O hO ha
    by_contra szp_100
    push Not at szp_100
    have hmem : ∀ i, O.valuation (algebraMap E.K _ (a i)) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (ha i)
    have hxv : O.valuation (algebraMap E.K _ x) = 1 := by
      refine le_antisymm (hmem (.inr (.inl ()))) ((O.valuation.one_le_val_iff ((map_ne_zero _).2 h_loc_7303)).2 ?_)
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inl ())))
    have h_loc_1999 : 1 ≤ O.valuation (algebraMap E.K _ (twisted_derivative D τ b x)) := by
      refine (O.valuation.one_le_val_iff ((map_ne_zero _).2 eva_108)).2 ?_
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inr ())))
    have hunit : ∀ f : S, valuation_le_one_and_strict_if_unit_value O True (algebraMap E.K _ (twisted_derivative D τ b f)) (algebraMap E.K _ f) := by
      intro f
      refine ⟨hmem (.inl f), fun _ hf1 => ?_⟩
      have hk : O.valuation (algebraMap E.K _
          (if w (z.val f) = 1 then twisted_derivative D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)) < 1 :=
        szp_100 f
      split_ifs at hk
      · exact hk
      · exact absurd hf1 hk.ne
      · rw [map_inv₀, map_inv₀, hf1, inv_one] at hk; exact absurd hk (lt_irrefl 1)
    exact absurd h_loc_1999 (not_le.2 ((com_102 O hO True hunit).2 trivial hxv))
  have hwa : ∀ i, w (z.val (a i)) ≤ 1 := by
    rintro (f | _ | _ | _)
    · exact (h_loc_2824 f.1 (hS f).1 (hS f).2).1
    · exact hx1.le
    · show w (z.val x⁻¹) ≤ 1
      rw [map_inv_of_mem z hxA h_mem_452, map_inv₀, hx1, inv_one]
    · show w (z.val (twisted_derivative D τ b x)⁻¹) ≤ 1
      rw [map_inv_of_mem z h_le_5125 h_mem_454, map_inv₀, h_le_5827, inv_one]
  obtain ⟨N', hN', h_loc_17238, k, hk⟩ := h_mem_1980 E (G^[7] g) _ S a small hFa h_ne_zero_193 h_loc_11361 F z w hgen hwa
  rw [hs1, abs_val_nat_eq_one_of_factorial w hna hfac h_loc_17238 (h_le_6503 hN'), one_mul] at hk
  have hlt : w (z.val (small k)) < 1 := by
    show w (z.val
      (if w (z.val k) = 1 then twisted_derivative D τ b k else if w (z.val k) < 1 then k else (k : E.K)⁻¹)) < 1
    split_ifs with h1 h2
    · exact (h_loc_2824 k.1 (hS k).1 (hS k).2).2 h1 hτ1
    · exact h2
    · rw [map_inv_of_mem z (hA (i := 1) (by norm_num) (hS k).2) (hA (by norm_num) (hfi k)), map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))
  exact absurd hk (not_le.2 hlt)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
