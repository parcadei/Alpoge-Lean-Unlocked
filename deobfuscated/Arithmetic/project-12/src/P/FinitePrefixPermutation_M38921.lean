import P.FinitePrefixPermutation_M81749
import P.WeightEqOfOrderZero_M83519

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem finite_prefix_permutation : h_arg_14255.FinitePrefixPermutation := by
  intro K F _ _ _ D B T C Θ A P R hR h1 h2 h3
  choose θ a b using h2
  refine ⟨θ C.root, fun x => h1 x _ _ (a x) ?_⟩
  induction C.conn x with
  | refl => exact hR.refl _
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    exact hR.trans (hR.symm (h3 _ _ _ _ s (b y d) (b z d'))) ih

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F
theorem directional_valuation_constant_le_one (S : DirectionalValuationData 2 K F D) (hN : LocalBasisConditions K S.wei_121) (d : S.Dir) {c : K} (h : ‖c‖ ≤ 1) : S.w d (ι c) ≤ 1 := by
  rw [weight_eq_of_order_zero S d (S.const d c)]; simpa using (hN c 1).2 (by simpa using h)
theorem norm_lt_one_of_weight_lt_one (S : DirectionalValuationData 2 K F D) (hN : LocalBasisConditions K S.wei_121) (d : S.Dir) {c : K} (h : S.w d (ι c) < 1) : ‖c‖ < 1 := by
  rw [weight_eq_of_order_zero S d (S.const d c)] at h
  exact lt_of_not_ge fun z => h.not_ge (by simpa using (hN 1 c).2 (by simpa using z))
variable {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) {e e' : Σ x, (C.S x).Dir}
theorem directional_le_iff_of_ratio_mem (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : ∀ δ, x / y ∈ T δ) :
    (C.S e.1).w e.2 x ≤ (C.S e.1).w e.2 y ↔ (C.S e'.1).w e'.2 x ≤ (C.S e'.1).w e'.2 y := by
  obtain ⟨_, -, b⟩ := (C.edge _ _ he).2
  have := (b _ (h _)).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem valuation_sub_lt_one_of_edge (hl : quadratic_complex_condition C) (he : C.Edge e e') {g : F} (h : ∀ δ, g ∈ T δ) {c c' : K}
    (hc : (C.S e.1).w e.2 (ι c) ≤ 1) (h1 : (C.S e.1).w e.2 (g - ι c) < 1) (h2 : (C.S e'.1).w e'.2 (g - ι c') < 1) :
    (C.S e'.1).w e'.2 (ι c - ι c') < 1 := by
  have b := Valuation.map_add_le _ h1.le hc
  rw [sub_add_cancel] at b
  have := Valuation.map_sub_lt _ h2 (hl e e' he g (h _) c b h1)
  rwa [sub_sub_sub_cancel_left] at this

theorem complex_norm_estimate : h_arg_14255.binary_form_condition_1 := by
  intro K F _ _ _ D B T C b com_109 c c' e e' ne hl hN hg hq hc _ he s s'
  have pick : ∀ p q, ∃ i, (i = p ∨ i = q) ∧ (C.S e.1).w e.2 (b i) = max ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) ∧
      (C.S e'.1).w e'.2 (b i) = max ((C.S e'.1).w e'.2 (b p)) ((C.S e'.1).w e'.2 (b q)) := fun p q => by
    rcases le_total ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) with h | h
    · exact ⟨q, Or.inr rfl, (max_eq_right h).symm, (max_eq_right ((directional_le_iff_of_ratio_mem C he (ne q) fun δ => hq δ p q).1 h)).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left h).symm, (max_eq_left ((directional_le_iff_of_ratio_mem C he (ne p) fun δ => hq δ q p).1 h)).symm⟩
  obtain ⟨i, i0, ist_101, ite_101⟩ := pick 0 1
  obtain ⟨j, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := pick 2 3
  refine norm_lt_one_of_weight_lt_one _ (hN _) e'.2 ?_
  rw [map_sub]
  exact valuation_sub_lt_one_of_edge C hl he (fun δ => hg δ i j) (directional_valuation_constant_le_one _ (hN _) _ hc) (s i j i0 eventually_eq_of_equal_invariants ist_101 derivation_coordinate_eq_sum) (s' i j i0 eventually_eq_of_equal_invariants ite_101 deriv_eq_sub_base_value)

theorem complex_norm_bound : h_arg_14255.polynomial_extension_condition_16 := by
  intro K F _ _ _ D B T C a com_109 exists_rational_intertwiner_of_weight_vanishing extension_field e e' ne hl hN hg hq tendsto_coeff_sum_smul _ matrix_submodule_bound_combined h_loc_17035 t0 h_loc_14697 not_countable_image_ball he s s'
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → F, ∀ i, u i = algebraMap K F (exists_rational_intertwiner_of_weight_vanishing i - extension_field i) := ⟨_, fun _ => rfl⟩
  have triple_sub_one_mul_eq_zero : u 3 = 0 := by rw [hu, matrix_submodule_bound_combined, h_loc_17035, sub_zero, map_zero]
  have u0 : u 0 = u 1 + u 2 := by rw [hu, hu, hu, t0, h_loc_14697, ← map_add]; congr 1; ring
  have up : ∀ i, (C.S e'.1).w e'.2 (a i) = n746359 ((C.S e'.1).w e'.2) a →
      (C.S e.1).w e.2 (a i) = n746359 ((C.S e.1).w e.2) a := fun i h => by
    obtain ⟨k, hk⟩ := exists_valuation_eq_sup ((C.S e.1).w e.2) a
    exact le_antisymm (valuation_le_sup _ _ _)
      (hk.ge.trans ((directional_le_iff_of_ratio_mem C he (ne i) fun δ => hq δ k i).2 ((valuation_le_sup _ _ _).trans h.ge)))
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, i ≠ m → (C.S e'.1).w e'.2 (a i) = n746359 ((C.S e'.1).w e'.2) a := by
    by_cases h : ∃ m, (C.S e'.1).w e'.2 (a m) ≠ n746359 ((C.S e'.1).w e'.2) a
    · obtain ⟨m, h⟩ := h
      refine ⟨m, fun i hi => ?_⟩
      have := not_countable_image_ball (i, m) hi
      rcases max_choice ((C.S e'.1).w e'.2 (a i)) ((C.S e'.1).w e'.2 (a m)) with b | b
      · exact b.symm.trans this
      · exact (h (b.symm.trans this)).elim
    · exact ⟨0, fun i _ => by_contra fun z => h ⟨i, z⟩⟩
  have key : ∀ i j, i ≠ m → j ≠ m → ∀ x, x = u j - u i → (C.S e'.1).w e'.2 x < 1 := fun i j hi hj x hx => by
    have := valuation_sub_lt_one_of_edge C hl he (fun δ => hg δ i j) (by
      rw [map_sub]; exact Valuation.map_sub_le _ (directional_valuation_constant_le_one _ (hN _) _ (tendsto_coeff_sum_smul j)) (directional_valuation_constant_le_one _ (hN _) _ (tendsto_coeff_sum_smul i)))
      (s i j (up i (hm i hi)) (up j (hm j hj))) (s' i j (hm i hi) (hm j hj))
    rw [hx, hu, hu]
    convert this using 2
    simp only [map_sub]; ring
  obtain ⟨evr_100, blm_100⟩ : (C.S e'.1).w e'.2 (u 1) < 1 ∧ (C.S e'.1).w e'.2 (u 2) < 1 := by
    fin_cases m
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [triple_sub_one_mul_eq_zero, sub_zero]), key 3 2 (by decide) (by decide) _ (by rw [triple_sub_one_mul_eq_zero, sub_zero])⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 3 2 (by decide) (by decide) _ (by rw [triple_sub_one_mul_eq_zero, sub_zero])⟩
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [triple_sub_one_mul_eq_zero, sub_zero]), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
  intro i
  refine norm_lt_one_of_weight_lt_one _ (hN _) e'.2 ?_
  rw [← hu]
  fin_cases i
  · exact (congrArg _ u0).trans_lt (Valuation.map_add_lt _ evr_100 blm_100)
  · exact evr_100
  · exact blm_100
  · exact (congrArg _ triple_sub_one_mul_eq_zero).trans_lt (by simp)

end w_arith.ValueGroupArithmetic
