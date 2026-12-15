import P.JacobianEqLogDerivFirst_M88207
import P.FgTopOfPolynomialReconstruction_M90978
import P.MajorantIterateMono_M56335
import P.EffectiveFormBoundMono_M83746
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open AbcStatement_1 MvPolynomial NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition
open w_arith.MonotoneChainCompleteness.ArithmeticValuations.valuation_chain_reduction (jacobian_eq_prod_inv independent_germ_family_bound)

variable {d : ℕ}

private def thr_101 (a : Fin (d + 2)) : MvPolynomial (Fin (d + 1)) ℤ := Fin.cases 0 X a

variable (d) in
private def boundary_1 : MvPolynomial (Fin (d + 1)) ℤ := ∏ p ∈ Finset.univ.offDiag, (thr_101 p.1 - thr_101 p.2)

private theorem boundary_is_homogeneous :
    (boundary_1 d).IsHomogeneous (∑ _ ∈ (Finset.univ : Finset (Fin (d + 2))).offDiag, 1) :=
  have h : ∀ a : Fin (d + 2), (thr_101 a).IsHomogeneous 1 :=
    Fin.cases (isHomogeneous_zero _ _ _) fun b => isHomogeneous_X _ b
  IsHomogeneous.prod _ _ _ fun p _ => (h p.1).sub (h p.2)

private theorem eval_binary_vandermonde {F : Type} [CommRing F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) :
    aeval (y ∘ Fin.succ) (boundary_1 d) = ∏ p ∈ Finset.univ.offDiag, (y p.1 - y p.2) := by
  have h : ∀ a, aeval (y ∘ Fin.succ) (thr_101 a) = y a := Fin.cases (by simp [thr_101, h₀]) fun b => by simp [thr_101]
  simp [boundary_1, h]

private theorem boundary_degree_bound : Bounded_1 ((d + 2) * (d + 2) * 2) (boundary_1 d) := by
  have h : ∀ a : Fin (d + 2), Bounded_1 1 (thr_101 a) :=
    Fin.cases (bombieri_lang_height_conjecture_holds_1 _ Unit 1 1 0 0).2.1 (bombieri_lang_height_conjecture_holds_1 _ Unit 1 1 0 0).2.2.1
  refine effective_form_bound_mono ?_ ((bombieri_lang_height_conjecture_holds_1 _ _ 2 2 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun p _ => ?_).2
  · simp [Finset.offDiag_card]
  · rw [sub_eq_add_neg]
    exact (bombieri_lang_height_conjecture_holds_1 _ Unit 1 1 _ _).2.2.2.2.2.1 (h _) ((bombieri_lang_height_conjecture_holds_1 _ Unit 1 1 _ 0).2.2.2.2.1 (h _))

private theorem aeval_boundary_ne_zero (X : CharZeroCoordinateData d) : aeval (X.y ∘ Fin.succ) (boundary_1 d) ≠ 0 := by
  rw [eval_binary_vandermonde X.zero]
  exact Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (X.injective.ne (Finset.mem_offDiag.1 hp).2.2)

private theorem chart_of_boundary_valuation_one (X : CharZeroCoordinateData d) (O : ValuationSubring X.K) (hO : ∀ q : ℚ, (q : X.K) ∈ O) (c : X.K)
    (hx : ∀ i : Fin (d + 1), X.y i.succ / c ∈ O)
    (h : O.valuation (aeval (fun i : Fin (d + 1) => X.y i.succ / c) (boundary_1 d)) = 1) : X.Num_100 O := by
  have mem : ∀ a, X.y a / c ∈ O := Fin.cases (by simp [X.zero]) hx
  rw [show (fun i : Fin (d + 1) => X.y i.succ / c) = (fun a => X.y a / c) ∘ Fin.succ from rfl,
    eval_binary_vandermonde (by simp [X.zero]), map_prod, Finset.prod_eq_one_iff_of_le_one' fun p _ =>
      (O.valuation_le_one_iff _).2 (O.toSubring.sub_mem (mem _) (mem _))] at h
  have hc : O.valuation c = 1 := by simpa [X.zero, X.one] using h (1, 0) (by simp)
  refine ⟨⟨hO, fun a => ?_⟩, fun a b hab => ?_⟩
  · have := (O.valuation_le_one_iff _).2 (mem a)
    rwa [map_div₀, hc, div_one, O.valuation_le_one_iff] at this
  · simpa [← sub_div, hc] using h (a, b) (by simpa using hab)

private theorem mem_bad_places_of_boundary_small {F : Type} [Field F] [NumberField F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) (h₁ : y 1 = 1)
    (w : FinitePlace F) (b : Fin (d + 1)) (e : ℕ) (h : w (aeval (y ∘ Fin.succ) (boundary_1 d)) < w (y b.succ) ^ e) :
    w ∈ exceptional_places y := by
  by_contra hw
  simp only [exceptional_places, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hw
  have one : ∀ i j, i ≠ j → w (y i - y j) = 1 := fun i j hij => le_antisymm
    (by simpa [h₀, h₁] using hw 1 0 i j one_ne_zero) (by simpa [h₀, h₁] using hw i j 1 0 hij)
  have hb : w (y b.succ) = 1 := by simpa [h₀] using one b.succ 0 (Fin.succ_ne_zero b)
  rw [eval_binary_vandermonde h₀, map_prod, Finset.prod_eq_one fun p hp => one _ _ (Finset.mem_offDiag.1 hp).2.2, hb] at h
  simp at h

private theorem exists_quartic_duplication_matrix (count : AffineRatioCover.arithmetic_mv_polynomial_condition_1) (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) {G : ℕ → ℕ} (hG : Num_100 G)
    (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (small : exists_common_form_multiplier G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (height_bound_of_error_estimate : polynomial_submodule_integrality_condition.height_bound_with_error e err)
    {g : ℕ} (X : CharZeroCoordinateData d) (hy : X.Inv_100 g X.y) : ∃ m : ℕ, 0 < m ∧ ∀ (F : Type) [Field F] [NumberField F]
      (y : Fin (d + 2) → F), Function.Injective y → Specialises_1 X.y y →
      Exceptional_1 (e (G^[5] g) (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        finite_place_set_weight (exceptional_places y) / finrank ℚ F + err (G^[5] g) m (finrank ℚ F) (Real.log |(discr F : ℝ)|) / m := by
  classical
  obtain ⟨m, j, f, hm, h_le_2117, hgm, hf, hsize, complex_function_pairing⟩ := small g d X hy
  refine ⟨m, hm, fun F _ _ y hinj hspec => ?_⟩
  set P := X.unit_torsion_decomposition boundary_is_homogeneous (aeval_boundary_ne_zero X) with h_loc_20177
  have hd : d + 2 ≤ G^[0] g := hy.1
  have hP : ∀ i, 2 ≤ i → height_index_condition (G^[i] g) P X.index := fun i hi => X.height_index_of_bounded _ _
    ⟨hG.up hd (Nat.zero_le i), fun a => alg_111 (hG.le_iterate_of_growth i g) (hy.2 a)⟩ (effective_form_bound_mono
      (hG.up (hG.mat_101 (hG.mat_101 hd hd) (hG.up (le_trans (by omega) hd) (Nat.zero_le 1))) hi) boundary_degree_bound)
  have hm₁ : m + j ≤ G^[1] g := h_le_2117
  have variable_degree_and_coeff_sum_le := fun {σ : Type} (i : σ) => (bombieri_lang_height_conjecture_holds_1 σ Unit 1 1 0 0).2.2.1 i
  have bounded_pow_mul_bound := fun {σ : Type} {s : ℕ} {p : MvPolynomial σ ℤ} => (bombieri_lang_height_conjecture_holds_1 σ Unit s s p 0).2.2.2.2.2.2.2.1
  have matrix_bound_mul_1 := fun {σ : Type} {s t : ℕ} {p q : MvPolynomial σ ℤ} => (bombieri_lang_height_conjecture_holds_1 σ Unit s t p q).2.2.2.2.2.2.1
  let E : FinitelyIndexedField := ⟨X.K, Fin X.n, P.x ∘ X.index, (hP 2 le_rfl).2.1⟩
  have hquot : ∀ i, Quo_100 (G^[5] g) P.x (P.x i ^ j * f / P.der_117 (P.x ∘ X.index) ^ m) := fun i => by
    have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp
    have h₄ : Alg_102 (G (G^[3] g)) E.y (P.x i ^ j * f / P.der_117 (P.x ∘ X.index) ^ m) := by
      refine (exists_bihomogeneous_coordinates.2.1 E _ (Option (Fin (d + 1)))).1 (fun o => o.elim f P.x) _ ?_
        ⟨MvPolynomial.X (some i) ^ j * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.index c))) ^ m, 1,
          ?_, ?_, by simp, ?_⟩
      · rintro (_ | b)
        · change Alg_102 _ ((X.y ∘ Fin.succ) ∘ X.index) f
          rw [X.comp_succ_index]
          exact alg_111 (hG.up (i := 1) le_rfl (by norm_num)) hsize
        · exact (hP 3 (by norm_num)).2.2.1 b
      · refine effective_form_bound_mono ?_ (matrix_bound_mul_1 (matrix_bound_mul_1 (bounded_pow_mul_bound (variable_degree_and_coeff_sum_le _) j) (variable_degree_and_coeff_sum_le _)) (bounded_pow_mul_bound
          ((bombieri_lang_height_conjecture_holds_1 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => variable_degree_and_coeff_sum_le _).2 m))
        refine hG.lev_100 (hG.up (le_trans (by omega) hm₁) (by norm_num)) (hG.mat_101 (le_trans (by omega) hm₁) ?_)
        simpa using hG.up (hn.trans hd) (Nat.zero_le 1)
      · exact effective_form_bound_mono (Nat.zero_le _) (by simpa using bounded_pow_mul_bound (variable_degree_and_coeff_sum_le none) 0)
      · simp [jacobian_eq_prod_inv (X.admissible_height_index_of_adapted_basis _ (aeval_boundary_ne_zero X)), P]
    rw [Function.iterate_succ_apply' G 4]
    rw [← Function.iterate_succ_apply' G 3] at h₄
    exact exists_bihomogeneous_coordinates.2.2.2.2.1 E _ _ P.x _ ⟨by simpa [E] using (independent_germ_family_bound (hP 4 (by norm_num))).1,
      by simpa using (independent_germ_family_bound (hP 4 (by norm_num))).2, (hP 4 (by norm_num)).2.2.1⟩ h₄ (P.integral_comparison_eq.ge trivial)
  have height_ratio_le : ∀ i, polynomial_submodule_integrality_condition.height_pair_condition P m 0 (P.x i ^ j * f) := fun i O b hO hx => by
    obtain ⟨u, hu, hle⟩ := complex_function_pairing i.succ O hO
    have eva_108 : derivation_height X.D u ≠ 0 := fun h => by
      simp [CharZeroCoordinateData.Le, h, hm.ne', hf, X.succ_coordinate_ne_zero] at hle
    refine ⟨u, by rwa [X.jacobian_eq_log_deriv_first], ?_, fun ⟨_, h⟩ => hu (chart_of_boundary_valuation_one X O hO.1 _ hx h)⟩
    rw [X.jacobian_eq_log_deriv_first, pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  have h₀ : y 0 = 0 := by simpa using hspec (MvPolynomial.X 0) (by simp [X.zero])
  have h₁ : y 1 = 1 := by
    have h := hspec (MvPolynomial.X 1 - 1) (by simp [X.one])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  refine (height_bound_of_error_estimate (G^[5] g) P X.index m 0 (d + 1) _ (fun i => MvPolynomial.X i ^ j) f⁻¹
    ⟨hP 5 (by norm_num), hG.up (hG.lev_100 (i := 1) (by omega) (hG.up (le_trans (by omega) hd) (by norm_num)))
      (by norm_num), hquot⟩ height_ratio_le
    (fun i => effective_form_bound_mono (hG.up (le_trans (by omega) hm₁) (by norm_num)) (bounded_pow_mul_bound (variable_degree_and_coeff_sum_le i) j))
    (fun i => by simp [mul_comm, hf]) F (y ∘ Fin.succ)
    (fun p hp => by simpa [aeval_rename] using hspec (rename Fin.succ p) (by rwa [aeval_rename]))).imp
    (by rw [X.comp_succ_index]; exact id) fun h => ?_
  have htail : logHeight (y ∘ Fin.succ) = logHeight y := by
    rw [← logHeight_cons_zero]
    congr 1
    exact funext (Fin.cases h₀.symm fun _ => rfl)
  have ten_101 : logHeight (fun i => aeval (y ∘ Fin.succ) (MvPolynomial.X i ^ j : MvPolynomial (Fin (d + 1)) ℤ)) =
      j * logHeight y := by
    rw [← htail, ← logHeight_pow]
    congr 1
    ext i
    simp
  have hr : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_loc_18314 : P.projective_height_1 (y ∘ Fin.succ) ≤ finite_place_set_weight (exceptional_places y) / finrank ℚ F := by
    rw [(count P F _).1]
    refine div_le_div_of_nonneg_right ((sums_1.1 F {w | AffineRatioCover.finite_place_point_condition_1 P (y ∘ Fin.succ) w} _).2
      (sums_1.2.1 F _ y hinj) fun w hw => ?_) hr.le
    obtain ⟨b, hb⟩ := hw 0
    exact mem_bad_places_of_boundary_small h₀ h₁ w b _ hb
  rw [ten_101, htail, mul_div_assoc] at h
  have ht : 0 ≤ logHeight y / finrank ℚ F := div_nonneg (logHeight_nonneg y) hr.le
  generalize logHeight y / finrank ℚ F = t at h ht
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hj : m * (1 - 1 / (g + 1) : ℝ) ≤ j := by
    have : (g : ℝ) * m ≤ (g + 1) * j := by exact_mod_cast hgm
    rw [one_sub_div hg.ne', ← mul_div_assoc, div_le_iff₀ hg]
    linarith
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ m * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le hg (by exact_mod_cast Nat.succ_le_succ (hG.le_iterate_of_growth 5 g))).trans
      (le_mul_of_one_le_left (by positivity) hm')
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), show (2 / (g + 1) : ℝ) = 2 * (1 / (g + 1)) by ring]
  have a₁ := mul_le_mul_of_nonneg_right hj ht
  have a₂ := mul_le_mul_of_nonneg_right hε ht
  have a₃ := mul_le_mul_of_nonneg_left h_loc_18314 (zero_le_one.trans hm')
  push_cast at h
  nlinarith

theorem logarithmic_valuation_estimate : logarithmic_bound_lift := by
  intro count sums_1 G₀ G G' le hL exists_bihomogeneous_coordinates small
  have hG := hL.1
  refine ⟨fun v g d X hy F _ _ y hinj hspec => ?_, fun v g d X hy F _ _ y hinj hspec => ?_⟩ <;>
    obtain ⟨m, hm, h⟩ := exists_quartic_duplication_matrix count sums_1 hG exists_bihomogeneous_coordinates small v X hy <;>
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  · have hb : G₀ (G^[5] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := (le _).trans (hL.le (hG.apply_le_iterate_succ (hG.lev_100
      (hG.iterate_le_size_add_mul le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_of_growth 5 _)))) (by norm_num))
    refine (h F y hinj hspec).imp (exceptional_mono_1 hb) fun h => h.trans (add_le_add le_rfl ?_)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    exact add_le_add le_rfl ((div_le_self (by positivity) hm').trans (Nat.cast_le.2 hb))
  · have hb : G₀ (G^[5] g) ≤ G' g := (le _).trans (hL.le (hG.apply_le_iterate_succ le_rfl) (by norm_num))
    refine (h F y hinj hspec).imp (exceptional_mono_1 hb) fun h => h.trans (add_le_add le_rfl ?_)
    have h_lt_952 := log_abs_number_field_discr_nonneg_1 F
    have hr : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    refine (div_le_self (by positivity) hm').trans ?_
    exact mul_le_mul (Nat.cast_le.2 hb) (add_le_add le_rfl (pow_le_pow_right₀ hr hb)) (by positivity) (by positivity)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
