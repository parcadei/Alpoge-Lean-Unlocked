module
public import P.AffineRatioCover_M31523

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

private lemma relation_space_bound_nonneg {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : rational_subspace_height_bound W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold system_height_weight; exact logHeight_nonneg _) hB

private lemma relation_space_bound_mono {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : rational_subspace_height_bound W b) (hb : b ≤ b') : rational_subspace_height_bound W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩

private lemma relation_space_bound_bot {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    rational_subspace_height_bound (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold system_height_weight
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb

private lemma rational_relation_space_zero (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.rational_relation_space v Ψ 0 = ⊥ := by
  unfold Germ.rational_relation_space
  simp

private lemma rational_relation_space_mono (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.rational_relation_space v Ψ i ≤ 𝒢.rational_relation_space v Ψ j := by
  unfold Germ.rational_relation_space
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩

private lemma evaluation_mem_rational_relation_space_one (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.rational_relation_space v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

private lemma matrix_condition_of_family_comparison (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.placewise_integral_shift_decomposition g v Ψ j) : 𝒢.placewise_integral_shift_decomposition F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩

private lemma exists_common_denominator_finset {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega

private lemma iterate_window_lower_bound (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith

private lemma hundred_mul_fourth_power_lt (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (h_loc_18930 : A ≤ L') (hX : 2 ≤ X)
    (blo_104 : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := iterate_window_lower_bound A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h_loc_18930)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have h_loc_5194 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_le_3053 : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have abv_100 : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have h_ne_zero_1198 : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right abv_100 (by linarith)) blo_104
  have h_loc_9582 : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos h_ne_zero_1198 4]
  linarith

private lemma log_nonneg_and_size_bound (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (matrix_comparison_of_local_data : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (blo_104 : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have h_le_1577 : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have h_loc_14849 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h_loc_4606 : (h : ℝ) ≤ A := by exact_mod_cast hh
  have h_loc_23798 : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast matrix_comparison_of_local_data
  have h_ne_zero_861 : (0 : ℝ) ≤ A := by linarith
  have h_le_4945 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have h_le_7356 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h_le_1946 : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have h_le_3315 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg h_le_7356 (mul_nonneg (Nat.cast_nonneg _) h_le_3315)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR h_le_1946 h_le_3315 h_ne_zero_861
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have matrix_differential_eq : (0 : ℝ) ≤ A ^ 4 := by positivity
  have hlo_102 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul h_loc_4606 h_loc_23798 (Nat.cast_nonneg _) h_ne_zero_861
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have spe_100 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul h_loc_23798 (by linarith only [e2, hnR]) (by positivity) h_ne_zero_861
    have finite_prime_condition_of_max_valuation_diff : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [spe_100, finite_prime_condition_of_max_valuation_diff, hA2, matrix_differential_eq, blo_104]
  refine ⟨hS0, hlo_102, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, matrix_differential_eq, blo_104]
  · rw [lt_div_iff₀ h_lt_380]
    have integral_polynomial_hypothesis_of_aux_conditions : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ h_lt_380.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, h_loc_14849]
    linarith only [integral_polynomial_hypothesis_of_aux_conditions, hlo_102]

theorem prime_linear_independence_4 : prime_linear_independence_condition_3 := by
  intro hD h_loc_8440 hIB intermediate_field_matrix_2 h_arg_12570 hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' degree_budget hhk h_loc_9909 backward_orbit_weight
    h_loc_18598 hli hcomm h_arg_7810 h_arg_1562
  classical
  obtain ⟨hsA, h_loc_18930, h_lt_325, hX2, -⟩ := id h_loc_9909
  obtain ⟨h_loc_24652, hDL⟩ := (h_loc_8440 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_loc_9909
  have h_le_7101 : 1 ≤ j₀ := by omega
  have ten_101 : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ h_le_7101
  have hn2 : 2 ≤ card ν := by omega
  have h_loc_18354 : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := h_arg_7810.1
  have h_lt_382 : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have weighted_polynomial_element_1 : h ≤ a' := by omega
  have h_loc_24641 : k ≤ a' := by omega
  have h_le_3546 : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have abv_100 : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have h_le_2643 : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_le_1793 : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := backward_orbit_weight.1.1
    omega
  have h_loc_3226 : ∀ i ≤ 6, submodule_dimension_bound_of_span a' i ≤ submodule_dimension_bound_of_span a' 6 := fun i hi => by
    unfold submodule_dimension_bound_of_span
    exact Nat.pow_le_pow_right (by omega) hi
  have h_le_4760 : submodule_dimension_bound_of_span a' 5 + submodule_dimension_bound_of_span a' 2 ≤ submodule_dimension_bound_of_span a' 6 := by
    unfold submodule_dimension_bound_of_span
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have h_loc_10886 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + submodule_dimension_bound_of_span a' k₁ ≤ submodule_dimension_bound_of_span a' 6 → 𝒢.ArithmeticScaleConditions a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have h_loc_15676 : 100 * (a' : ℝ) ^ 4 < J :=
    hundred_mul_fourth_power_lt a' (L + submodule_dimension_bound_of_span a' 6) X J (by omega) (by omega) hX2 h_loc_24652
  clear h_loc_24652
  have h_loc_20317 : 𝒢.ArithmeticScaleConditions a' X L 5 := by simpa using ready 0 5 (by simpa using h_loc_3226 5 (by norm_num))
  have h_le_7490 : 𝒢.ArithmeticScaleConditions a' X L 4 := by simpa using ready 0 4 (by simpa using h_loc_3226 4 (by norm_num))
  have h_loc_22805 : 𝒢.ArithmeticScaleConditions a' X (L + submodule_dimension_bound_of_span a' 5) 2 := ready _ 2 h_le_4760
  have h_le_8790 : submodule_dimension_bound_of_span a' 5 ≤ submodule_dimension_bound_of_span a' 6 := h_loc_3226 5 (by norm_num)
  clear hDL h_loc_3226 h_le_4760 ready
  have h_le_6231 : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.EquivariantDomainMap X L₀ g → 𝒢.EquivariantDomainMap X L₁ g := fun L₀ L₁ g hL hg =>
    (h_loc_8440 ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have h_loc_12426 : ∀ l, 𝒢.EquivariantDomainMap X L (Ψ l) := fun l => (h_arg_7810.2 l).1
  have h_loc_24784 := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ h_le_7490 hnA (by omega) h_loc_18598 h_loc_12426).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have h_loc_9102 : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (h_arg_7810.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, hlo_102, h_arg_10971, h_loc_4021⟩ := log_nonneg_and_size_bound a' (card ν) h k r J h_le_3546 hn2 hnA weighted_polynomial_element_1 hk h_loc_24641 h_le_1793 h_loc_15676
  have h_ne_zero_173 : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [h_arg_10971, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, rational_subspace_height_bound (𝒢.rational_relation_space v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.exists_extension_with_rational_approximation a' X (L + submodule_dimension_bound_of_span a' 6) J f v (J / k) →
      rational_subspace_height_bound (𝒢.rational_relation_space v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.rational_relation_space v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => intermediate_field_matrix_2 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ h_loc_20317 h_le_2643 (by have := i.isLt; omega) h_loc_18598 h_loc_12426 (hS i (by have := i.isLt; omega))
    choose N g hgU h_loc_10879 h_loc_20745 using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have h_loc_11165 : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have finite_prime_condition_of_max_valuation_diff : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have integral_polynomial_hypothesis_of_aux_conditions : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have h_loc_5662 : ∀ x, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact h_le_6231 _ _ _ (by omega) (backward_orbit_weight.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have h_ne_zero_1063 : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (backward_orbit_weight.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have h_loc_16021 : 0 ≤ J := by linarith only [h_arg_10971, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have h_loc_13657 : 𝒢.IterateUpperBound a' X (L + submodule_dimension_bound_of_span a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨h_le_6231 _ _ _ (by omega) (h_loc_5662 x), h_ne_zero_1063 x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := backward_orbit_weight.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := backward_orbit_weight.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => h_loc_10879 (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast h_loc_11165
        have adj_101 : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc adj_101
        have projection_eq_of_bracket_eq_zero : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left h_arg_10971 (by positivity)
        have transpose_mul_form_eq_form_mul : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have closed_pair_orbit_bound : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have h_loc_16004 : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have h_loc_3946 := mul_le_mul_of_nonneg_right h_loc_16004 h_loc_16021
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, h_loc_3946]
    have h_le_2180 : ∀ i ≤ j, 𝒢.placewise_integral_shift_decomposition (Sum.elim f f') v Ψ i := by
      intro i hi
      refine matrix_condition_of_family_comparison 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (h_loc_20745 ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have h_linIndep_41 : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.exists_complementary_rank_minor v (Sum.elim f f')) (Real.exp (J / k)) (fun x => h_ne_zero_1063 x) h_linIndep_41 (Real.exp_pos _)
      with h_mem_130 | hSB
    · exact (hno ⟨_, f', h_loc_13657, h_mem_130⟩).elim
    have h_ne_zero_1014 : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(h_loc_5662 x).1, h_ne_zero_1063 x, fun i => ((h_loc_8440 ℚ 𝒢 a' X (L + submodule_dimension_bound_of_span a' 5)).2.2.2.2.2.1 _ (v i) h_loc_22805
        (h_loc_5662 x) fun t => h_le_6231 _ _ _ (by omega) (h_loc_18598.2 i t)).1⟩
    have h_loc_6705 : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, iterated_derivation v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (h_loc_24784 ℓ (by omega) l).1
    obtain ⟨p, hp, h_loc_3168⟩ := h_arg_12570 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) h_ne_zero_1014 h_loc_6705 h_le_2180 (by positivity) hcomm h_loc_9102 hSB
    have form_nonneg_of_mem : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have exh_100 : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul form_nonneg_of_mem (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [exh_100] at h_loc_3168
    have hm : Module.finrank ℚ (𝒢.rational_relation_space v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.rational_relation_space v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.rational_relation_space v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left h_arg_1562 (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [h_loc_4021])
    refine ⟨relation_space_bound_mono h_loc_3168 (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.rational_relation_space v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have eval_zero_combination_eq_sq : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at degree_budget ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ eval_zero_combination_eq_sq
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := relation_space_bound_nonneg h_loc_3168
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have h_loc_16303 : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize h_loc_17124 : Real.log (card ν) + r * Real.log 12 = S at hnn h_loc_4021 hlo_102
    have hc : 0 < J / k - S := by linarith only [h_loc_4021]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left h_arg_1562 (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right h_loc_16303 hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have h_loc_14860 : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left h_loc_14860 hnpos
    have abv_100 := mul_le_mul_of_nonneg_left h4 h_lt_380.le
    have h_loc_12468 : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [h_loc_12468] at h5
    linarith only [abv_100, h5, hlo_102]
  by_cases hSA : 𝒢.exists_extension_with_rational_approximation a' X (L + submodule_dimension_bound_of_span a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have exists_residue_derivation_bounds : ∀ j ≤ card ν, ∀ i ≤ j,
      rational_subspace_height_bound (𝒢.rational_relation_space v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.rational_relation_space v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [rational_relation_space_zero]
      exact ⟨relation_space_bound_bot h_ne_zero_173, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.rational_relation_space v Ψ 1 ≠ ⊥ := fun h0 => by
    have := evaluation_mem_rational_relation_space_one 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact h_loc_9102 this
  obtain ⟨j, hj1, hjn, h_loc_21485⟩ := exists_common_denominator_finset (fun j => 𝒢.rational_relation_space v Ψ j)
    (fun i j hij => rational_relation_space_mono 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨h_arg_2355, hTop⟩ := exists_residue_derivation_bounds j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ h_loc_20317 hnA (by omega) (by omega) h_loc_18598
    h_loc_12426 h_arg_2355 h_loc_21485 hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨h_le_6231 _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [h_arg_10971, show (0 : ℝ) ≤ card ν ^ 2 by positivity]

end w_arith.V.number_field_polynomial_2
