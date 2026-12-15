import P.QuadraticGrowthSequence_M47429
import P.ResidueCongrMul_M48751

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Matrix Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open Fintype (card)

namespace coefficient_condition_1

theorem exists_of_independent_powers_and_det {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, hlo_136, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, hlo_136, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem rational_eval_of_projective_valuation {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])

theorem add_pow_le_polynomial_size (a β : ℕ) : a + 2 ^ β ≤ polynomial_size_bound_4 a β := by
  unfold polynomial_size_bound_4
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith

theorem polynomial_size_bound_le_quadratic_growth (hM : matrix_independence_hypothesis) (a β : ℕ) : polynomial_size_bound_4 a β ≤ quadratic_growth_sequence a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem genus_sum_le_depth_mul_length (hM : matrix_independence_hypothesis) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 2 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < encard_ge_of_short_vector (a ^ 2 + 1) (quadratic_growth_sequence a β) :=
    (hM.1 _ _ (quadratic_growth_sequence a β) (quadratic_growth_sequence a β) le_rfl le_rfl).2.2.2.2.1
  have h_loc_102 : submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize quadratic_growth_sequence a β = A at h_loc_102 ⊢
  have h1 : 1000 ≤ submodule_dimension_bound_of_span A 1 := by simp [submodule_dimension_bound_of_span]
  have h12 : submodule_dimension_bound_of_span A 1 ≤ submodule_dimension_bound_of_span A 4 := genus_bound_mono A (by norm_num)
  have h_loc_19667 : submodule_dimension_bound_of_span A 2 ≤ submodule_dimension_bound_of_span A 4 := genus_bound_mono A (by norm_num)
  have h_lt_190 : submodule_dimension_bound_of_span A 1 ≤ submodule_dimension_bound_of_span A 5 := genus_bound_mono A (by norm_num)
  have h_loc_15699 : submodule_dimension_bound_of_span A 9 = submodule_dimension_bound_of_span A 4 * submodule_dimension_bound_of_span A 5 := by rw [← genus_bound_add]
  have hc : 2 * submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4 + 4 ≤ submodule_dimension_bound_of_span A 9 := by
    rw [h_loc_15699]; nlinarith [Nat.mul_le_mul_left (submodule_dimension_bound_of_span A 4) (h1.trans h_lt_190)]
  calc L + 2 * submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4 + 3
      ≤ (2 * submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4) hL]
    _ ≤ submodule_dimension_bound_of_span A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h_loc_102

theorem scaled_sq_mul_pow_le_two_pow_size {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := two_le_twice_floor_exp_add_one L₃
  have haS : a ≤ size L₃ := ha.trans (one_add_sum_pos_and_ge L₃)
  have h_loc_5999 : β ≤ size L₃ := hβ.trans (one_add_sum_pos_and_ge L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have integral_polynomial_data_1 : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have h_loc_9582 : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (integral_polynomial_data_1 ▸ polynomial_size_bounds_mono_2 hD)
  have polynomial_differentiation : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left polynomial_differentiation 2)
          (Nat.pow_le_pow_right (by norm_num) h_loc_5999)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4

theorem height_le_of_sum_bounds {a n d β : ℕ} {J height_one_prime_weight Λ' Λ : ℝ} (hnd : n + d ≤ a) (blo_104 : 0 ≤ J) (h_ne_zero_58 : 0 ≤ height_one_prime_weight)
    (h_ne_zero_180 : height_one_prime_weight ≤ J / (2 ^ (β + 3) * a ^ 2)) (h_loc_20888 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (hlo_102 : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (height_one_prime_weight + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg blo_104 (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have h_ne_zero_699 : 0 ≤ W := div_nonneg blo_104 hP.le
  have differential_control_of_integrality : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := hlo_102
  have hsum : height_one_prime_weight + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [h_loc_20888, e2]; rw [differential_control_of_integrality] at h_ne_zero_180; linarith
  have h_loc_544 : 0 ≤ height_one_prime_weight + Λ' + 2 * Λ + n := by
    rw [h_loc_20888, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (height_one_prime_weight + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum h_loc_544 (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg blo_104 (by positivity); linarith

theorem prime_level_growth_bound {a β : ℕ} {T Q prime_level J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * prime_level ≤ J) (hl : 1 / 2 ≤ prime_level) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * prime_level) + a) * 4 ≤ J := by
  have h1 : 2 * (T * prime_level) + a ≤ (2 * T + 2 * a) * prime_level := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * prime_level - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * prime_level) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * prime_level) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * prime_level) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * prime_level := by ring
    _ ≤ Q * prime_level := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ

end coefficient_condition_1

open coefficient_condition_1 in
theorem number_field_polynomial_theorem : coefficient_condition_1 := by
  intro hB hR hM hRA hRoot h_loc_24806 h_le_3634 hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD hme_102 hc
  have h_lt_325 : 0 < L := hD.2.2.1
  have h_le_1793 := polynomial_size_bound_le_quadratic_growth hM a β
  have h_loc_16313 := add_pow_le_polynomial_size a β
  have h_lt_1211 : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := genus_sum_le_depth_mul_length (a := a) (β := β) hM h_lt_325
  set A := quadratic_growth_sequence a β with h_arg_14139
  set D := depth a β * L with h_arg_1973
  have hsA : 𝒢.s ≤ A := hD.1
  have h_loc_18930 : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_loc_12459 : card σ ≤ A := by have := hT.1; omega
  obtain ⟨h_loc_5792, hle_126⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, com_102, house_zero_2, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT h_le_1793 hsA h_loc_18930 hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, h_arg_4427, hE⟩ := h_loc_24806 F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD hme_102
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst com_102
  have hR1 : 𝒢'.ArithmeticScaleConditions A X (L + submodule_dimension_bound_of_span A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((hle_126 A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := genus_bound_mono A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, fin_100, NormalizedWeightCoordinates, hind, hrows, hrank, h_loc_752, hA1, hP⟩ :=
    h_le_3634 F σ (Fin r) 𝒢' A X (L + submodule_dimension_bound_of_span A 1) (collapse_dual_numbers R) ξ V hR1 h_loc_12459 (fun l => (hU.2 l).1) house_zero_2
      hT.2.2.2.2
  have hbound : ∀ i, Bounded_1 (size (L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2)) (collapse_dual_numbers R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (collapse_dual_numbers R i) 0).1
      (by have := one_add_sum_pos_and_ge (L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2) r s e (collapse_dual_numbers R) P (𝒢'.z.val ∘ ξ) V fin_100 hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 h_loc_752 hA1 hP with
    h_loc_16384 | ⟨H, h_ne_zero_173, hHs, h_loc_9833⟩ | hcomp
  · left
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := h_loc_16384
    exact ⟨H, h_ne_zero_173, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (polynomial_size_bounds_mono_2 (by omega))) h_loc_24104, h_loc_9833⟩
  ·
    exfalso
    set L₃ := L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4 with h_loc_1885
    set fin_108 := X ^ 2 ^ size (L₃ + submodule_dimension_bound_of_span A 1) with hXB
    have h_le_7755 : X ^ 2 ^ size L₃ ≤ fin_108 :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (polynomial_size_bounds_mono_2 (by omega)))
    have h_loc_10496 : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have h_le_8083 : X ≤ fin_108 := (Nat.le_self_pow (by positivity) X).trans h_le_7755
    have hy : ∀ i, 𝒢'.EquivariantDomainMap fin_108 L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.equivariant_domain_map_mono_1 hX1 h_le_8083 (by omega) (hU.2 _).1
    have h_le_5022 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A fin_108 L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact le_two_pow_of_le (by omega)) hy (projective_point_field_condition_mono_1 h_loc_10496 h_le_7755 le_rfl hHs)
    have h_loc_13445 : 𝒢'.ArithmeticScaleConditions A fin_108 (L₃ + submodule_dimension_bound_of_span A 1) 0 :=
      hRA F 𝒢 𝒢' ε A fin_108 _ 0 hsurj
        ((hle_126 A (L₃ + submodule_dimension_bound_of_span A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [genus_bound_zero]; omega))
    have height_cons_one_le_sum : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(place_aeval 𝒢'.z _ (fun i => (hy i).1) H).2]; exact h_loc_9833
    exact ((hR F 𝒢' A fin_108 (L₃ + submodule_dimension_bound_of_span A 1)).2.2.2.2.1 _ h_loc_13445 hf).1 (rational_eval_of_projective_valuation hind h_ne_zero_173) height_cons_one_le_sum
  ·
    right
    have h_loc_13491 : (E * NormalizedWeightCoordinates).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E NormalizedWeightCoordinates (isUnit_iff_ne_zero.mpr h_arg_4427), hrank]
    obtain ⟨I, hI⟩ := exists_of_independent_powers_and_det (E * NormalizedWeightCoordinates) h_loc_13491
    obtain ⟨N, lie_103, h_arg_6676, h_loc_23654⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.exists_complementary_rank_minor 𝒢'.D ξ = (E * NormalizedWeightCoordinates).submatrix I id * fin_100 := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at h_loc_23654
    have hle_124 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have h_le_3053 : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have h_loc_16021 : 0 ≤ J := le_trans (by positivity) h_loc_5792
    have log_height_nat_cast_le_finrank_mul := scaled_sq_mul_pow_le_two_pow_size (a := a) (β := β) (L₃ := L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
    have hlo_102 := prime_level_growth_bound (a := a) (β := β) hcast h_loc_5792 h_le_3053
    unfold directional_valuation_estimate
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 2 + submodule_dimension_bound_of_span A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V fin_100 ((E * NormalizedWeightCoordinates).submatrix I id) lie_103
      (mul_nonneg (pow_nonneg zero_le_two _) hle_124)
      (div_nonneg h_loc_16021 (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) h_loc_752 hI hcomp h_loc_23654
      a' b' ha' hb').trans ?_
    gcongr
    exact height_le_of_sum_bounds (by have := hT.1; omega) h_loc_16021 (Real.log_natCast_nonneg N) h_arg_6676 rfl
      (mul_nonneg (pow_nonneg zero_le_two _) hle_124) hlo_102

end w_arith.V.number_field_polynomial_2
