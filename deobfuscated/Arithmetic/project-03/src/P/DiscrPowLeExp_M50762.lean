module
public import P.FinitePlaceValuationNatCastLeOne_M62957
public import P.GradedFrameLatticeTransfer_M00559
import P.LogAbsDiscrNonneg_M08139

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem height_zpow {F : Type} [Field F] [NumberField F] (x : F) (e : ℤ) :
    ht (x ^ e) = (e.natAbs : ℝ) * ht x := by
  rcases e with n | n
  · simp [ht_pow]
  · rw [zpow_negSucc, height_axioms_inv, ht_pow]
    simp [Int.natAbs_negSucc]

private theorem exists_dyadic_upper_bound_with_log {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, x ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ∧ (e.natAbs : ℝ) * Real.log 2 ≤ |Real.log x| + 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2, ?_, ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have exc_100 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (n : ℝ) * Real.log 2 < Real.log x := by
      rw [← Real.log_zpow]
      exact Real.log_lt_log (zpow_pos two_pos _) hn1
    have h2 : Real.log x ≤ ((n + 1 : ℤ) : ℝ) * Real.log 2 := by
      rw [← Real.log_zpow]
      exact Real.log_le_log hx hn2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos exc_100, ← abs_mul]
    push_cast at h2 ⊢
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log x) <;> nlinarith

theorem exists_element_with_controlled_height_and_places {F : Type} [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    ∃ t : F, t ≠ 0 ∧ ht t ≤ |Real.log x| + 1 ∧ ∀ v : InfinitePlace F, x ≤ v t ∧ v t ≤ 2 * x := by
  obtain ⟨e, he1, intertwine_transformed_operator, h_loc_4200⟩ := exists_dyadic_upper_bound_with_log hx
  have wed_100 : ∀ v : InfinitePlace F, v ((2 : F) ^ e) = (2 : ℝ) ^ e := fun v => by
    rw [map_zpow₀]
    congr 1
    exact_mod_cast v.map_natCast 2
  refine ⟨(2 : F) ^ e, zpow_ne_zero _ two_ne_zero, ?_, fun v => ⟨(wed_100 v).symm ▸ he1, (wed_100 v).symm ▸ intertwine_transformed_operator⟩⟩
  rw [height_zpow]
  refine le_trans ?_ h_loc_4200
  have : ht (2 : F) ≤ Real.log 2 := by exact_mod_cast ht_nat_cast_le_log (F := F) 2
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

theorem LocalHeightFamily.discr_pow_le_exp (V : LocalHeightFamily hT s d Ω) (o : Ω) :
    V.local_log_height * ((discr (V.X o).F).natAbs : ℝ) ^ V.local_log_height ≤ Real.exp (2 * V.local_log_height * (V.X o).size) := by
  have hs : 1 ≤ (V.X o).size := (V.X o).one_le_prod_max_abs_1
  have hD : 1 + Real.log |(discr (V.X o).F : ℝ)| ≤ (V.X o).size := log_discr_le_prime_weight _
  have hpos : (0 : ℝ) < ((discr (V.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have h_le_3096 : ((discr (V.X o).F).natAbs : ℝ) ≤ Real.exp (V.X o).size := by
    rw [← Real.log_le_iff_le_exp hpos, Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hL : (V.local_log_height : ℝ) ≤ Real.exp (V.local_log_height * (V.X o).size) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [(Nat.cast_nonneg V.local_log_height : (0 : ℝ) ≤ V.local_log_height)]
  calc (V.local_log_height : ℝ) * ((discr (V.X o).F).natAbs : ℝ) ^ V.local_log_height
      ≤ Real.exp (V.local_log_height * (V.X o).size) * Real.exp (V.X o).size ^ V.local_log_height :=
        mul_le_mul hL (pow_le_pow_left₀ hpos.le h_le_3096 _) (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (2 * V.local_log_height * (V.X o).size) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

private theorem log_le_of_le_exp {Q a : ℝ} (h_ne_zero_368 : 0 ≤ Q) (ha : 0 ≤ a) (h : Q ≤ Real.exp a) : Real.log Q ≤ a := by
  rcases h_ne_zero_368.eq_or_lt with rfl | hQ
  · simpa using ha
  · exact (Real.log_le_iff_le_exp hQ).2 h

private theorem two_pow_eight_le_exp_six : (256 : ℝ) ≤ Real.exp 6 := by
  rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem LocalHeightFamily.exp_le_lambda_of_pivot (V : LocalHeightFamily hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp (δ * V.J o) ≤ V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (LocalMarkedLineData V pivot A c δ o) := by
  obtain ⟨C₀, h_loc_7097, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ V.eventually_transfer_to_alg_closed_fields ≤ C₀ := ⟨max V.eventually_transfer_to_alg_closed_fields 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c', h_ne_zero_1184, h_loc_16134⟩ := s.lattice_transfer_exp_bound (2 * V.local_log_height)
  obtain ⟨c₁, h_ne_zero_390, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      Real.log (s.σ.eight_times_genus_sub_one * s.β.d).factorial + (s.σ.eight_times_genus_sub_one * s.β.d : ℕ) * (2 * V.local_log_height + d) ≤ c₁ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊, C₀ + c₁ + c' + 7, by positivity, fun o pivot hmax h_loc_16619 => ?_⟩
  have blo_104 : 1 ≤ V.J o := V.one_le_log_norm_discr_sum o
  have h_le_3003 : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).one_le_prod_max_abs_1
  have homogeneous_pred : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.eventually_lambda_pos o i)]
    have h1 := V.log_lambda_le o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.eventually_transfer_to_alg_closed_fields * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, tangent_size_one_of_height_axioms, h_le_7324, h_loc_19973, h_arg_2275, h_arg_6669⟩ :=
    hT.pole_absolute_value.1 4 (V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) h_loc_16619
  have hlo_100 := h_arg_6669 C₀ h_loc_7097
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast tangent_size_one_of_height_axioms
  norm_num at h_le_7324 h_loc_19973 h_arg_2275
  choose t exc_101 h_arg_5686 htv using fun i => exists_element_with_controlled_height_and_places (F := (V.X o).F) (V.eventually_lambda_pos o i)
  have h_ne_zero_368 : (0 : ℝ) ≤ V.local_log_height * ((discr (V.X o).F).natAbs : ℝ) ^ V.local_log_height := by positivity
  have h_loc_2990 := log_le_of_le_exp h_ne_zero_368 (by positivity) (V.discr_pow_le_exp o)
  obtain ⟨U, h_loc_10578, h_mem_317, h_arg_3877⟩ := (V.C o).presentation_norm_estimate (V.admissible o) hT (V.reduced o)
  choose h_arg_1489 h_arg_14270 using h_arg_3877
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.eight_times_genus_sub_one * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.eight_times_genus_sub_one * s.β.d : ℕ) := Nat.cast_nonneg _
    refine h_mem_317.trans ?_
    calc Real.log (s.σ.eight_times_genus_sub_one * s.β.d).factorial + (s.σ.eight_times_genus_sub_one * s.β.d : ℕ) *
          (Real.log (V.local_log_height * ((discr (V.X o).F).natAbs : ℝ) ^ V.local_log_height) + d * (V.X o).size)
        ≤ Real.log (s.σ.eight_times_genus_sub_one * s.β.d).factorial * (V.X o).size + (s.σ.eight_times_genus_sub_one * s.β.d : ℕ) *
          ((2 * V.local_log_height + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have h_loc_24486 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast h_loc_10578)]
    exact hUc
  have h_loc_24642 : ∀ v : InfinitePlace (V.X o).F, ∃ T : MarkedLineFamily s, (V.C o).InfinitePlaceLineBounds (V.f o) T
      (T.eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have h_le_85 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).weighted_lattice_basis_of_blocks hT (V.reduced o) exc_101 (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.eventually_lambda_pos o _) ?_
    · rw [inv_pow, map_inv₀, h_le_85, inv_mul_le_iff₀ (pow_pos tan_101 _), mul_one]
      exact (homogeneous_pred i).trans hlo_100
    · rw [map_mul, h_le_85, v.map_natCast]
      have hd := h_loc_16134 _ _ h_ne_zero_368 hs (V.discr_pow_le_exp o)
      have hp := V.eventually_lambda_pos o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact two_pow_eight_le_exp_six.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.graded_frame_lattice_transfer (V.local_log_height * ((discr (V.X o).F).natAbs : ℝ) ^ V.local_log_height)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose etale_solution_of_mul_eq_one h_arg_6190 using h_loc_24642
  refine ⟨{
      q := q
      U := U
      t := t
      number_field_extension_identity := h_arg_1489
      dedekind_extension_identity := etale_solution_of_mul_eq_one
      q_pos := tangent_size_one_of_height_axioms
      dedekind_data_eq := h_loc_10578
      laurent_single_one_ne_zero := exc_101
      log_modulus_le := ?_
      log_height_parameter_bound := ?_
      field_data_eq := fun i => ?_
      local_data_eq_1 := ?_
      power_bound_of_exponent_cases := fun v a => ?_
      ideal_data_eq := fun l => h_arg_14270 l _ _ _ _
      inherited_eq := h_arg_6190 }⟩
  · have h_loc_9582 : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩ := h_loc_19973
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul two_pow_eight_le_exp_six (homogeneous_pred _)
            (V.eventually_lambda_pos o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos tan_101 8) h_loc_9582
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.log_lambda_le o i
    have h3 : V.eventually_transfer_to_alg_closed_fields * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := h_arg_5686 i
    nlinarith
  · linarith
  · have wed_100 := (htv ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos tan_101 _)]
    linarith [hmax a]

end w_arith.scalar_extension_condition_1
