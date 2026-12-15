module
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M24525
public import P.FamilySizeLeIterate_M46406
public import P.LeJumpOfLeIterate_M54223
public import P.DiscrPowLeExp_M50762
import all P.DiscrPowLeExp_M50762

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type}

private theorem LocalHeightFamily.local_height_exponential_transfer (V : LocalHeightFamily hT s d Ω) {δ C₀ c₁ c' : ℝ} (hδ : 0 < δ)
    (h_loc_7097 : 0 ≤ C₀) (hC₀ : V.eventually_transfer_to_alg_closed_fields ≤ C₀) (h_ne_zero_1184 : 0 ≤ c')
    (h_loc_16134 : ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (2 * V.local_log_height * x) → s.graded_frame_lattice_transfer Q ≤ Real.exp (c' * x))
    (h_ne_zero_390 : 0 ≤ c₁)
    (hc₁ : Real.log (s.σ.eight_times_genus_sub_one * s.β.d).factorial + (s.σ.eight_times_genus_sub_one * s.β.d : ℕ) * (2 * V.local_log_height + d) ≤ c₁)
    (o : Ω) (pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4))
    (hmax : ∀ a, V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩)
    (h_loc_16619 : Real.exp (δ * V.J o) ≤ V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩) :
    Nonempty (LocalMarkedLineData V pivot ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ (C₀ + c₁ + c' + 7) δ o) := by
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

theorem LocalHeightFamily.UniformBasisBound.exp_le_lambda_of_pivot (hG : Num_100 G) (hs : s.UniformBasisBound b) (hd : d ≤ b)
    {V : LocalHeightFamily hT s d Ω} (hV : V.UniformBasisBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ A c : ℕ, A ≤ jump_1^[5] G b ∧ c ≤ jump_1^[5] G b ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp ((m : ℝ)⁻¹ * V.J o) ≤ V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (LocalMarkedLineData V pivot A c (m : ℝ)⁻¹ o) := by
  set n := s.σ.eight_times_genus_sub_one * s.β.d
  have hs0 : s.UniformBasisBound (G^[0] b) := hs
  have hs1 : s.UniformBasisBound (G^[1] b) := hs.mono (hG.le_iterate_of_growth 1 b)
  have hn : n ≤ G^[4] b := hG.mat_101 (hG.up (hs0.model.genus_expression_le_iterate_add_three hG) (by norm_num)) (hG.hei_100 3 hs.branch.degree)
  have hL : 2 * V.local_log_height ≤ G^[1] b := by
    rw [two_mul]
    exact hG.lev_100 (hG.hei_100 0 hV.local_log_height) (hG.hei_100 0 hV.local_log_height)
  have h_le_2024 : 3 * b ≤ G^[5] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := 2) (by norm_num)) (hG.hei_100 4 le_rfl)
  have h_le_4127 : n.factorial + n * (3 * b) ≤ G^[7] b :=
    hG.lev_100 (hG.up (hG.factorial_mul_exp_pow_le hn) (by norm_num)) (hG.mat_101 (hG.up hn (by norm_num)) h_le_2024)
  have hc₁ : Real.log n.factorial + (n : ℝ) * (2 * V.local_log_height + d) ≤ ((n.factorial + n * (3 * b) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n.factorial : ℝ)) (by exact_mod_cast n.factorial_pos)
    have h2 : (V.local_log_height : ℝ) ≤ b := by exact_mod_cast hV.local_log_height
    have h3 : (d : ℝ) ≤ b := by exact_mod_cast hd
    have h4 := mul_le_mul_of_nonneg_left (show 2 * (V.local_log_height : ℝ) + d ≤ 3 * b by linarith) (Nat.cast_nonneg n)
    push_cast
    linarith
  have hA : 2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹ ≤ (G^[5] b : ℕ) := by
    have h_loc_9582 : 8 * b * m ≤ G^[5] b :=
      hG.mat_101 (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := 1) (by norm_num)) (hG.hei_100 3 le_rfl)) (hG.hei_100 4 hmb)
    rw [div_inv_eq_mul]
    exact_mod_cast (show (2 * ((4 : ℕ) : ℝ) * b * m : ℝ) = ((8 * b * m : ℕ) : ℝ) by push_cast; ring).le.trans
      (Nat.cast_le.2 h_loc_9582)
  have hc : b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 ≤ G^[44] b :=
    hG.lev_100 (hG.lev_100 (hG.lev_100 (hG.hei_100 41 le_rfl) (hG.up h_le_4127 (by norm_num))) (hG.up le_rfl (by norm_num)))
      (hG.exists_uniform_auxiliary_threshold (i := 41) (by norm_num))
  have h_loc_18270 : ∀ {x : ℕ} {i : ℕ}, i ≤ 10 ^ 9 → x ≤ G^[i] b → x ≤ jump_1^[5] G b := fun hi hx =>
    hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate hi hx) (by norm_num)
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹⌉₊, b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7,
    h_loc_18270 (by norm_num) (hG.ceil_size_bounds hA), h_loc_18270 (by norm_num) hc, fun o pivot hmax h_loc_16619 => ?_⟩
  have h := V.local_height_exponential_transfer (C₀ := b) (c' := (G^[1 + 40] b : ℕ)) (by positivity) (Nat.cast_nonneg _) hV.eventually_transfer_to_alg_closed_fields
    (Nat.cast_nonneg _) (fun Q x hQ hx hQx => hs1.graded_frame_lattice_transfer_le_exp hG (c := 2 * V.local_log_height) (by exact_mod_cast hL) hQ hx hQx)
    (Nat.cast_nonneg _) hc₁ o pivot hmax h_loc_16619
  have hcast : ((b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 : ℕ) : ℝ) =
      (b : ℝ) + ((n.factorial + n * (3 * b) : ℕ) : ℝ) + ((G^[1 + 40] b : ℕ) : ℝ) + 7 := by push_cast; ring
  rw [hcast]
  exact h

end w_arith.scalar_extension_condition_1
