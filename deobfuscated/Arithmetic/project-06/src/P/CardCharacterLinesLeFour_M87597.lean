module
public import P.ModularActionEquivariance_M51616
public import P.ExistsFiniteFiberOffExceptionalSet_M57728
public import P.ExtOfProjections_M90692


@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p} {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p} {R : PairedCoordinateIndices p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {U W : Sub p} {i y : ℕ}

theorem weight_matrix_action (g h : SL(2, ZMod p)) (X : residue_ring_mod_nat p) (x : ℝ) : wt i y ((g⁻¹).1 * ψ * h.1 : PairedCoordinateIndices p) X x = wt i y ψ (g.1 * X * (h⁻¹).1) x := by
  have e : X = (g⁻¹).1 * (g.1 * X * (h⁻¹).1) * h.1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc g.1.adjugate, adjugate_mul]
  have a := (g⁻¹).2.trans_ne one_ne_zero
  have b := h.2.trans_ne one_ne_zero
  conv_lhs => rw [e, PairedCoordinateIndices.fiber_sum_eq_sum_indicator, wt, H.mem_transport_iff_symm_mem (U := ψ) a b, H.tensor_subspace_change_basis_iff (U := ψ) a b]
  rfl

theorem card_character_lines_le_four (h : (#{A | A ∈ W ∧ A.det = 0} : ℝ) ≤ 2 * p) : #{l | ∃ u ≠ 0, exists_character_of_lie_compatibility 0 l u ∈ W} ≤ 4 := by
  choose! u h1 h2 using fun l (a : l ∈ ({l | ∃ u ≠ 0, exists_character_of_lie_compatibility 0 l u ∈ W} : Finset _)) => (mem_filter.1 a).2
  have := card_le_card_of_injOn (s := ({l | ∃ u ≠ 0, exists_character_of_lie_compatibility 0 l u ∈ W} : Finset _) ×ˢ (univ.erase (0 : ZMod p)))
    (t := {A | A ∈ W ∧ A.det = 0}) (fun z => z.2 • exists_character_of_lie_compatibility 0 z.1 (u z.1)) (fun z a => mem_filter.2 ⟨mem_univ _,
      W.smul_mem _ (h2 _ (mem_product.1 a).1), by simp [(lie_character_index_unique (h1 _ (mem_product.1 a).1) z.1).1.2]⟩) fun ⟨l, k⟩ a ⟨l', k'⟩ a' e => by
    have s := lie_character_index_unique (h1 _ (mem_product.1 a).1) l
    obtain rfl := s.2 l' (u l') fun v b => by
      simpa [smul_mulVec, b, show k ≠ 0 from (mem_erase.1 (mem_product.1 a).2).1] using congrArg (· *ᵥ v) e
    exact Prod.ext rfl (smul_left_injective _ s.1.1 e)
  rw [card_product, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  have := this.trans (show _ ≤ 2 * p by exact_mod_cast h)
  have p2 := (Fact.out : p.Prime).two_le
  exact Nat.le_of_mul_le_mul_right (this.trans (by omega)) (show 0 < p - 1 by omega)

theorem weighted_sum_le_cusp_exponent (n : Option (ZMod p) → ℕ) : (n none * p ^ 2 - p * ∑ l, (n l : ℝ) : ℝ) ≤ projective_residue_sum n := by
  simp only [projective_residue_sum, mul_sub, sum_sub_distrib, ← sum_mul]
  push_cast
  rw [mul_comm (p : ℝ)]
  gcongr
  exact le_of_eq_of_le (by simp [prime_residue_index, projective_representative]) (single_le_sum (fun _ _ => by positivity) (mem_univ none))

set_option maxHeartbeats 800000 in
theorem residue_pair_coefficient_le (E : ∀ g : SL(2, ZMod p), residue_pair_coefficient 0 c (g.1 * ψ) m₀ N₀ = residue_pair_coefficient 0 c ψ m₀ N₀)
    (H : modular_expansion_condition_1 (i, y) N₀ m₀ c F) (mixed_anticommutator_eq_scaled_delta : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.GeneratedFunctionAlgebra (i, y)) :
    residue_pair_coefficient 0 c ψ m₀ N₀ ≤ (10 ^ 8 * p * N₀ : ℕ) := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e1 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by simp
  have one : ∀ g : SL(2, ZMod p), (residue_pair_coefficient 0 c ψ m₀ N₀ : ℝ) ≤ 48 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
      (a : ℝ) * wt i y ψ (g.1 * prime_residue_element a b d) (a * d) + p * N₀ * ∑ l, wt i y ψ (g.1 * exists_character_of_lie_compatibility 0 l ![1, 0]) 0 +
      (p * ∑ l, (ext 0 ψ N₀ l : ℝ) - ext 0 ψ N₀ none * p ^ 2) := fun g => by
    have a := (g⁻¹).2.trans_ne one_ne_zero
    have w : ∀ X x, wt i y ((g⁻¹).1 * ψ : PairedCoordinateIndices p) X x = wt i y ψ (g.1 * X) x := fun X x => by simpa using weight_matrix_action (ψ := ψ) g 1 X x
    have h1 := weighted_sum_le_cusp_exponent (algebraic_relation_of_cofinite_specializations 0 c ((g⁻¹).1 * ψ))
    have h2 := weighted_sum_le_cusp_exponent (ext 0 ψ N₀)
    have h3 : (0 : ℝ) ≤ p * residue_integer_value c ((g⁻¹).1 * ψ) m₀ := mul_nonneg (by positivity) (Int.cast_nonneg (mul_nonneg (by norm_num)
      (sum_nonneg fun k hk => (H.negative_coefficient_bounds (hψ.left a) (k := (p * k) ^ 2) (pow_pos (Nat.mul_pos (Fact.out : p.Prime).pos
        (mem_Icc.1 hk).1) 2) 0).1)))
    have h4 : ∑ l, (algebraic_relation_of_cofinite_specializations 0 c ((g⁻¹).1 * ψ) l : ℝ) = N₀ * ∑ l, wt i y ψ (g.1 * exists_character_of_lie_compatibility 0 l ![1, 0]) 0 := by
      refine (sum_congr rfl fun l _ => ?_).trans (mul_sum _ _ _).symm
      have := (H.2.2 _ (hψ.left a)).2.2.2.2.2.1 _ (lie_character_index_unique e1 l).1.2 (lie_character_index_unique e1 l).1.1
      rw [← w, ← this, algebraic_relation_of_cofinite_specializations, ← Int.cast_natCast, Int.toNat_of_nonneg ((Int.cast_nonneg_iff (R := ℝ)).1
        (this ▸ mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _ _ _ _ _)))]
    have h5 : (residue_component_value 0 c ((g⁻¹).1 * ψ) m₀ : ℝ) ≤ 2 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
        (a : ℝ) * wt i y ψ (g.1 * prime_residue_element a b d) (a * d) := by
      simp only [residue_component_value, if_true, mul_sum, mul_left_comm (2 * N₀ : ℝ), ← w]
      push_cast
      gcongr with a' ha d hd b
      exact_mod_cast (H.negative_coefficient_bounds (hψ.left a) (Nat.mul_pos (mem_Icc.1 ha).1 (mem_Icc.1 hd).1) (prime_residue_element a' b d)).2
    rw [← E g⁻¹, residue_pair_coefficient, ext_of_projections a, residue_transform_add]
    push_cast
    rw [h4] at h1
    linarith [show (0 : ℝ) ≤ algebraic_relation_of_cofinite_specializations 0 c ((g⁻¹).1 * ψ) none * p ^ 2 by positivity]
  have all := card_nsmul_le_sum _ _ _ fun g (_ : g ∈ univ) => one g
  simp only [sum_add_distrib, ← mul_sum _ _ (_ * N₀ : ℝ), sum_comm (s := (univ : Finset SL(2, ZMod p)))] at all
  simp only [sum_add_distrib, ← mul_sum (univ : Finset
    SL(2, ZMod p)), sum_over_compatible_places (U := ψ), mul_add, mul_left_comm _ (y / p ^ (4 - i) : ℝ), ← mul_sum _ _ (y / p ^ (4 - i) : ℝ), mul_zero, neg_zero,
    exp_zero, one_mul, sum_const, card_univ, nsmul_eq_mul] at all
  obtain ⟨β, h_ne_zero_720, evr_100, blm_100, def_100⟩ : ∃ β : ℝ, 0 ≤ β ∧ ext 0 ψ N₀ none = 10 ^ 6 * N₀ * β ∧ (∀ u ≠ 0, o153732 ψ (exists_character_of_lie_compatibility 0 none u) ≤
      Fintype.card SL(2, ZMod p) * if i = 2 then β else 1) ∧ ∀ u ≠ 0, o153732 (int_102 ψ) (exists_character_of_lie_compatibility 0 none u) ≤
      Fintype.card SL(2, ZMod p) * (2 * p ^ (4 - i) / p ^ 2 * β) := by
    rw [ext]
    by_cases k : ∃ u ≠ 0, PairedCoordinateIndices.CoprimeTripleSequence ψ (exists_character_of_lie_compatibility 0 none u)
    · refine ⟨1, zero_le_one, by rw [if_pos k]; push_cast; ring, fun u _ => by simpa using orbit_count_le_card_sl _ _, fun u a => le_trans (by simp)
        ((pro_100 (W := int_102 ψ) (fun _ : Unit => exists_character_of_lie_compatibility 0 none u) (fun _ => (lie_character_index_unique a _).1) fun _ _ _ => rfl).trans
        ((mul_le_mul_of_nonneg_right (card_det_fiber_le_1 _ _) (by positivity)).trans_eq (by rw [finrank_intertwining_complement ψ, hψ.1]; ring)))⟩
    · have z : ∀ W : Sub p, (∀ X ∈ W, PairedCoordinateIndices.CoprimeTripleSequence ψ X) → ∀ u ≠ 0, o153732 W (exists_character_of_lie_compatibility 0 none u) = 0 := fun W a u b => by
        rw [o153732, filter_false_of_mem, card_empty, Nat.cast_zero]
        exact fun g _ e => k ⟨_, mt (eq_zero_of_mulVec_eq_zero (g.2.trans_ne one_ne_zero)) b,
          a _ (by simpa only [exists_character_of_lie_compatibility, if_true, mul_vecMulVec] using e)⟩
      refine ⟨0, le_rfl, by simp [if_neg k], fun u a => ?_, fun u a => by simp [z (int_102 ψ) (fun _ => .inl) u a]⟩
      split_ifs with e
      exacts [by simp [z ψ (fun _ b => .inr ⟨hψ.1.trans e, b⟩) u a], by simpa using orbit_count_le_card_sl _ _]
  have mixed_anticommutator_eq_scaled_delta : (1 : ℝ) ≤ y := Nat.one_le_cast.2 mixed_anticommutator_eq_scaled_delta
  have hy : (y : ℝ) ≤ p ^ (4 - i) := by exact_mod_cast hy
  have a1 := weighted_matrix_exponential_sum_bound (v := 2 * π / √y) (by positivity) (by positivity) m₀ blm_100
  have a2 := weighted_matrix_exponential_sum_bound (v := 2 * π * √y / p ^ 2) (by positivity) (by positivity) m₀ def_100
  have d1 := card_det_fiber_le 0 (.inr (inv_mem_of_residue_ne_zero hψ).1)
  have d2 := card_det_fiber_le_1 (int_102 ψ) 0
  have d3 := fun e => card_det_fiber_le 0 (.inr ((inv_mem_of_residue_ne_zero hψ).2 e))
  have f := fun W : Sub p => pro_100 (W := W) _ (fun l => (lie_character_index_unique e1 l).1) fun l l' => (lie_character_index_unique e1 l').2 l _
  have f1 := (f ψ).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 d1) (by positivity))
  have f2 := (f (int_102 ψ)).trans (mul_le_mul_of_nonneg_right d2 (by positivity))
  simp only [finrank_intertwining_complement ψ, hψ.1, o153732, div_pow, mul_pow _ (√y), sq_sqrt (zero_le_one.trans mixed_anticommutator_eq_scaled_delta)] at a1 a2 d1 d2 d3 f1 f2
  have hi : i = 3 ∨ i = 2 := hψ.2.imp And.left And.left
  have x : ∑ l, (ext 0 ψ N₀ l : ℝ) ≤ 8 * (10 ^ 6 * N₀) := by
    have : #{l | ∃ u ≠ 0, PairedCoordinateIndices.CoprimeTripleSequence ψ (exists_character_of_lie_compatibility 0 l u)} ≤ 8 := by
      rcases hi with rfl | rfl
      · exact ((card_le_card (monotone_filter_right _ fun l _ ⟨u, a, b⟩ => ⟨u, a, b.resolve_right fun e =>
          absurd (hψ.1.symm.trans e.1) (by simp)⟩)).trans (card_character_lines_le_four (W := int_102 ψ) (d2.trans (by norm_num; linarith)))).trans (by omega)
      · exact (card_le_card fun l a => let ⟨u, a, b⟩ := (mem_filter.1 a).2; mem_union.2 (b.imp
          (fun b => mem_filter.2 ⟨mem_univ _, u, a, b⟩) fun b => mem_filter.2 ⟨mem_univ _, u, a, b.2⟩)).trans
          ((card_union_le _ _).trans (add_le_add (card_character_lines_le_four (W := int_102 ψ) (le_of_mul_le_mul_right ((d3 rfl).trans_eq (by ring)) (by positivity)))
            (card_character_lines_le_four (W := ψ) (le_of_mul_le_mul_right (d1.trans_eq (by ring)) (by positivity)))))
    simp only [ext, ← Nat.cast_sum, ← sum_filter, sum_const, smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (by convert this)
  have period_function_space : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  have h_loc_14093 : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [pi_gt_three])
  have q := fun n => one_le_pow₀ (n := n) (one_le_two.trans p2)
  replace a1 := a1.trans (show _ ≤ G * (16 * p + 2 * p ^ 2 * β) from (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ (4 - i) by
    rw [div_div_eq_mul_div]; exact (div_le_self (by positivity) h_loc_14093).trans (by gcongr)) (by positivity)).trans (by
      rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2, q 3, mul_nonneg h_ne_zero_720 ((q 4).trans' zero_le_one)]))
  replace a2 := (mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ y / p ^ (4 - i) by positivity)).trans
    (show _ ≤ G * (14 * p + 4 * p ^ 2 * β) from (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ 4 / y by
      rw [div_div_eq_mul_div, ← pow_mul]; gcongr; exact le_mul_of_one_le_left (by positivity) h_loc_14093) (by positivity)) (by positivity)).trans
      (by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2]))
  replace f1 := f1.trans (show _ ≤ G * 4 by rcases hi with rfl | rfl <;> field_simp <;> linarith)
  replace f2 := (mul_le_of_le_one_left (sum_nonneg fun _ _ => Nat.cast_nonneg _) (div_le_one_of_le₀ hy (by positivity))).trans
    (f2.trans (show _ ≤ G * 2 by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> linarith))
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  refine le_of_mul_le_mul_left (all.trans ?_) period_function_space
  have is_compatible_lie_extension : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have exists_symplectic_action_with_shift : (0 : ℝ) ≤ p * N₀ := by positivity
  rw [evr_100]
  linarith [mul_le_mul_of_nonneg_left a1 is_compatible_lie_extension, mul_le_mul_of_nonneg_left a2 is_compatible_lie_extension, mul_le_mul_of_nonneg_left f1 exists_symplectic_action_with_shift,
    mul_le_mul_of_nonneg_left f2 exists_symplectic_action_with_shift, mul_le_mul_of_nonneg_left x (show 0 ≤ G * p by positivity), mul_nonneg period_function_space.le exists_symplectic_action_with_shift,
    show 0 ≤ G * N₀ * β * p ^ 2 by positivity]

end PrimeValuations.E
