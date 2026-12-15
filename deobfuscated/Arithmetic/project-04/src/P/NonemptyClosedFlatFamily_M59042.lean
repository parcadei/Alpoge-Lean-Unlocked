module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M59938
import P.FiniteBallPairsNonempty_M56687

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

def flat_locus : Set Flat := {G | G.integral_growth_condition_1 ∧ G.finsupp_integer_weight_compatibility}

theorem modular_matrix_contraction_bound (F : Flat) (hF : F ∈ flat_locus) (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) (π : double_block_equiv → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = double_block_index l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.compatible_split_index_weight ≤ N →
        (∀ G ∈ flat_locus, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 (Fin w))) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (is_term_eval_section b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : IsCompatibleSplitIndex double_block_equiv := is_term_eval_section (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have bounded_field_representation_one : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_loc_1054, hB, h⟩ := Liouville.flat_configuration_approximation F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) bounded_field_representation_one hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, h_loc_1054, hB, fun x N v hx h0 hy hN hn wed_100 =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => wed_100 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem exists_uniform_flat_bound_1 (F : Flat) (hF : F ∈ flat_locus) (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.compatible_split_index_weight ≤ N →
      (∀ G ∈ flat_locus, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.tensor_functional_bound x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_loc_1054, hB, H1⟩ := modular_matrix_contraction_bound F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn wed_100 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', com_102⟩ := H1 x N v hx h0 hy hN hn wed_100
  have h_loc_5433 : (1 : ℝ) ≤ ϱ := by exact_mod_cast h_loc_1054
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.distance_eq_dist]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (MonotoneTensorFunctional.tensor_functional_bound.push (π ∘ x.y) (y := pos) a1).exists_uniform_valuation_bound_of_is_algebraic (hx.push _) h_loc_1054 hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have eva_108 : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.compatible_split_index_weight := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => eva_108 u, IsCompatibleSplitIndex.compatible_split_index_weight]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.polynomial_weight_bounded.nonneg_of_invariant_approximation hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le h_loc_5433)
  linarith

theorem exists_flat_with_analytic_matrix_bounds.nonempty_closed_flat_family (h : prime_integrality_condition_8) : Nonempty ClosedFlatFamily := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.local_sections_eq_near_of_eq
  have hK : IsClosed flat_locus := (is_closed_analytic_bounds _).inter is_closed_integer_weight
  obtain ⟨F, hF, stable_subspace_of_commuting_span⟩ := exists_minimal_flat hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨flat_locus, hK, fun _ hG => hG.2, F, hF, stable_subspace_of_commuting_span, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := exists_uniform_flat_bound_1 F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS wed_100 ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := IsCompatibleSplitIndex.has_real_bound.exists_small_entry_of_triangle_sum_le (T := x.T) (y := x.y) hn
  have := hC (is_term_eval_section (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.exists_residue_specialization.local_factor_congruence h0) hy hN
    (by simpa [IsCompatibleSplitIndex.compatible_split_index_weight] using hA) (fun G hG hl => (wed_100 G hG hl).trans_eq (G.congr hE x.y))
    ((ha.tensor_functional_bound_of_prime_set hx hS (half_pos hκ)).exists_algebraically_closed_lift A)
  nlinarith

end Ari_102
