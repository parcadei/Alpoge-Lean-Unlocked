module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M59938
import P.FiniteBallPairsNonempty_M56687

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

def flat_locus : Set Flat := {G | G.integral_growth_condition_1 ∧ G.finsupp_integer_weight_compatibility}

theorem modular_matrix_contraction_bound (F : Flat) (hF : F ∈ flat_locus) (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → double_block_equiv) (e : MarkedLabel → Λ) (π : double_block_equiv → Λ)
      (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = double_block_index l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧
      0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.compatible_split_index_weight ≤ N →
        (∀ G ∈ flat_locus, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧
          Integral b ∧
          tensor_growth_comparison GrowthScale.finite_bound_of_height_and_encoding (push e (marked_label_weight_1 (Fin w))) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧
          (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (is_term_eval_section b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : IsCompatibleSplitIndex double_block_equiv := ⟨Unit, fun _ => Unit, fun _ => 1, fun _ => 0⟩
  have hl : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun _ => by simp [one], hL⟩
  haveI : Subsingleton ((one :: L).get 0).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, ist_101, ite_101, pos, e, π, ϱ, B, h1, h2, h3, h4, h5⟩ :=
    Liouville.flat_configuration_approximation F hF.1 hF.2 (one :: L).get (fun i => hl _ (List.get_mem _ _))
      (i₀ := 0) (fun h => one_ne_zero (congrFun h fun _ => ())) hδ hκ
  refine ⟨Λ, ist_101, ite_101, pos, e, π, ϱ, B, h1, h2, h3, h4, fun x N v hx hx0 hy hN h_loc_6434 wed_100 =>
    h5 x N v hx hx0 hy hN h_loc_6434 fun G hG hG' h_loc_20603 => wed_100 G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hl'
  exact h_loc_20603 i.succ

theorem exists_uniform_flat_bound_1 (F : Flat) (hF : F ∈ flat_locus) (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.compatible_split_index_weight ≤ N →
      (∀ G ∈ flat_locus, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.tensor_functional_bound x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_loc_1054, hB, h⟩ :=
    modular_matrix_contraction_bound F hF L δ (κ / 3) hL hδ (by positivity)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨10 * B + 1, fun x N v s H hx hx0 hy hN h_loc_6434 wed_100 ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hT, hY, h_le_1937, hwB, com_102⟩ := h x N v hx hx0 hy hN h_loc_6434 wed_100
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hε : 0 < min (κ / 3) 1 := by positivity
  have h_loc_9370 : (1 : ℝ) ≤ ϱ := by exact_mod_cast h_loc_1054
  have hX : ∑ _ : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      Real.log_pow, Real.log_prod fun u _ => this u, sum_const, card_univ, nsmul_eq_mul]
    have h_le_2412 : ∑ u, Real.log (Fintype.card (x.X u)) ≤ N := h_loc_6434
    nlinarith [mul_le_mul_of_nonneg_left h_le_2412
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (Fintype.card Λ))),
      mul_le_mul_of_nonneg_right hB (zero_le_one.trans hN)]
  have key := F.subst hF.1 pos e he hb hT hX hY h_le_1937 (by simpa using hwB) ?_
    (((ha.move h_loc_6434 (pos ∘ (π ∘ x.y)) (by positivity) fun u => (F.distance_eq_dist _ _).trans_le
      (hπ _ (hy u))).push _).exists_uniform_valuation_bound_of_is_algebraic (hx.push _) h_loc_1054 hε)
  · rw [Fintype.card_fin] at key
    have h1 : κ / 3 ≤ κ / 3 * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_loc_9370 hN)
    have h2 : (ϱ : ℝ) * (v - κ * N) ≤ ϱ * s := by linarith [min_le_left (κ / 3) 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · nlinarith [min_le_right (κ / 3) 1, mul_le_mul_of_nonneg_left h_loc_9370
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem exists_flat_with_analytic_matrix_bounds.nonempty_closed_flat_family (h : prime_integrality_condition_8) : Nonempty ClosedFlatFamily := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G, hG, -, h_measurable_43⟩ := F₀.local_sections_eq_near_of_eq
  have hK : IsClosed flat_locus := (is_closed_analytic_bounds GrowthScale.finite_bound_of_height_and_encoding).inter is_closed_integer_weight
  obtain ⟨F, hF, stable_subspace_of_commuting_span⟩ := exists_minimal_flat hK ⟨G, h_measurable_43 _ hF₀, hG⟩
  refine ⟨⟨flat_locus, hK, fun G hG => hG.2, F, hF, stable_subspace_of_commuting_span, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := exists_uniform_flat_bound_1 F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx hx0 hy hN h_loc_6434 hS wed_100 ha => ?_⟩
  obtain ⟨A, hAN, hA, int_109⟩ := IsCompatibleSplitIndex.has_real_bound.exists_small_entry_of_triangle_sum_le (T := x.T) (y := x.y) h_loc_6434
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (is_term_eval_section (fun z : ∀ v, A v => x.T fun v => z v) x.y) N v _ _ (fun z => hx _)
    (Function.ne_iff.2 ⟨fun v => ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [IsCompatibleSplitIndex.compatible_split_index_weight] using hAN)
    (fun G hG hl => (wed_100 G hG hl).trans_eq (G.toMonotoneTensorFunctional.congr int_109 x.y))
    ((ha.tensor_functional_bound_of_prime_set hx hS (half_pos hκ)).exists_algebraically_closed_lift A)
  nlinarith

end Ari_102
