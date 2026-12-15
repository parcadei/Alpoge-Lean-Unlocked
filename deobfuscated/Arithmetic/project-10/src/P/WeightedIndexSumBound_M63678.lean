import P.UpdateIndexPairOneZero_M35724

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem weighted_index_sum_bound_1 (h_arg_266 : residue_class_condition_9) {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : FilteredValuationUnit top bot)
    (h_loc_9611 : ∀ β, c β = 0 ∨ ∀ l, norm_kronecker_eq_mul (fun j => a (top β, j)) l ≤ norm_kronecker_eq_mul (fun j => a (bot β, j)) l) :
    PeriodicSubmodule S (cont_diff_at_complex_linear_apply (incidence_update top bot c) Z) a y e p m ↔ PeriodicSubmodule S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      PeriodicSubmodule S (cont_diff_at_complex_linear_apply (incidence_update top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ PeriodicSubmodule S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [incidence_update_zero top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [incidence_update_insert top bot hs c Z hb, ← ih]
      rcases h_loc_9611 b with h0 | hl
      · rw [h0, update_index_pair_one_zero]
      · have h := h_arg_266 S (cont_diff_at_complex_linear_apply (incidence_update top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [restrict_univ_eq_self] using key Finset.univ

theorem nonnegative_real_log_criterion : finite_prime_index_of_submodule_limits := by
  intro logarithmic_bound_data A d n K σ _ _ B _ top bot c Z a y e i m hs h_loc_9611
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_266, -⟩ := logarithmic_bound_data.rep
  exact and_congr_right' (weighted_index_sum_bound_1 h_arg_266 K.S top bot c Z a y e _ _ hs h_loc_9611)

end w_arith.E.RationalUltrascale
