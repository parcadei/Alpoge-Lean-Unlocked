import P.ValuationOperatorBounds_M03121
import P.ExistsValuationAdaptedCoordinates_M46665
import P.PolynomialBoundSpecOfAuxiliaryBounds_M89681

namespace w_arith.LevelSeven_1.Field
open Corollaries_1 w_arith.LevelSeven_1.ExplicitInequalities_1 NumberField Height Module

def number_field_finiteness_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), system_label_condition s →
  (ValueGroupArithmetic.field_tower_principle_1 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * four_term_height s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b)
  (hA : ∀ d n, A d n ≤ ack 4 (9 + 2 ^ (d + 14) * (n + 2)))
include hG hA

theorem combine_iterate_bounds {x y d : ℕ} (hx : 84 ≤ x) (hy : y ≤ x) (hd : d ≤ x) : Le 5 19 x
    (bound x ((y + 3) ^ 3) d G (fun m => G m * (2 * m + 3)) (arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 A)) := by
  have hn : Le 5 2 x ((y + 3) ^ 3) := by exists_uniform_bound_of_induction
  generalize (y + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (scale_dominates_zero n) := by unfold scale_dominates_zero; exists_uniform_bound_of_induction
  have h2 : Le 5 4 x (degree_expression_le_exp n) := by unfold degree_expression_le_exp; exists_uniform_bound_of_induction
  have h3 : Le 5 6 x (G (degree_expression_le_exp n ^ 4)) := .le_succ_of_le_ack (hG _) le_rfl (by exists_uniform_bound_of_induction)
  have h4 : Le 5 7 x (exponential_growth_index n + 1) := by unfold exponential_growth_index; exists_uniform_bound_of_induction
  have h5 : Le 5 7 x (2 * scale_dominates_zero n) := by exists_uniform_bound_of_induction
  have abv_100 : Le 5 4 x (6 * n ^ 2) := by exists_uniform_bound_of_induction
  have h7 : Le 5 7 x (polynomial_expression_bound_neg_j G n) := by unfold polynomial_expression_bound_neg_j; exists_uniform_bound_of_induction
  have h_loc_9582 : Le 5 8 x (d * polynomial_expression_bound_neg_j G n) := by exists_uniform_bound_of_induction
  have h_loc_102 : Le 5 9 x (G (d * polynomial_expression_bound_neg_j G n)) := .le_succ_of_le_ack (hG _) le_rfl h_loc_9582
  have h0 : Le 5 14 x ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * polynomial_expression_bound_neg_j G n + 1)).sup fun p =>
      arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 A p.1 (exponential_growth_index n) p.2 (2 * scale_dominates_zero n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he : Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans abv_100.le⟩
    have hm : Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans h_loc_9582.le⟩
    have hz : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := relation_weight_gap_bound (Le.exists_valuation_adapted_coordinates (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = z at hz a b
    have a : Le 5 9 x (ramification_height_degree_bound e (exponential_growth_index n) (2 * scale_dominates_zero n)) := .le_succ_of_le_ack (a.le.trans (iterate_ack_le _ _ _)) (by omega) (by exists_uniform_bound_of_induction)
    have b : Le 5 9 x (dedekind_height_bound_3 e (exponential_growth_index n) (2 * scale_dominates_zero n)) := .le_succ_of_le_ack (b.le.trans (iterate_ack_le _ _ _)) (by omega) (by exists_uniform_bound_of_induction)
    have c : Le 5 13 x (A m (ramification_height_degree_bound e (exponential_growth_index n) (2 * scale_dominates_zero n))) := .le_succ_of_le_ack (hA _ _) (by omega) (by exists_uniform_bound_of_induction)
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  exists_uniform_bound_of_induction

theorem logarithmic_bound_of_four_term_bounds {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : e 3 = ack 12 8) (hC : ∀ d, C 3 d = ack 12 (d + 8))
    (h : four_term_bounds e C G (fun m => G m * (2 * m + 3)) (arithmetic_complexity_bound_2 ramification_height_degree_bound dedekind_height_bound_3 A)) : number_field_finiteness_condition_2 := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx : 84 ≤ e 3 := (le_trans (by norm_num) (ackermann_arithmetic_bounds (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up : ∀ d x, x = ack 12 (d + 8) → (ack (5 + 7))^[19] x ≤ ack 13 (d + 28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (iterate_ack_le 12 20 _)
  have y : e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (ExplicitInequalities_1.combine_iterate_bounds hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (combine_iterate_bounds hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))

end w_arith.LevelSeven_1.Field
