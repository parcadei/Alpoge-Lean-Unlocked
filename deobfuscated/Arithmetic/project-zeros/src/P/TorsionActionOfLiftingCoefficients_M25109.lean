module

public import P.IndexedFunctionCompatibility_M61990

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J PrimeAdicLiftingHypotheses T T' : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype T] [Fintype T']
  {A : finite_window x w} (CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w) (exists_unique_adic_variable_lift : PrimeAdicLiftingHypotheses ↪ T) (em : CompatibleLevelCorrespondences x ↪ Fin w)
  (e : (Option (arithmetic_compatibility_of_three_comparisons x) ⊕ PrimitiveIdempotentData x) ⊕ T ↪ T')

def torsion_action_of_lifting_coefficients : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F), lifting_coefficient_condition (fun j k => c (j, k)) →
  ∀ z y, CompatibleTorsionAction κ (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * trace_square_real_le y b

lemma weight_le_twice_restriction {c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {π : J → J} (h : PositiveTraceInvolution c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {CompatibleTorsionAction} {c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {m : J → CompatibleLevelCorrespondences x → F} {Y : PrimitiveIdempotentData x → weighted_index_family J T x w → F}
  {f₁ f₂ : Bool × BoundedLieFiltration J x → F}
lemma IndexedFunctionCompatibility.sum_weight_le_card_add (h : IndexedFunctionCompatibility CompatibleTorsionAction c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [sum_weight_transpose]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, wed_100, sum_weight_transpose (I := J), h.one, weight_coordinate_eq_mul]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => weight_le_twice_restriction (positive_trace_bool_pair c h.exists_orbit_parameters) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma IndexedFunctionCompatibility.weight_le_twice_sum (h5 : torsion_action_of_lifting_coefficients CompatibleTorsionAction) (h : IndexedFunctionCompatibility CompatibleTorsionAction c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, weight_family_eq_sum]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (rows_eq_of_compatible (L := Unit) (positive_trace_bool_pair c h.exists_orbit_parameters) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [differential_height_finset_prod]; exact (sum_congr rfl fun j _ => sum_weight_transpose _).trans sum_comm

lemma nested_weight_sum_bound (z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F) : wt (fun j => commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [differential_height_block_diagonal, differential_height_finset_prod, differential_height_finset_prod, Fintype.sum_option]; rfl

lemma adic_lift_weight_bound (h1 : coefficient_order_condition A) (h5 : torsion_action_of_lifting_coefficients CompatibleTorsionAction) {N : ℕ} (hN : card J ≤ N) {z : adjoint_orbit_functions J PrimeAdicLiftingHypotheses T x w → F}
    (h : galois_double_theta_translate A CompatibleTorsionAction z * IntegralFieldRealization (commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, local_exponent_sum_sub_correction x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := torsion_action_on_blocks _ exists_unique_adic_variable_lift em e h1 h
  have derivation_coordinate_eq_sum := L.sum_weight_le_card_add
  have deriv_eq_sub_base_value := L.weight_le_twice_sum h5
  have ha := finsupp_weight_bound fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have wei_121 : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at derivation_coordinate_eq_sum deriv_eq_sub_base_value ha hN
  rw [nested_weight_sum_bound]; push_cast
  simp only [local_exponent_sum_sub_correction, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at derivation_coordinate_eq_sum deriv_eq_sub_base_value p ⊢
  nlinarith [mul_le_mul_of_nonneg_right derivation_coordinate_eq_sum wei_121,
    mul_le_mul_of_nonneg_right deriv_eq_sub_base_value (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha wei_121, mul_le_mul_of_nonneg_right hN wei_121,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) wei_121,
    mul_nonneg wei_121 p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) wei_121) p]
end
end Ari_102.PolynomialEliminationData.FiniteIncidence
