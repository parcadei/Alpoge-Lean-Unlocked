import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open IntermediateFieldIndependence_2

namespace NatInterval

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (y : Place_1 k K)

theorem order_prod_ge_card_mul (hM : intermediate_field_polynomial_condition_52) {ι : Type} (t : Finset ι) (n : ℤ) (f : ι → K)
    (h : ∀ j ∈ t, y.finrank_le_sum_local_contributions n (f j)) : y.finrank_le_sum_local_contributions (t.card * n) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr (by simp [y.neighborhood_condition_prod hM])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := y.place_bound_const_mul hM (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact y.place_order_antitone (le_of_eq (by push_cast; ring)) this

theorem local_bound_pow (hM : intermediate_field_polynomial_condition_52) {n : ℤ} {a : K} (ha : y.finrank_le_sum_local_contributions n a) (m : ℕ) : y.finrank_le_sum_local_contributions (m * n) (a ^ m) := by
  have := order_prod_ge_card_mul y hM (Finset.range m) n (fun _ => a) (fun _ _ => ha)
  simpa using this

end NatInterval

open NatInterval in
theorem finite_exponent_absolute_value_bound : vanishing_bound_valuation_bound := by
  intro hc hO hT k K _ _ _ _ X s b hb w φ hφ i
  have hM := hc.intermediate_field_polynomial_condition_holds_6
  have hA := hc.to_add_valuation_1
  have hC := hc.field_algebra_condition
  obtain ⟨-, -, -, -, hy⟩ := hO k K X s b hb
  have hφ' : ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions (-((w : ℤ) * X.K y)) φ := by
    intro y
    have := ((hc.algebraic_extension_condition_1 k K _ φ).1 hφ) y
    simpa using this
  have hfin : ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x → y.finrank_le_sum_local_contributions 0 (φ * exists_real_invertible_intertwiner X b ^ w) := by
    intro y hx
    have h1 := hc.field_extension_condition_31 k K y X.x hx
    obtain ⟨-, -, hK, hnb, -⟩ := (hy y).2 (y.val X.x) h1
    have hz : ∀ j, y.finrank_le_sum_local_contributions 0 (X.x - algebraMap k K (b j)) := fun j => y.local_bound_sub hM hA hx (y.constant_regular_at_place hC _)
    have h_loc_11417 : y.finrank_le_sum_local_contributions (X.K y) (exists_real_invertible_intertwiner X b) := by
      by_cases hr : y.val X.x ∈ Set.range b
      · obtain ⟨i₀, hi₀⟩ := hr
        unfold exists_real_invertible_intertwiner
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := y.place_bound_const_mul hM (n := y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap k K (b i₀))) (Or.inr le_rfl)
          (order_prod_ge_card_mul y hM (Finset.univ.erase i₀) 0 _ fun j _ => hz j)
        refine y.place_order_antitone ?_ h2
        rw [hK, hi₀]
        omega
      · rw [hnb hr]
        have := order_prod_ge_card_mul y hM Finset.univ 0 _ fun j _ => hz j
        simpa [exists_real_invertible_intertwiner] using this
    have := y.place_bound_const_mul hM (hφ' y) (local_bound_pow y hM h_loc_11417 w)
    exact y.place_order_antitone (le_of_eq (by ring)) this
  have hinf : ∀ y : Place_1 k K, ¬y.finrank_le_sum_local_contributions 0 X.x →
      y.finrank_le_sum_local_contributions (2 * w - w * s) (φ * exists_real_invertible_intertwiner X b ^ w) ∧ y.valuation_pow_degree_le_of_total_degree_le X.x = -1 := by
    intro y hx
    obtain ⟨hK, ho⟩ := (hy y).1 hx
    have h_loc_11417 : y.finrank_le_sum_local_contributions (s * (-1)) (exists_real_invertible_intertwiner X b) := by
      have := order_prod_ge_card_mul y hM Finset.univ (-1) (fun j => X.x - algebraMap k K (b j))
        fun j _ => Or.inr (le_of_eq (ho (b j)).symm)
      simpa [exists_real_invertible_intertwiner] using this
    have h_loc_10227 := hφ' y
    rw [hK] at h_loc_10227
    refine ⟨y.place_order_antitone (le_of_eq (by ring)) (y.place_bound_const_mul hM h_loc_10227 (local_bound_pow y hM h_loc_11417 w)), ?_⟩
    simpa using ho 0
  obtain ⟨h_loc_8922, exists_weighted_homogeneous_monic_relation⟩ := hT k K X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i) fun y hx => by
    simpa using local_bound_pow y hM (hfin y hx) i
  refine ⟨h_loc_8922, exists_weighted_homogeneous_monic_relation _ fun y hx => ?_⟩
  obtain ⟨has_independent_restrictions, h_loc_11950⟩ := hinf y hx
  refine y.place_order_antitone (le_of_eq ?_) (local_bound_pow y hM has_independent_restrictions i)
  rw [h_loc_11950]
  push_cast [Nat.cast_sub hb.two]
  ring

end w_arith.ValuedFieldExtensions_5.Val
