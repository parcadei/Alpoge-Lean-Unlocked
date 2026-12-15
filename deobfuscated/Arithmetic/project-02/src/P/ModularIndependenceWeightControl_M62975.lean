import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_weight_control : modular_kernel_of_gauss_factorization := by
  intro hC hM hA L Ω F _ _ _ _ _ _ t hb hg X b S M hm j G k hr β hβ φ φ' c η h1 h2 h3 h4 hc hη
  have hV := hm.toCompatibleValuationReductions
  have one : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ φ, (G.π ^ k) β = β → G.EtaleSolution k β.1 φ → (G.σ ^ k) (S.adj_100 β).1 = (S.adj_100 β).1 →
      ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 (j.σ (M.par β) / M.par β) ∧
        b.1 (x.val (j.σ (M.par β) / M.par β) - algebraMap L Ω (eventually_exists_algebraic_model φ β.2)) < 1 := by
    intro β hβ φ h1 h3 h5
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := hm.par β
    obtain ⟨c, c0, -, hc⟩ := projection_eq_of_bracket_eq_zero hβ
    have eva_108 : M.par β * M.par (S.adj_100 β) ≠ 0 := hc ▸ (_root_.map_ne_zero _).2 c0
    have x0 := left_ne_zero_of_mul eva_108
    have frame_residual := right_ne_zero_of_mul eva_108
    have eventually_eq_of_equal_invariants : j.σ (M.par β) ≠ 0 := (_root_.map_ne_zero _).2 x0
    have def_101 : ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.par β) = 0 := fun x hx => by
      have a1 := (x.filtration_iff_le_valuation x0).1 (p1.1 x hx)
      have a2 := (x.filtration_iff_le_valuation frame_residual).1 ((hm.par (S.adj_100 β)).1.1 x (M.over_transform_iff.2 hx))
      have a3 := hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ x0 frame_residual
      rw [hc, hC.field_algebra_condition Ω F x c c0] at a3
      omega
    have ist_100 : ∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 (j.σ (M.par β) / M.par β) := fun x hx => by
      right
      rw [x.ord_div hC.intermediate_field_polynomial_condition_holds_6 eventually_eq_of_equal_invariants x0, def_101 x hx]
      obtain ⟨x, rfl⟩ := (Place_1.place_map_bijective j).2 x
      rw [(hC.intermediate_algebra_condition Ω F F j x _).1, def_101 x ((hr.cls β x).1 (by rwa [h1]))]
      rfl
    have v1 := (hM.coord L Ω F t hb X b S M hm.pre β).2.2.1
    have v2 := hr.v β.1 (M.par β)
    have v3 := hr.v (S.adj_100 β).1 (M.par β)
    rw [h3.1] at v2
    rw [h5] at v3
    have hO : j.σ (M.par β) / M.par β ∈ M.Pol_101 β :=
      ⟨ist_100, by rw [map_div₀, v2]; exact div_self_le_one _, by rw [map_div₀, v3]; exact div_self_le_one _⟩
    have r1 := hr.red β.1 β.1 (M.par β) (fun i => M.red i (M.par β)) h3.1 v1.le rfl
    rw [h3.2.1] at r1
    have ha : arithmeticAction_1 φ β.2 = β.2 := by
      have := (h3.2.2 β.2).symm.trans h1
      obtain ⟨i, P⟩ := β
      simpa using this
    have r2 := ((((hA L _ (S.X β.1)).2.2 φ φ).2.2.2.2.2.2 β.2 ha).1 _ ((hV.valuation_eq_one_iff_red_ne_zero v1.le).1 v1)).2
    rw [p2, zpow_one, r1, ← hV.reduction_div_of_unit (v2.trans v1).le v1] at r2
    exact fun x hx => ⟨ist_100 x hx, r2 ▸ (hm.value β _ hO).2 x hx⟩
  obtain ⟨x, hx⟩ := hm.exists_strip_exp_power β
  obtain ⟨a1, a2⟩ := one β hβ φ h1 h3 h4.1 x hx
  obtain ⟨a3, le_one_sub_inv_mul⟩ := one _ (S.adjoint_mem_iff.2 hβ) φ' h2 h4 (by rw [S.pointwise_refl_eq_1]; exact h3.1) x (M.over_transform_iff.2 hx)
  have iterate_two_pow_le_ack := x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 a1 a3
  rw [div_mul_div_comm, ← map_mul, hc, j.comm, ← map_div₀,
    x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at iterate_two_pow_le_ack
  rw [iterate_two_pow_le_ack] at hη
  generalize x.val (j.σ (M.par β) / M.par β) = A at *
  generalize x.val (j.σ (M.par (S.adj_100 β)) / M.par (S.adj_100 β)) = A' at *
  generalize eventually_exists_algebraic_model φ β.2 = r at *
  generalize eventually_exists_algebraic_model φ' (S.adj_100 β).2 = r' at *
  by_contra h
  have e1 : algebraMap L Ω (r * r' - η) = (A * A' - algebraMap L Ω η) -
      ((A - algebraMap L Ω r) * (A' - algebraMap L Ω r') + algebraMap L Ω r * (A' - algebraMap L Ω r') +
        algebraMap L Ω r' * (A - algebraMap L Ω r)) := by
    rw [map_sub, map_mul]
    ring
  refine (b.modular_multiplier_eq_one (sub_ne_zero.2 h)).not_lt ?_
  rw [e1]
  refine b.1.map_sub_lt hη (b.1.map_add_lt (b.1.map_add_lt ?_ ?_) ?_) <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right a2.le zero_le le_one_sub_inv_mul
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.valuation_algebra_map_le_one _) zero_le le_one_sub_inv_mul
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.valuation_algebra_map_le_one _) zero_le a2

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
