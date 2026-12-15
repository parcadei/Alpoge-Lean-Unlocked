import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr.FiniteRealSums_1

open Filter
open scoped Pointwise

variable {K : Type} (τ : supported_on K)

theorem directional_estimate_nonneg (S : Finset K) : 0 ≤ τ.ana_100 S := by
  unfold supported_on.ana_100
  exact Real.iSup_nonneg fun _ => τ.v.nonneg _

theorem place_value_le_finset_bound {S : Finset K} {a : K} (ha : a ∈ S) : τ.v (τ.φ a) ≤ τ.ana_100 S := by
  unfold supported_on.ana_100
  exact le_ciSup (f := fun b : S => τ.v (τ.φ b)) (Set.finite_range _).bddAbove ⟨a, ha⟩

theorem generated_sup_and_bound {S : Finset K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ S, τ.v (τ.φ a) ≤ c) : τ.ana_100 S ≤ c := by
  unfold supported_on.ana_100
  exact Real.iSup_le (fun a => h a a.2) hc

theorem directional_estimate_empty : τ.ana_100 ∅ = 0 :=
  le_antisymm (generated_sup_and_bound τ le_rfl fun a ha => absurd ha (Finset.notMem_empty a)) (directional_estimate_nonneg τ _)

theorem exists_coordinate_representative {S : Finset K} (hS : S.Nonempty) : ∃ a ∈ S, τ.ana_100 S = τ.v (τ.φ a) := by
  have : Nonempty S := hS.coe_sort
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b : S => τ.v (τ.φ b))
  exact ⟨a, a.2, ha.symm⟩

theorem directional_estimate_union [DecidableEq K] (S T : Finset K) : τ.ana_100 (S ∪ T) = max (τ.ana_100 S) (τ.ana_100 T) := by
  apply le_antisymm
  · refine generated_sup_and_bound τ ((directional_estimate_nonneg τ S).trans (le_max_left _ _)) fun a ha => ?_
    rcases Finset.mem_union.mp ha with h | h
    · exact (place_value_le_finset_bound τ h).trans (le_max_left _ _)
    · exact (place_value_le_finset_bound τ h).trans (le_max_right _ _)
  · exact max_le (generated_sup_and_bound τ (directional_estimate_nonneg τ _) fun a ha => place_value_le_finset_bound τ (Finset.mem_union_left T ha))
      (generated_sup_and_bound τ (directional_estimate_nonneg τ _) fun a ha => place_value_le_finset_bound τ (Finset.mem_union_right S ha))

theorem estimate_singleton (a : K) : τ.ana_100 {a} = τ.v (τ.φ a) :=
  le_antisymm (generated_sup_and_bound τ (τ.v.nonneg _) fun b hb => by rw [Finset.mem_singleton.mp hb])
    (place_value_le_finset_bound τ (Finset.mem_singleton_self a))

theorem sup_product_valuation_mul [Field K] [DecidableEq K] {S T : Finset K}
    (hm : ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b) : τ.ana_100 (S * T) = τ.ana_100 S * τ.ana_100 T := by
  apply le_antisymm
  · refine generated_sup_and_bound τ (mul_nonneg (directional_estimate_nonneg τ S) (directional_estimate_nonneg τ T)) fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hc
    rw [hm a ha b hb, map_mul]
    exact mul_le_mul (place_value_le_finset_bound τ ha) (place_value_le_finset_bound τ hb) (τ.v.nonneg _) (directional_estimate_nonneg τ S)
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [directional_estimate_empty, zero_mul]
      exact directional_estimate_nonneg τ _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [directional_estimate_empty, mul_zero]
      exact directional_estimate_nonneg τ _
    obtain ⟨a, ha, complex_linear_part_basis⟩ := exists_coordinate_representative τ hS
    obtain ⟨b, hb, antilinear_part_eq⟩ := exists_coordinate_representative τ hT
    rw [complex_linear_part_basis, antilinear_part_eq, ← map_mul, ← hm a ha b hb]
    exact place_value_le_finset_bound τ (Finset.mul_mem_mul ha hb)

theorem polynomial_system_bounds [Field K] {S : Finset K} (h0 : τ.φ 0 = 0) (eva_108 : ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0) :
    0 < τ.ana_100 S ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [directional_estimate_empty] at hpos
      exact absurd hpos (lt_irrefl 0)
    obtain ⟨a, ha, complex_linear_part_basis⟩ := exists_coordinate_representative τ hS
    refine ⟨a, ha, fun h => ?_⟩
    rw [complex_linear_part_basis, h, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, ha0⟩
    exact (τ.v.pos (eva_108 a ha ha0)).trans_le (place_value_le_finset_bound τ ha)

theorem ev_mul_congr [Field K] (S T : Finset K) :
    ∀ᶠ τ in gen K, ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  exact eventually_field_hom_supported.mul a b

theorem inverse_reduction_compatibility [Field K] (S : Finset K) : ∀ᶠ τ in gen K, ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  by_cases ha : a = 0
  · exact .of_forall fun _ h => absurd ha h
  · exact (eventually_field_hom_supported.local_factor_congruence ha).mono fun _ h _ => h

end w_arith.ValuedFieldExtensions_5.RingExpr.FiniteRealSums_1

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter
open scoped Classical Pointwise

theorem valuation_equivalence_condition_holds : valuation_equivalence_condition_2 := by
  intro K _ S T
  refine ⟨fun τ => ⟨FiniteRealSums_1.directional_estimate_nonneg τ S, FiniteRealSums_1.directional_estimate_union τ S T,
    fun a ha => FiniteRealSums_1.place_value_le_finset_bound τ ha, FiniteRealSums_1.estimate_singleton τ, FiniteRealSums_1.exists_coordinate_representative τ⟩, ?_⟩
  filter_upwards [FiniteRealSums_1.ev_mul_congr S T, eventually_field_hom_supported.exists_bounded_local_ideal_expansion, FiniteRealSums_1.inverse_reduction_compatibility S] with τ hm h0 eva_108
  exact ⟨FiniteRealSums_1.sup_product_valuation_mul τ hm, FiniteRealSums_1.polynomial_system_bounds τ h0 eva_108⟩

end w_arith.ValuedFieldExtensions_5.RingExpr
