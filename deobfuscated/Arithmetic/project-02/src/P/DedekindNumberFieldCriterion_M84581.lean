import P.FiniteDimensionalOfFiniteOrders_M03501
import P.EncardComplOfEventualCount_M58816
import P.OrderNonposOfRegular_M69909

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field

theorem dedekind_number_field_criterion_11 : dedekind_closure_criterion := by
  intro _ hc hp hs k K _ _ _ _ g j hg ⟨t, ht⟩
  obtain ⟨hr, hP⟩ := hp k K g j hg ⟨t, ht⟩
  obtain ⟨y, hy, h⟩ := hs k K g j hg ⟨t, ht⟩
  obtain ⟨trace_bound_of_entry_bounds, hfd, exi_115⟩ := hg.2 y fun ⟨a, e⟩ => h.ne (e ▸ order_algebra_map_eq_zero j a)
  obtain ⟨-, hD, hF, hm, -⟩ := hc k K y trace_bound_of_entry_bounds hfd
  have off := regular_iff_integral_adjoin hy h
  have exists_valuation_extension_adjoin : ∀ f, ∃ c ≠ 0, regular_at_laurent_place j c ∧ regular_at_laurent_place j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, regular_at_laurent_place j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := order_nonpos_of_regular hg hP hf; omega⟩
  refine ⟨⟨fun z hz => ?_, ?_⟩, integrally_closed_regular_away_from_pole hr hy h inferInstance, exists_valuation_extension_adjoin⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact order_nonpos_of_regular hg hP hf
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, regular_at_laurent_place j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, pair_eq_code_of_equality, e⟩ ⟨f', hf', h_loc_4499, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero pair_eq_code_of_equality h_loc_4499, by rw [order_map_mul_2 j pair_eq_code_of_equality h_loc_4499, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := exists_valuation_extension_adjoin t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  obtain ⟨d, hd⟩ := neg _ hy
  have ha' := order_map_mul_2 j c0 t0
  refine .trans (congrArg _ (Set.ext fun i => ?_)) (encard_compl_of_eventual_count S (a := a) (d := d) ⟨_, hct, mul_ne_zero c0 t0, ha⟩
    ⟨c, hc, c0, by omega⟩ (by omega) (exi_115.mono fun m e => .trans (congrArg (· + g) ?_) e))
  · refine ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, pair_eq_code_of_equality, e⟩
  have hO : {n : ℤ | ∃ v ∈ bounded_degree_values k y m, v ≠ 0 ∧ ((j : K →+ k⸨X⸩) v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' {i | i ∈ S ∧ i ≤ m * d} := by
    have : ∀ v (i : ℕ), (j v).order = -i → (v ∈ bounded_degree_values k y m ↔ regular_at_laurent_place j v ∧ i ≤ m * d) := fun v i e => by
      rw [hm, ← off]
      refine and_congr_right fun wed_100 => ?_
      rw [integral_over_adjoin_inv hP h wed_100, hd, e, mul_neg, neg_le_neg_iff]
      norm_cast
    ext n
    constructor
    · rintro ⟨v, wed_100, v0, rfl⟩
      obtain ⟨i, e⟩ := neg v ((off _).2 ((hm _ _).1 wed_100).1)
      exact ⟨i, ⟨⟨v, ((this v i e).1 wed_100).1, v0, e⟩, ((this v i e).1 wed_100).2⟩, e.symm⟩
    · rintro ⟨i, ⟨⟨v, wed_100, v0, e⟩, hi⟩, rfl⟩
      exact ⟨v, (this v i e).2 ⟨wed_100, hi⟩, v0, e⟩
  rw [(finite_dimensional_of_finite_orders_1 (j : K →+ k⸨X⸩) j.injective (laurent_embedding_smul j) _
    (hO ▸ ((Set.finite_Iic _).subset fun _ h => h.2).image _)).2, hO,
    Set.ncard_image_of_injective _ fun _ _ h => by simpa using h]

end w_arith.PolynomialLinearAlgebra_1.Field
