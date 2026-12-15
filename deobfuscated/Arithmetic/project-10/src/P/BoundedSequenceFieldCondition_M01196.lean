module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open NumberField AbcStatement_1 Filter

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private def ultrafilter_ideal_condition (U : Ultrafilter ℕ) (J : ℕ → ℝ) (a : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ht (a i) ≤ C * J i

private def bounded_sequence_subring (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (hL : UniformBoxBounds) (blo_104 : ∀ᶠ i in U, 1 ≤ J i) : Subring (∀ i, F i) where
  carrier := {a | ultrafilter_ideal_condition U J a}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i h_loc_17455 h_loc_20039
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.2.1
    simp only [Pi.mul_apply]
    linarith
  one_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).2.1]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D + 1, ?_⟩
    filter_upwards [hC, hD, blo_104] with i h_loc_17455 h_loc_20039 hJi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.1
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).1]⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i h_loc_17455
    simpa [((hL.1 (F i)).2.2 (a i) (a i)).2.2.2.1] using h_loc_17455

private def box_bound_ideal (hL : UniformBoxBounds) (blo_104 : ∀ᶠ i in U, 1 ≤ J i) : Ideal (bounded_sequence_subring U J F hL blo_104) where
  carrier := {a | ∀ᶠ i in U, (a : ∀ i, F i) i = 0}
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai pri_105
    simp [hai, pri_105]
  zero_mem' := Eventually.of_forall fun i => by simp
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with i hai
    simp [hai]

private lemma mem_box_bound_ideal {hL : UniformBoxBounds} {blo_104 : ∀ᶠ i in U, 1 ≤ J i} (a : bounded_sequence_subring U J F hL blo_104) :
    a ∈ box_bound_ideal (F := F) hL blo_104 ↔ ∀ᶠ i in U, (a : ∀ i, F i) i = 0 := Iff.rfl

private lemma is_field_bounded_sequence_quotient (hL : UniformBoxBounds) (blo_104 : ∀ᶠ i in U, 1 ≤ J i) :
    IsField (bounded_sequence_subring U J F hL blo_104 ⧸ box_bound_ideal (F := F) hL blo_104) where
  exists_pair_ne := by
    refine ⟨0, 1, Ideal.Quotient.zero_ne_one_iff.mpr ((Ideal.ne_top_iff_one _).mpr fun h => ?_)⟩
    obtain ⟨i, hi⟩ := ((mem_box_bound_ideal _).mp h).exists
    exact one_ne_zero (α := F i) (by simpa using hi)
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ∀ᶠ i in U, (a : ∀ i, F i) i ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun h => hx ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_box_bound_ideal a).mpr h)
    obtain ⟨C, hC⟩ := a.2
    have hb : ultrafilter_ideal_condition U J (fun i => ((a : ∀ i, F i) i)⁻¹) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i h_loc_17455
      rw [((hL.1 (F i)).2.2 ((a : ∀ i, F i) i) 0).2.2.2.2]
      exact h_loc_17455
    refine ⟨Ideal.Quotient.mk _ ⟨_, hb⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_box_bound_ideal]
    filter_upwards [hna] with i hi
    simp [hi]

private def box_quotient_coordinate (hL : UniformBoxBounds) (blo_104 : ∀ᶠ i in U, 1 ≤ J i) (i : ℕ)
    (x : bounded_sequence_subring U J F hL blo_104 ⧸ box_bound_ideal (F := F) hL blo_104) : F i :=
  ((Ideal.Quotient.mk_surjective x).choose : ∀ i, F i) i

private lemma eventually_quotient_map_mk (hL : UniformBoxBounds) (blo_104 : ∀ᶠ i in U, 1 ≤ J i) (a : bounded_sequence_subring U J F hL blo_104) :
    ∀ᶠ i in U, box_quotient_coordinate hL blo_104 i (Ideal.Quotient.mk _ a) = (a : ∀ i, F i) i := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (box_bound_ideal (F := F) hL blo_104) a)).choose_spec
  rw [Ideal.Quotient.eq, mem_box_bound_ideal] at h
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp (by simpa [box_quotient_coordinate] using hi)

theorem bounded_sequence_field_condition : field_generator_condition_1 := by
  intro hL U J F _ _ blo_104
  have h1 : ∀ᶠ i in U, (1 : ℝ) ≤ J i := blo_104.eventually_ge_atTop 1
  have hmax : (box_bound_ideal (U := U) (F := F) hL h1).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (is_field_bounded_sequence_quotient hL h1)
  letI : Field (bounded_sequence_subring U J F hL h1 ⧸ box_bound_ideal (F := F) hL h1) := Ideal.Quotient.field _
  haveI : CharZero (bounded_sequence_subring U J F hL h1 ⧸ box_bound_ideal (F := F) hL h1) := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (box_bound_ideal (F := F) hL h1)), Ideal.Quotient.eq_zero_iff_mem, mem_box_bound_ideal] at hn
    obtain ⟨i, hi⟩ := hn.exists
    exact_mod_cast (by simpa using hi : ((n : F i)) = 0)
  refine ⟨NumberFieldLimitModel.mk (bounded_sequence_subring U J F hL h1 ⧸ box_bound_ideal (F := F) hL h1) (box_quotient_coordinate hL h1) ?_ ?_ ?_ ?_ ?_⟩
  · have := eventually_quotient_map_mk (F := F) hL h1 1
    rw [map_one] at this
    simpa using this
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := eventually_quotient_map_mk (F := F) hL h1 (a + b)
    rw [map_add] at h
    filter_upwards [h, eventually_quotient_map_mk (F := F) hL h1 a, eventually_quotient_map_mk (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := eventually_quotient_map_mk (F := F) hL h1 (a * b)
    rw [map_mul] at h
    filter_upwards [h, eventually_quotient_map_mk (F := F) hL h1 a, eventually_quotient_map_mk (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x
    exact (Ideal.Quotient.mk_surjective x).choose.2
  · intro a C ha
    refine ⟨Ideal.Quotient.mk _ ⟨a, C, ha⟩, ?_⟩
    exact eventually_quotient_map_mk (F := F) hL h1 ⟨a, C, ha⟩

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
