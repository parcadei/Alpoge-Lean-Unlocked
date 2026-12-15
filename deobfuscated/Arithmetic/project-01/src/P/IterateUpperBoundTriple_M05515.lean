import P.IterateUpperBoundSixtyFour_M06176

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.CommonModulusApproximation_1

open NumberFieldEmbeddings_1.Closed_1

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [IterateUpperBound H s x i] [IterateUpperBound H s y j]
  [IterateUpperBound H s z k] [IterateUpperBound H s u l] [IterateUpperBound H s v m] [ArithmeticHypotheses H E] [WeightedLevelRepresentation H C]

theorem iterate_upper_bound_triple : IterateUpperBound H s (ridout_reduction_of_small_coordinates E C x y (z, u, v)).1 (max i (max j (max k (max l m))) + 1000) ∧
    IterateUpperBound H s (ridout_reduction_of_small_coordinates E C x y (z, u, v)).2.1 (max i (max j (max k (max l m))) + 1000) ∧
    IterateUpperBound H s (ridout_reduction_of_small_coordinates E C x y (z, u, v)).2.2 (max i (max j (max k (max l m))) + 1000) := by
  unfold ridout_reduction_of_small_coordinates
  exact ⟨.iterate_upper_bound_step x y z u v fun _ => .hei_100 inferInstance (by decide),
    .iterate_upper_bound_step x y z u v fun _ => .hei_100 inferInstance (by decide),
    .iterate_upper_bound_step x y z u v fun _ => .hei_100 inferInstance (by decide)⟩

omit [IterateUpperBound H s x i] [IterateUpperBound H s y j] [IterateUpperBound H s z k] [IterateUpperBound H s u l] [IterateUpperBound H s v m] in
theorem prime_power_bound_le_jump (hH : Num_100 H) (a d : ℕ) : scaled_translated_frame_bound E C a d ≤ jump_1 H (a + d) := by
  have ⟨_, _⟩ : IterateUpperBound H (a + d) a 0 ∧ IterateUpperBound H (a + d) d 0 := ⟨.exists_valuation_adapted_coordinates le_self_add, .exists_valuation_adapted_coordinates le_add_self⟩
  unfold scaled_translated_frame_bound weight_factor
  have o : IterateUpperBound H (a + d) (8 * a) 10 := .hei_100 inferInstance (by decide)
  have one : IterateUpperBound H (a + d) 1 10 := .hei_100 inferInstance (by decide)
  have it := (IterateUpperBound.iterate (F := ridout_reduction_of_small_coordinates E C d (8 * a)) (a := (1, 1, 1)) (i := 10)
    (P := fun j (p : ℕ × ℕ × ℕ) => IterateUpperBound H (a + d) p.1 j ∧ IterateUpperBound H (a + d) p.2.1 j ∧ IterateUpperBound H (a + d) p.2.2 j)
    1000 ⟨one, one, one⟩ (fun j p l ⟨_, _, _⟩ => ?_) (8 * a + 1)).2.2
  · have : IterateUpperBound H (a + d) (128 * (d + 1) * ((ridout_reduction_of_small_coordinates E C d (8 * a))^[8 * a + 1] (1, 1, 1)).2.2)
        (10 + (8 * a + 1) * 1000 + 10) := .hei_100 inferInstance (by omega)
    exact this.le_jump_of_two_iterate_bounds hH inferInstance (by decide)
  · have := o.hei_100 l
    obtain ⟨p₁, p₂, p₃⟩ := iterate_upper_bound_triple (H := H) (E := E) (C := C) (s := a + d) (x := d) (y := 8 * a)
      (z := p.1) (u := p.2.1) (v := p.2.2)
    exact ⟨p₁.hei_100 (by omega), p₂.hei_100 (by omega), p₃.hei_100 (by omega)⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.CommonModulusApproximation_1
