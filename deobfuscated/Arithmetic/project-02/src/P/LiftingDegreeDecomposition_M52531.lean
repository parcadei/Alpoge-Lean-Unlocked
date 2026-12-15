import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Module NumberField DynamicalSetting_1 Filter
open scoped Classical Pointwise

namespace NumberFieldAbsoluteValue_2

theorem finite_support_transfer {E : Type} [Field E] [NumberField E] [Algebra E base_field] (T : Ext E)
    {f g : AbsoluteValue base_field ℝ → ℝ} (hf : (Function.support fun v => f (T.fin v)).Finite)
    (hg : (Function.support fun v => g (T.fin v)).Finite) :
    T.lie_word_functional_of_graph_condition (fun v => f v + g v) = T.lie_word_functional_of_graph_condition f + T.lie_word_functional_of_graph_condition g := by
  unfold Ext.lie_word_functional_of_graph_condition
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem exists_countable_alg_closed_coeff_field (hP : valued_extension_condition.AbsoluteValueExtensionLaws) (Z : Finset base_field) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E base_field) (T : Ext E),
      valued_extension_condition.Std T ∧ ∀ a ∈ Z, GeneratedFunctionAlgebra E a := by
  obtain ⟨-, h2, -⟩ := hP.plain ℚ
  obtain ⟨E, _, _, _, -, hE⟩ := h2 Z
  obtain ⟨T, hT⟩ := hP.ext E
  exact ⟨E, _, _, _, T, hT, hE⟩

theorem finrank_rat_pos (E : Type) [Field E] [NumberField E] : (0 : ℝ) < finrank ℚ E :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem finite_support_of_generated_family (hP : valued_extension_condition.AbsoluteValueExtensionLaws) {K E : Type} [Field K] [Field E] [NumberField E] [Algebra E base_field]
    (T : Ext E) (φ : K → base_field) (S : Finset K) (hE : ∀ s ∈ S, GeneratedFunctionAlgebra E (φ s)) (hS : ∃ s ∈ S, φ s ≠ 0) :
    (Function.support fun v => Real.log (supported_on.ana_100 ⟨base_field, φ, T.fin v⟩ S)).Finite ∧
      T.lie_word_functional_of_graph_condition (fun v => Real.log (supported_on.ana_100 ⟨base_field, φ, v⟩ S)) = finrank ℚ E * power_series_lift_of_generators φ S := by
  obtain ⟨s, hs, h0⟩ := hS
  have eva_108 : (fun a : S => φ a) ≠ 0 := fun h => h0 (congrFun h ⟨s, hs⟩)
  exact (hP.sum E T S (fun a : S => φ a) (fun a => hE a a.2)).1 eva_108

theorem power_series_lift_nonneg {K : Type} (φ : K → base_field) (S : Finset K) : 0 ≤ power_series_lift_of_generators φ S := by
  unfold power_series_lift_of_generators height_1
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem iSup_image_univ {K ι : Type} [Fintype ι] [DecidableEq K] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (Finset.univ.image c : Finset K) :=
      ⟨fun ⟨a, ha⟩ => by obtain ⟨j, -, -⟩ := Finset.mem_image.mp ha; exact hι.false j⟩
    simp
  · have : Nonempty (Finset.univ.image c : Finset K) :=
      ⟨⟨c hι.some, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨a, ha⟩ => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact le_ciSup (Finite.bddAbove_range fun j => g (c j)) j
    · exact ciSup_le fun j => le_ciSup (f := fun a : (Finset.univ.image c : Finset K) => g a)
        (Finite.bddAbove_range _) ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem lifting_degree_decomposition (hP : valued_extension_condition.AbsoluteValueExtensionLaws) {E : Type} [Field E] [NumberField E] [Algebra E base_field] (T : Ext E)
    (hT : valued_extension_condition.Std T) {A B : AbsoluteValue base_field ℝ → ℝ} {M L : ℕ} (hM : M ≠ 0)
    (hA : (Function.support fun v => A (T.fin v)).Finite) (hB : (Function.support fun v => B (T.fin v)).Finite)
    (h : ∀ v : AbsoluteValue base_field ℝ, Real.log (v (M : base_field)) + A v ≤ Real.log L + B v ∧
      (IsNonarchimedean v → Real.log (v (M : base_field)) + A v ≤ B v)) :
    T.lie_word_functional_of_graph_condition A ≤ T.lie_word_functional_of_graph_condition B + finrank ℚ E * Real.log L := by
  obtain ⟨-, -, -, -, hn⟩ := hP.plain E
  obtain ⟨exists_bounded_lattice_generators_1, hns⟩ := hn M hM
  have hMq : (M : base_field) = up (M : E) := (map_natCast (algebraMap E base_field) M).symm
  have hinf : ∀ u, A (T.inf u) ≤ B (T.inf u) + (Real.log L - Real.log M) := fun u => by
    obtain ⟨σ, hσ⟩ := hT.inf u
    have h1 := (h (T.inf u)).1
    rw [hσ, map_natCast, Complex.norm_natCast] at h1
    linarith
  have hfin : ∀ u : FinitePlace E, A (T.fin u) ≤ B (T.fin u) - Real.log (u (M : E)) := fun u => by
    have h1 := (h (T.fin u)).2 (hT.fin u)
    rw [hMq, T.exists_finite_homogeneous_equations] at h1
    linarith
  have hm : (∑ u : InfinitePlace E, (u.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have sInf : ∑ u : InfinitePlace E, (u.mult : ℝ) * A (T.inf u) ≤
      ∑ u : InfinitePlace E, (u.mult : ℝ) * B (T.inf u) + finrank ℚ E * (Real.log L - Real.log M) := by
    calc _ ≤ ∑ u : InfinitePlace E, (u.mult : ℝ) * (B (T.inf u) + (Real.log L - Real.log M)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinf u) (Nat.cast_nonneg _)
      _ = _ := by rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]; simp only [mul_add]
  have h_le_3314 : ∑ᶠ u, A (T.fin u) ≤ ∑ᶠ u, B (T.fin u) + finrank ℚ E * Real.log M := by
    have hg : (Function.support fun u : FinitePlace E => B (T.fin u) - Real.log (u (M : E))).Finite :=
      (hB.union exists_bounded_lattice_generators_1).subset (Function.support_sub _ _)
    calc _ ≤ ∑ᶠ u : FinitePlace E, (B (T.fin u) - Real.log (u (M : E))) := finsum_le_finsum hA hg hfin
      _ = _ := by rw [finsum_sub_distrib hB exists_bounded_lattice_generators_1, hns]; ring
  unfold Ext.lie_word_functional_of_graph_condition
  linarith

end NumberFieldAbsoluteValue_2

open NumberFieldAbsoluteValue_2 in
theorem absolute_value_valuation_property_1 : zeta_condition_of_matrix_continuity := by
  unfold zeta_condition_of_matrix_continuity number_field_zeta_condition finite_tuple_predicate
  intro hP hSup h_arg_10562 I U K _ _ _ φ κ _ a hφ _
  refine ⟨fun S T hS hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, exc_101⟩ := hT
    filter_upwards [eventually_field_hom_transfer hφ (hSup K S T).2, eventually_field_hom_transfer hφ (hSup K T S).2, hφ.local_factor_congruence hs0, hφ.local_factor_congruence exc_101,
      hφ.mul s t] with i h1 h2 h3 h4 h5
    refine ⟨power_series_lift_nonneg _ _, ?_⟩
    obtain ⟨E, _, _, _, lie_congruence_specialization, -, hE⟩ := exists_countable_alg_closed_coeff_field hP ((S ∪ T ∪ S * T).image (φ i))
    have combine_arithmetic_bounds : ∀ x ∈ S ∪ T ∪ S * T, GeneratedFunctionAlgebra E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨complexity_functional_splitting, logarithmic_error_bound_1⟩ := finite_support_of_generated_family hP lie_congruence_specialization (φ i) S (fun x hx => combine_arithmetic_bounds x (by simp [hx])) ⟨s, hsS, h3⟩
    obtain ⟨rational_box_approximation_of_coordinates, eT⟩ := finite_support_of_generated_family hP lie_congruence_specialization (φ i) T (fun x hx => combine_arithmetic_bounds x (by simp [hx])) ⟨t, htT, h4⟩
    obtain ⟨-, h_arg_9286⟩ := finite_support_of_generated_family hP lie_congruence_specialization (φ i) (S * T) (fun x hx => combine_arithmetic_bounds x (by simp [hx]))
      ⟨s * t, Finset.mul_mem_mul hsS htT, by rw [h5]; exact mul_ne_zero h3 h4⟩
    have h_loc_24996 : (fun v => Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ (S * T))) =
        fun v => Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ S) + Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ T) := by
      funext v
      have pS : 0 < supported_on.ana_100 ⟨base_field, φ i, v⟩ S := (h1 v).2.mpr ⟨s, hsS, hs0⟩
      have matrix_tuple_value : 0 < supported_on.ana_100 ⟨base_field, φ i, v⟩ T := (h2 v).2.mpr ⟨t, htT, exc_101⟩
      rw [← Real.log_mul pS.ne' matrix_tuple_value.ne']
      exact congrArg Real.log (h1 v).1
    exact mul_left_cancel₀ (finrank_rat_pos E).ne' (by rw [← h_arg_9286, h_loc_24996, finite_support_transfer lie_congruence_specialization complexity_functional_splitting rational_box_approximation_of_coordinates, logarithmic_error_bound_1, eT, mul_add])
  · intro hD
    obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, exc_101⟩ := hT
    obtain ⟨M, L, hM, hL, hC⟩ := h_arg_10562 K S T hD
    refine ⟨Real.log L, ?_⟩
    filter_upwards [eventually_field_hom_transfer hφ hC, eventually_field_hom_transfer hφ (hSup K S T).2, eventually_field_hom_transfer hφ (hSup K T S).2, hφ.local_factor_congruence hs0,
      hφ.local_factor_congruence exc_101] with i h1 h2 h3 h4 h5
    obtain ⟨E, _, _, _, lie_congruence_specialization, h_loc_15005, hE⟩ := exists_countable_alg_closed_coeff_field hP ((S ∪ T).image (φ i))
    have combine_arithmetic_bounds : ∀ x ∈ S ∪ T, GeneratedFunctionAlgebra E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨complexity_functional_splitting, logarithmic_error_bound_1⟩ := finite_support_of_generated_family hP lie_congruence_specialization (φ i) S (fun x hx => combine_arithmetic_bounds x (by simp [hx])) ⟨s, hsS, h4⟩
    obtain ⟨rational_box_approximation_of_coordinates, eT⟩ := finite_support_of_generated_family hP lie_congruence_specialization (φ i) T (fun x hx => combine_arithmetic_bounds x (by simp [hx])) ⟨t, htT, h5⟩
    have hMq : (M : base_field) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : ∀ v : AbsoluteValue base_field ℝ,
        Real.log (v (M : base_field)) + Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ S) ≤
          Real.log L + Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ T) ∧
        (IsNonarchimedean v → Real.log (v (M : base_field)) + Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ S) ≤
          Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ T)) := by
      intro v
      have wed_100 : 0 < v (M : base_field) := v.pos hMq
      have pS : 0 < supported_on.ana_100 ⟨base_field, φ i, v⟩ S := (h2 v).2.mpr ⟨s, hsS, hs0⟩
      have matrix_tuple_value : 0 < supported_on.ana_100 ⟨base_field, φ i, v⟩ T := (h3 v).2.mpr ⟨t, htT, exc_101⟩
      refine ⟨?_, fun hna => ?_⟩
      · rw [← Real.log_mul wed_100.ne' pS.ne', ← Real.log_mul hL'.ne' matrix_tuple_value.ne']
        exact Real.log_le_log (mul_pos wed_100 pS) (h1 v).1
      · rw [← Real.log_mul wed_100.ne' pS.ne']
        exact Real.log_le_log (mul_pos wed_100 pS) ((h1 v).2 hna)
    have key := lifting_degree_decomposition hP lie_congruence_specialization h_loc_15005 hM complexity_functional_splitting rational_box_approximation_of_coordinates hle
    rw [logarithmic_error_bound_1, eT] at key
    have hd := finrank_rat_pos E
    nlinarith
  · intro f i
    have : Subsingleton (({f} : Finset K) : Type) :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
    unfold power_series_lift_of_generators height_1
    rw [Height.logHeight_eq_zero_of_subsingleton, zero_div]
  · intro ι _ c
    filter_upwards [hφ.one] with i h1
    obtain ⟨E, _, _, _, lie_congruence_specialization, -, hE⟩ := exists_countable_alg_closed_coeff_field hP ((insert 1 (Finset.univ.image c)).image (φ i))
    have combine_arithmetic_bounds : ∀ x ∈ insert 1 (Finset.univ.image c), GeneratedFunctionAlgebra E (φ i x) :=
      fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨-, e1⟩ := finite_support_of_generated_family hP lie_congruence_specialization (φ i) _ combine_arithmetic_bounds ⟨1, Finset.mem_insert_self _ _, by rw [h1]; exact one_ne_zero⟩
    have e2 := (hP.sum E lie_congruence_specialization ι (fun j => φ i (c j))
      (fun j => combine_arithmetic_bounds _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2.2
    have hsup : ∀ v : AbsoluteValue base_field ℝ, supported_on.ana_100 ⟨base_field, φ i, v⟩ (insert 1 (Finset.univ.image c)) =
        max 1 (⨆ j, v (φ i (c j))) := by
      intro v
      obtain ⟨-, hU, -, h_loc_13305, -⟩ := (hSup K {1} (Finset.univ.image c)).1 ⟨base_field, φ i, v⟩
      rw [Finset.insert_eq, hU, h_loc_13305]
      show max (v (φ i 1)) (⨆ a : (Finset.univ.image c : Finset K), v (φ i a)) = _
      rw [h1, map_one, iSup_image_univ (fun x => v (φ i x)) c]
    have h_loc_24996 : (fun v => Real.log (supported_on.ana_100 ⟨base_field, φ i, v⟩ (insert 1 (Finset.univ.image c)))) =
        fun v => Real.log (max 1 (⨆ j, v (φ i (c j)))) := by
      funext v
      rw [hsup v]
    exact mul_left_cancel₀ (finrank_rat_pos E).ne' (by rw [← e1, h_loc_24996]; exact e2)

end w_arith.ValuedFieldExtensions_5.RingExpr
