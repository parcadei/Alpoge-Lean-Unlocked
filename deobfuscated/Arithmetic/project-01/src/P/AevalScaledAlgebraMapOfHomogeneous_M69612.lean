import P.ModelLiftingPrinciples_M96061


noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1

namespace w_arith.dyadic_derivation_condition.Ramification_1

theorem aeval_scaled_algebra_map_of_homogeneous {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {H : MvPolynomial σ R} {d : ℕ} (hH : H.IsHomogeneous d) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) H = c ^ d * aeval v H := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hH (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def projective_graded_equations (Y : ProjectiveImageCriterion k K) : GradedEquationFamily Y where
  count := 0
  size := 0
  eqn := fun j => j.elim0
  deg := fun j => j.elim0
  level := 1
  weight := fun j => j.elim0
  trace_constant_pos := one_pos
  homogeneous := fun j => j.elim0
  proper := fun j => j.elim0

theorem exists_unit_same_differential (O : ValuationSubring K) {z : K} (hz : z ∈ O) :
    ∃ u : K, O.valuation u = 1 ∧ KaehlerDifferential.D k K u = KaehlerDifferential.D k K z := by
  by_cases h : O.valuation z = 1
  · exact ⟨z, h, rfl⟩
  · refine ⟨1 + z, O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff z).2 hz) h), ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem plane_parameter_condition_of_multipliers (Y : ProjectiveImageCriterion k K) (O : ValuationSubring K) {p m : ℕ}
    {ω : PluriForm_1 k K p m} (h : IsRegularOn_1 k p m (O : Set K) ω) : (projective_graded_equations Y).plane_parametrization_condition O ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  choose u hu hD using fun a e i => exists_unit_same_differential (k := k) O (hz a e i)
  have hu0 : ∀ a, ∏ e, ∏ i, u a e i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => by
      intro h0; simpa [h0] using hu a e i
  have hw : ∀ a e, wedgeD_1 k p (u a e) = wedgeD_1 k p (z a e) := fun a e => by
    simp only [wedgeD_1, hD]
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u, fun _ _ _ => none, fun a e i => hu a e i, fun a => ?_, ?_⟩
  · have hmem : c a * ∏ e, ∏ i, u a e i ∈ O := mul_mem (hc a) (prod_mem fun e _ =>
      prod_mem fun i _ => (O.valuation_le_one_iff _).1 (hu a e i).le)
    simpa [projective_graded_equations] using (O.valuation_le_one_iff _).2 hmem
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hu0 a)]
    simp only [hw]

section ProperIntegralVariety

variable {k : Type} [Field k] (V : HomogeneousPrimeIdeal k)

theorem aeval_eq_quotient_map (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.exists_geometric_bound_of_generators P = algebraMap _ V.bombieri_lang_data (Ideal.Quotient.mk V.ideal P) := by
  have h : (aeval V.exists_geometric_bound_of_generators : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.bombieri_lang_data) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.bombieri_lang_data).comp
        (Ideal.Quotient.mkₐ k V.ideal) :=
    algHom_ext fun i => by simp [HomogeneousPrimeIdeal.exists_geometric_bound_of_generators]
  exact congrArg (· P) h

theorem aeval_eq_zero_iff_mem_ideal_1 (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.exists_geometric_bound_of_generators P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_eq_quotient_map, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem coordinate_eq_zero_iff_mem (i : Fin (V.M + 1)) : V.exists_geometric_bound_of_generators i = 0 ↔ X i ∈ V.ideal := by
  rw [← aeval_eq_zero_iff_mem_ideal_1, aeval_X]

theorem exists_local_uniform_crt : ∃ (Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families) (ι : Fin (Y.M + 1) → Fin (V.M + 1)),
    (∀ j, (Y.x j : V.bombieri_lang_data) = V.exists_geometric_bound_of_generators (ι j) / V.exists_geometric_bound_of_generators (ι 0)) ∧ (∀ j, X (ι j) ∉ V.ideal) ∧
      ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := by
  classical
  obtain ⟨b, hb⟩ := V.relevant
  let S := {i : Fin (V.M + 1) // X i ∉ V.ideal}
  have hcard : Fintype.card S = Fintype.card S - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨b, hb⟩⟩)).symm
  let e : Fin (Fintype.card S - 1 + 1) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let ι : Fin (Fintype.card S - 1 + 1) → Fin (V.M + 1) := fun j => (e j).1
  have hι : ∀ j, X (ι j) ∉ V.ideal := fun j => (e j).2
  have hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp [ι]⟩
  have hc : ∀ j, V.exists_geometric_bound_of_generators (ι j) ≠ 0 := fun j => (coordinate_eq_zero_iff_mem V _).not.2 (hι j)
  have hmem : ∀ j, V.exists_geometric_bound_of_generators (ι j) / V.exists_geometric_bound_of_generators (ι 0) ∈ V.coordinate_field_of_two_families := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨ι j, ι 0, hι 0, rfl⟩
  let x : Fin (Fintype.card S - 1 + 1) → V.coordinate_field_of_two_families := fun j => ⟨_, hmem j⟩
  refine ⟨{ M := Fintype.card S - 1, x := x, x_zero := ?_, x_ne := ?_, integral_comparison_eq := ?_ }, ι,
    fun j => rfl, hι, hsurj⟩
  · exact Subtype.ext (div_self (hc 0))
  · intro j h
    exact div_ne_zero (hc j) (hc 0) (congrArg Subtype.val h)
  · rw [eq_top_iff]
    rintro y -
    have hle : V.coordinate_field_of_two_families ≤ IntermediateField.adjoin k (V.coordinate_field_of_two_families.val '' Set.range x) := by
      change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators j} ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      by_cases hi : X i ∈ V.ideal
      · rw [(coordinate_eq_zero_iff_mem V i).2 hi, zero_div]
        exact zero_mem _
      · obtain ⟨a, rfl⟩ := hsurj i hi
        obtain ⟨a', rfl⟩ := hsurj j hj
        have h : V.exists_geometric_bound_of_generators (ι a) / V.exists_geometric_bound_of_generators (ι a') = (x a : V.bombieri_lang_data) / x a' := by
          simp only [x, div_div_div_cancel_right₀ (hc 0)]
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨x a, ⟨a, rfl⟩, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨x a', ⟨a', rfl⟩, rfl⟩)
    have hy : (y : V.bombieri_lang_data) ∈ (IntermediateField.adjoin k (Set.range x)).map V.coordinate_field_of_two_families.val := by
      rw [IntermediateField.adjoin_map]
      exact hle y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show z = y from Subtype.ext hzy] at hz

theorem projective_image_homogeneous_test (Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families) (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.bombieri_lang_data) = V.exists_geometric_bound_of_generators (ι j) / V.exists_geometric_bound_of_generators (ι 0)) (hc : V.exists_geometric_bound_of_generators (ι 0) ≠ 0)
    {H : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ} (hH : H.IsHomogeneous d) :
    aeval Y.x H = 0 ↔ rename ι H ∈ V.ideal := by
  have h : ((aeval Y.x H : V.coordinate_field_of_two_families) : V.bombieri_lang_data) =
      (V.exists_geometric_bound_of_generators (ι 0))⁻¹ ^ d * aeval V.exists_geometric_bound_of_generators (rename ι H) := by
    have h2 : (fun i => V.coordinate_field_of_two_families.val (Y.x i)) = fun i => (V.exists_geometric_bound_of_generators (ι 0))⁻¹ * V.exists_geometric_bound_of_generators (ι i) :=
      funext fun i => by
        change (Y.x i : V.bombieri_lang_data) = _
        rw [hx, div_eq_inv_mul]
    calc ((aeval Y.x H : V.coordinate_field_of_two_families) : V.bombieri_lang_data) = V.coordinate_field_of_two_families.val (aeval Y.x H) := rfl
      _ = aeval (fun i => V.coordinate_field_of_two_families.val (Y.x i)) H := comp_aeval_apply _ _ _
      _ = aeval (fun i => (V.exists_geometric_bound_of_generators (ι 0))⁻¹ * V.exists_geometric_bound_of_generators (ι i)) H := by rw [h2]
      _ = (V.exists_geometric_bound_of_generators (ι 0))⁻¹ ^ d * aeval (V.exists_geometric_bound_of_generators ∘ ι) H := aeval_scaled_algebra_map_of_homogeneous hH _ _
      _ = _ := by rw [aeval_rename]
  rw [← aeval_eq_zero_iff_mem_ideal_1, ← ZeroMemClass.coe_eq_zero, h]
  simp [hc]

end ProperIntegralVariety

end w_arith.dyadic_derivation_condition.Ramification_1

namespace w_arith.dyadic_derivation_condition

open Ramification_1 in
theorem intermediate_field_valuation_estimate_6 : bombieri_lang_bound_of_homogeneous_separator := by
  intro h_arg_3959 k _ _ V F _ _ _ h_loc_17519 hspec
  apply h_loc_17519
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := exists_local_uniform_crt V
  have hc : V.exists_geometric_bound_of_generators (ι 0) ≠ 0 := (coordinate_eq_zero_iff_mem V _).not.2 (hι 0)
  have hlo_133 : (projective_graded_equations Y).projective_tuple_condition_1 m τ f :=
    ⟨hp, hind, fun i O hO => plane_parameter_condition_of_multipliers Y O (hreg i O hO)⟩
  obtain ⟨G, g, hG, h_ne_zero_1114, h_loc_7876⟩ := h_arg_3959 k V.coordinate_field_of_two_families Y (projective_graded_equations Y) p m τ f hlo_133 F ∅
  refine ⟨rename ι G, g, hG.rename_isHomogeneous,
    fun hmem => h_ne_zero_1114 ((projective_image_homogeneous_test V Y ι hx hc hG).2 hmem), fun y hy => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : point_character_compatible Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun H e hH h_loc_17913 => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_loc_15161 : X i ∉ V.ideal := fun h_loc_15161 => hi (by simpa using hy.2 _ h_loc_15161)
      obtain ⟨j, rfl⟩ := hsurj i h_loc_15161
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((projective_image_homogeneous_test V Y ι hx hc hH).1 h_loc_17913)
  have h := h_loc_7876 (y ∘ ι) exists_ad_nilpotent_eigenvector_of_row_pairings fun w ⟨j, _⟩ => j.elim0
  rwa [← aeval_rename] at h

end w_arith.dyadic_derivation_condition
