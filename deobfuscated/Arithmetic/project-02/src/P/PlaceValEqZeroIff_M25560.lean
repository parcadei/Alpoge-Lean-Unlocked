import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

namespace FinsuppSubmoduleMap

private noncomputable def local_coefficient (P : Place_1 k F) (n : ℤ) (α : Place_1 k F → F) : k :=
  P.val (P.exists_bounded_homogeneous_reduction ^ n * α P)

private noncomputable def place_power_family (P : Place_1 k F) (n : ℤ) : Place_1 k F → F :=
  fun Q => if Q = P then P.exists_bounded_homogeneous_reduction ^ n else 0

private theorem exists_local_divisor_approximation (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) {E : CartierDivisor k F}
    {α : Place_1 k F → F} : α ∈ divisor_section_space E ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(E P)) (α P) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact P.local_contribution_bound_zero _
    | add x y _ _ hx hy => intro P; exact hA k F P _ _ _ (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      have h := P.place_bound_const_mul hM (P.constant_regular_at_place hC c) (hx P)
      simp only [zero_add] at h
      simpa only [Pi.smul_apply, Algebra.smul_def] using h
  · intro h
    exact Submodule.subset_span h

private theorem divisor_section_space_mono {D E : CartierDivisor k F} (h : D ≤ E) : divisor_section_space D ≤ divisor_section_space E :=
  Submodule.span_mono fun _ hα P => P.place_order_antitone (neg_le_neg (h P)) (hα P)

omit [IsCurveFunctionField k F] in
private theorem mem_diagonal_iff_1 {g : Place_1 k F → F} : g ∈ exists_rational_shift_diagonal k F ↔ ∃ f : F, g = fun _ => f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem mem_translate_iff_constant_section (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    {E : CartierDivisor k F} {f : F} : f ∈ galois_double_theta_translate k E ↔ (fun _ : Place_1 k F => f) ∈ divisor_section_space E := by
  rw [hI k F, exists_local_divisor_approximation hM hA hC]

private theorem order_bound_uniformizer_pow_mul_iff (hM : intermediate_field_polynomial_condition_52) (hP : polynomial_extension_condition_13) (P : Place_1 k F)
    {m n : ℤ} {x : F} : P.finrank_le_sum_local_contributions m (P.exists_bounded_homogeneous_reduction ^ n * x) ↔ P.finrank_le_sum_local_contributions (m - n) x := by
  by_cases hx : x = 0
  · simp [hx, Place_1.finrank_le_sum_local_contributions]
  have ht := P.homogeneous_reduction_ne_zero hP
  have eva_108 : P.exists_bounded_homogeneous_reduction ^ n * x ≠ 0 := mul_ne_zero (zpow_ne_zero n ht) hx
  rw [P.filtration_iff_le_valuation eva_108, P.filtration_iff_le_valuation hx, hM k F P _ _ (zpow_ne_zero n ht) hx, P.valuation_exponent_zpow_1 hM ht,
    P.rec_101 hP]
  omega

private theorem residue_sub_scalar_mul (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4)
    (P : Place_1 k F) {x y : F} (hx : P.finrank_le_sum_local_contributions 0 x) (hy : P.finrank_le_sum_local_contributions 0 y) (c : k) :
    P.val (x - algebraMap k F c * y) = P.val x - c * P.val y := by
  apply P.transfer_of_surjective_reindexing hM hA hC hV
  have h : x - algebraMap k F c * y - algebraMap k F (P.val x - c * P.val y) =
      (x - algebraMap k F (P.val x)) - algebraMap k F c * (y - algebraMap k F (P.val y)) := by
    rw [map_sub, map_mul]
    ring
  rw [h]
  refine P.local_bound_sub hM hA (P.sub_residue_mem_next hV hx) ?_
  simpa using P.place_bound_const_mul hM (P.constant_regular_at_place hC c) (P.sub_residue_mem_next hV hy)

private theorem place_val_eq_zero_iff (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4)
    (P : Place_1 k F) {y : F} (hy : P.finrank_le_sum_local_contributions 0 y) : P.val y = 0 ↔ P.finrank_le_sum_local_contributions 1 y := by
  constructor
  · intro h
    simpa [h] using P.sub_residue_mem_next hV hy
  · intro h
    exact P.transfer_of_surjective_reindexing hM hA hC hV (by simpa using h)

private theorem section_coefficient_sub_smul (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hP : polynomial_extension_condition_13)
    (hV : intermediate_polynomial_condition_4) {E : CartierDivisor k F} (P : Place_1 k F) {a b : Place_1 k F → F} (ha : a ∈ divisor_section_space E)
    (hb : b ∈ divisor_section_space E) (c : k) :
    local_coefficient P (E P) (a - c • b) = local_coefficient P (E P) a - c * local_coefficient P (E P) b := by
  rw [exists_local_divisor_approximation hM hA hC] at ha hb
  have h0 : ∀ β : Place_1 k F → F, (∀ Q : Place_1 k F, Q.finrank_le_sum_local_contributions (-(E Q)) (β Q)) →
      P.finrank_le_sum_local_contributions 0 (P.exists_bounded_homogeneous_reduction ^ (E P) * β P) := fun β hβ => by
    rw [order_bound_uniformizer_pow_mul_iff hM hP]
    simpa using hβ P
  unfold local_coefficient
  have h : P.exists_bounded_homogeneous_reduction ^ (E P) * (a - c • b) P =
      P.exists_bounded_homogeneous_reduction ^ (E P) * a P - algebraMap k F c * (P.exists_bounded_homogeneous_reduction ^ (E P) * b P) := by
    rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
    ring
  rw [h, residue_sub_scalar_mul hM hA hC hV P (h0 a ha) (h0 b hb)]

private theorem single_place_divisor_step (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hP : polynomial_extension_condition_13) (hV : intermediate_polynomial_condition_4) {A C : CartierDivisor k F} {P : Place_1 k F} (h_le_822 : C P = A P + 1)
    (h_ne_zero_107 : ∀ Q : Place_1 k F, Q ≠ P → C Q = A Q) {α : Place_1 k F → F} (hα : α ∈ divisor_section_space C) :
    α ∈ divisor_section_space A ↔ local_coefficient P (C P) α = 0 := by
  rw [exists_local_divisor_approximation hM hA hC] at hα ⊢
  have h0 : P.finrank_le_sum_local_contributions 0 (P.exists_bounded_homogeneous_reduction ^ (C P) * α P) := by
    rw [order_bound_uniformizer_pow_mul_iff hM hP]
    simpa using hα P
  unfold local_coefficient
  rw [place_val_eq_zero_iff hM hA hC hV P h0, order_bound_uniformizer_pow_mul_iff hM hP, h_le_822,
    show (1 : ℤ) - (A P + 1) = -(A P) by ring]
  constructor
  · intro h
    exact h P
  · intro h Q
    by_cases hQ : Q = P
    · rw [hQ]
      exact h
    · rw [← h_ne_zero_107 Q hQ]
      exact hα Q

private theorem place_increment_dimension_bound (h_le_8086 : polynomial_extension_condition_10) (hSt : valued_field_condition) (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52)
    (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hP : polynomial_extension_condition_13) (hV : intermediate_polynomial_condition_4) (A C : CartierDivisor k F)
    (P : Place_1 k F) (hCs : C = A + Finsupp.single P 1) (hfin : FiniteDimensional k (divisor_section_space_1 k A)) :
    FiniteDimensional k (divisor_section_space_1 k C) ∧ (divisor_degree k A : ℤ) - divisor_degree k C =
      1 - ((Module.finrank k (galois_double_theta_translate k C) : ℤ) - Module.finrank k (galois_double_theta_translate k A)) := by
  have h_le_822 : C P = A P + 1 := by simp [hCs]
  have h_ne_zero_107 : ∀ Q : Place_1 k F, Q ≠ P → C Q = A Q := fun Q hQ => by
    simp [hCs, Ne.symm hQ]
  have hAC : A ≤ C := Finsupp.le_def.mpr fun Q => by
    by_cases hQ : Q = P
    · rw [hQ, h_le_822]
      omega
    · rw [h_ne_zero_107 Q hQ]
  have exists_weighted_homogeneous_monic_relation : (C - A).finrank_adjoin_le_card_of_galois_labels = 1 := by
    simp [hCs, CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  have exists_square_parameter_configuration := hSt k F A C hAC
  rw [exists_weighted_homogeneous_monic_relation] at exists_square_parameter_configuration
  have := h_le_8086 k F A
  have := h_le_8086 k F C
  have h_le_2234 : galois_double_theta_translate k A ≤ galois_double_theta_translate k C := theta_translate_mono hI hAC
  have hmono := Submodule.finrank_mono h_le_2234
  have hsup : divisor_section_space A ⊔ exists_rational_shift_diagonal k F ≤ divisor_section_space C ⊔ exists_rational_shift_diagonal k F := sup_le_sup_right (divisor_section_space_mono hAC) _
  unfold divisor_degree
  by_cases h_mem_2233 : galois_double_theta_translate k C ≤ galois_double_theta_translate k A
  ·
    have h_loc_2546 : galois_double_theta_translate k C = galois_double_theta_translate k A := le_antisymm h_mem_2233 h_le_2234
    have heC : place_power_family P (-(C P)) ∈ divisor_section_space C := by
      rw [exists_local_divisor_approximation hM hA hC]
      intro Q
      by_cases hQ : Q = P
      · rw [hQ]
        simp only [place_power_family, ↓reduceIte]
        refine Or.inr ?_
        rw [P.valuation_exponent_zpow_1 hM (P.homogeneous_reduction_ne_zero hP), P.rec_101 hP, mul_one]
      · simp only [place_power_family, hQ, ↓reduceIte]
        exact Q.local_contribution_bound_zero _
    have h_loc_3298 : local_coefficient P (C P) (place_power_family P (-(C P))) = 1 := by
      simp only [local_coefficient, place_power_family, ↓reduceIte]
      rw [← zpow_add₀ (P.homogeneous_reduction_ne_zero hP), add_neg_cancel, zpow_zero]
      simpa using P.constant_mem_and_eval hM hA hC hV (1 : k)
    have h_mem_218 : place_power_family P (-(C P)) ∈ place_function_submodule k F := by
      apply Submodule.subset_span
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      rw [Set.mem_singleton_iff]
      by_contra eva_108
      apply hQ
      simp only [place_power_family, eva_108, ↓reduceIte]
      exact Q.local_contribution_bound_zero 0
    set complex_transform_relation := Submodule.comap (place_function_submodule k F).subtype (divisor_section_space A ⊔ exists_rational_shift_diagonal k F) with hSA
    set scalar_extension_condition_1 := Submodule.comap (place_function_submodule k F).subtype (divisor_section_space C ⊔ exists_rational_shift_diagonal k F) with hSC
    have hS : complex_transform_relation ≤ scalar_extension_condition_1 := Submodule.comap_mono hsup
    let e : place_function_submodule k F := ⟨place_power_family P (-(C P)), h_mem_218⟩
    have h_mem_809 : e ∈ scalar_extension_condition_1 := by
      rw [hSC, Submodule.mem_comap]
      exact Submodule.mem_sup_left heC
    have h_loc_171 : e ∉ complex_transform_relation := by
      intro h
      rw [hSA, Submodule.mem_comap, Submodule.mem_sup] at h
      obtain ⟨a, ha, g, hg, h_le_4758⟩ := h
      obtain ⟨f, rfl⟩ := mem_diagonal_iff_1.mp hg
      have h_loc_22054 : place_power_family P (-(C P)) = a + fun _ => f := h_le_4758.symm
      have hfC : (fun _ : Place_1 k F => f) ∈ divisor_section_space C := by
        have h' : (fun _ : Place_1 k F => f) = place_power_family P (-(C P)) - a := by
          rw [h_loc_22054]
          abel
        rw [h']
        exact sub_mem heC (divisor_section_space_mono hAC ha)
      have hfA : (fun _ : Place_1 k F => f) ∈ divisor_section_space A :=
        (mem_translate_iff_constant_section hI hM hA hC).mp (h_mem_2233 ((mem_translate_iff_constant_section hI hM hA hC).mpr hfC))
      have h_mem_1801 : place_power_family P (-(C P)) ∈ divisor_section_space A := by
        rw [h_loc_22054]
        exact add_mem ha hfA
      have h0 := (single_place_divisor_step hM hA hC hP hV h_le_822 h_ne_zero_107 heC).mp h_mem_1801
      rw [h_loc_3298] at h0
      exact one_ne_zero h0
    have hK : scalar_extension_condition_1.map complex_transform_relation.mkQ = k ∙ complex_transform_relation.mkQ e := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        simp only [SetLike.mem_coe, hSC, Submodule.mem_comap, Submodule.mem_sup] at hx
        obtain ⟨a, ha, g, hg, h_le_4758⟩ := hx
        rw [Submodule.mem_span_singleton]
        refine ⟨local_coefficient P (C P) a, (sub_eq_zero.mp ?_).symm⟩
        rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hSA,
          Submodule.mem_comap, Submodule.mem_sup]
        refine ⟨a - local_coefficient P (C P) a • place_power_family P (-(C P)), ?_, g, hg, ?_⟩
        · rw [single_place_divisor_step hM hA hC hP hV h_le_822 h_ne_zero_107 (sub_mem ha (Submodule.smul_mem _ _ heC)),
            section_coefficient_sub_smul hM hA hC hP hV P ha heC, h_loc_3298, mul_one, sub_self]
        · simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, e]
          rw [show (x : Place_1 k F → F) = a + g from h_le_4758.symm]
          abel
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨e, h_mem_809, rfl⟩
    have eva_108 : complex_transform_relation.mkQ e ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact h_loc_171
    have hK1 : Module.finrank k (scalar_extension_condition_1.map complex_transform_relation.mkQ) = 1 := by
      rw [hK]
      exact finrank_span_singleton eva_108
    let eqv := Submodule.quotientQuotientEquivQuotient complex_transform_relation scalar_extension_condition_1 hS
    have : FiniteDimensional k (divisor_section_space_1 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h1 := Submodule.finrank_quotient_add_finrank (scalar_extension_condition_1.map complex_transform_relation.mkQ)
    rw [LinearEquiv.finrank_eq eqv, hK1] at h1
    rw [h_loc_2546]
    change ((Module.finrank k (place_function_submodule k F ⧸ complex_transform_relation) : ℕ) : ℤ) - Module.finrank k (place_function_submodule k F ⧸ scalar_extension_condition_1) = _
    omega
  ·
    obtain ⟨f, hfC, hfA⟩ := SetLike.not_le_iff_exists.mp h_mem_2233
    have hlt : Module.finrank k (galois_double_theta_translate k A) < Module.finrank k (galois_double_theta_translate k C) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h_le_2234 fun h => hfA (h ▸ hfC))
    have hb := (mem_translate_iff_constant_section hI hM hA hC).mp hfC
    have h_loc_5200 : (fun _ : Place_1 k F => f) ∉ divisor_section_space A := fun h => hfA ((mem_translate_iff_constant_section hI hM hA hC).mpr h)
    have h_loc_7993 : local_coefficient P (C P) (fun _ : Place_1 k F => f) ≠ 0 := fun h =>
      h_loc_5200 ((single_place_divisor_step hM hA hC hP hV h_le_822 h_ne_zero_107 hb).mpr h)
    have heq : Submodule.comap (place_function_submodule k F).subtype (divisor_section_space A ⊔ exists_rational_shift_diagonal k F) =
        Submodule.comap (place_function_submodule k F).subtype (divisor_section_space C ⊔ exists_rational_shift_diagonal k F) := by
      refine le_antisymm (Submodule.comap_mono hsup) fun x hx => ?_
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, g, hg, h_le_4758⟩ := hx
      set r := local_coefficient P (C P) a / local_coefficient P (C P) (fun _ : Place_1 k F => f)
      refine ⟨a - r • (fun _ : Place_1 k F => f), ?_, r • (fun _ : Place_1 k F => f) + g, ?_, ?_⟩
      · rw [single_place_divisor_step hM hA hC hP hV h_le_822 h_ne_zero_107 (sub_mem ha (Submodule.smul_mem _ _ hb)),
          section_coefficient_sub_smul hM hA hC hP hV P ha hb, div_mul_cancel₀ _ h_loc_7993, sub_self]
      · exact add_mem (Submodule.smul_mem _ _ (mem_diagonal_iff_1.mpr ⟨f, rfl⟩)) hg
      · rw [← h_le_4758]
        abel
    let eqv := Submodule.quotEquivOfEq _ _ heq
    have : FiniteDimensional k (divisor_section_space_1 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h2 : Module.finrank k (divisor_section_space_1 k A) = Module.finrank k (divisor_section_space_1 k C) := eqv.finrank_eq
    omega

omit [IsCurveFunctionField k F] in
private theorem effective_degree_zero_eq_zero (D : CartierDivisor k F) (h0 : 0 ≤ D) (hd : D.finrank_adjoin_le_card_of_galois_labels = 0) :
    D = 0 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun P _ => h0 P] at hd
  ext P
  by_cases hP : P ∈ D.support
  · exact hd P hP
  · simpa using Finsupp.notMem_support_iff.mp hP

private theorem finite_dimensional_divisor_section_space (h_le_8086 : polynomial_extension_condition_10) (hSt : valued_field_condition) (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52)
    (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hP : polynomial_extension_condition_13) (hV : intermediate_polynomial_condition_4) (n : ℕ) :
    ∀ A B : CartierDivisor k F, A ≤ B → (B - A).finrank_adjoin_le_card_of_galois_labels = n → FiniteDimensional k (divisor_section_space_1 k A) →
      FiniteDimensional k (divisor_section_space_1 k B) ∧ (divisor_degree k A : ℤ) - divisor_degree k B =
        (B - A).finrank_adjoin_le_card_of_galois_labels - ((Module.finrank k (galois_double_theta_translate k B) : ℤ) - Module.finrank k (galois_double_theta_translate k A)) := by
  induction n with
  | zero =>
    intro A B hAB hd hfin
    have hBA : B - A = 0 :=
      effective_degree_zero_eq_zero _ (sub_nonneg.mpr hAB) (by simpa using hd)
    obtain rfl : B = A := sub_eq_zero.mp hBA
    exact ⟨hfin, by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]⟩
  | succ n ih =>
    intro A B hAB hd hfin
    have eva_108 : B - A ≠ 0 := by
      intro h
      rw [h] at hd
      simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels] at hd
      omega
    obtain ⟨P, h_ne_107⟩ : ∃ P, (B - A) P ≠ 0 := by
      by_contra h
      exact eva_108 (Finsupp.ext fun Q => not_not.mp fun hQ => h ⟨Q, hQ⟩)
    have hlt : A P < B P := by
      have h1 := hAB P
      have h2 : B P - A P ≠ 0 := by simpa using h_ne_107
      omega
    set C := A + Finsupp.single P 1 with hCs
    have hCB : C ≤ B := Finsupp.le_def.mpr fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]
        simp [C]
        omega
      · have := hAB Q
        simp [C, Ne.symm hQ, this]
    have exists_weighted_homogeneous_monic_relation : (B - C).finrank_adjoin_le_card_of_galois_labels = n := by
      rw [hCs, sub_add_eq_sub_sub, CartierDivisor.total_degree_aeval_le_of_affine_1, hd]
      simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
    obtain ⟨hfC, h1⟩ := place_increment_dimension_bound h_le_8086 hSt hI hM hA hC hP hV A C P hCs hfin
    obtain ⟨hfB, h2⟩ := ih C B hCB exists_weighted_homogeneous_monic_relation hfC
    refine ⟨hfB, ?_⟩
    rw [hd]
    rw [exists_weighted_homogeneous_monic_relation] at h2
    push_cast
    omega

end FinsuppSubmoduleMap

theorem divisor_valuation_bound_1 : valuation_extension_condition_188 := by
  intro _ h_le_8086 hSt hI hM hA hC _ hP hV k F _ _ _ _ A B hAB hfin
  have hdn : (B - A).finrank_adjoin_le_card_of_galois_labels = ((B - A).finrank_adjoin_le_card_of_galois_labels.toNat : ℤ) := by
    have : 0 ≤ (B - A).finrank_adjoin_le_card_of_galois_labels := by
      unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
      exact Finset.sum_nonneg fun P _ => sub_nonneg.mpr (hAB P)
    omega
  exact FinsuppSubmoduleMap.finite_dimensional_divisor_section_space h_le_8086 hSt hI hM hA hC hP hV _ A B hAB hdn hfin

end w_arith.IntermediateFieldIndependence_2
