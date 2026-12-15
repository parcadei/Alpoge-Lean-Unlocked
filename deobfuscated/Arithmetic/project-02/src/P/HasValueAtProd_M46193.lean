import P.CutOutInWeight_M09808
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.FiniteSupportSpan_1

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

def place_interpolation_space (hL : Bou_101) (G : Finset (Place_1 k F)) : Submodule k F where
  carrier := {f | ∀ P ∈ G, P.finrank_le_sum_local_contributions 0 f}
  add_mem' {a b} ha hb P hP := hL.to_add_valuation_1 k F P 0 a b (ha P hP) (hb P hP)
  zero_mem' _ _ := Or.inl rfl
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def]
    simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hL.field_algebra_condition c) (hf P hP)

theorem pow_le_generated_submodule (hL : Bou_101) {G : Finset (Place_1 k F)} {U : Submodule k F}
    (h : U ≤ place_interpolation_space hL G) : ∀ n : ℕ, U ^ n ≤ place_interpolation_space hL G
  | 0 => by
    rw [pow_zero, Submodule.one_le]
    intro P _
    simpa using P.constant_regular_at_place hL.field_algebra_condition (1 : k)
  | n + 1 => by
    rw [pow_succ, Submodule.mul_le]
    intro a ha b hb P hP
    simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (pow_le_generated_submodule hL h n ha P hP) (h hb P hP)

def place_evaluation_map (hL : Bou_101) {G : Finset (Place_1 k F)} (M : Submodule k F) (hM : M ≤ place_interpolation_space hL G) :
    M →ₗ[k] (↥G → k) where
  toFun f P := P.1.val f.1
  map_add' f g := by
    funext P
    exact P.1.has_value_at_add hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (hM f.2 P.1 P.2) (hM g.2 P.1 P.2)
  map_smul' c f := by
    funext P
    change P.1.val (c • f.1) = c * P.1.val f.1
    rw [Algebra.smul_def, P.1.residue_congr_mul hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31
      (P.1.constant_regular_at_place hL.field_algebra_condition c) (hM f.2 P.1 P.2),
      P.1.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31]

theorem has_value_at_prod (hL : Bou_101) (P : Place_1 k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.finrank_le_sum_local_contributions 0 (f i)) :
    P.val (∏ i ∈ s, f i) = ∏ i ∈ s, P.val (f i) ∧ P.finrank_le_sum_local_contributions 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using P.constant_mem_and_eval hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 (1 : k)
    · simpa using P.constant_regular_at_place hL.field_algebra_condition (1 : k)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.residue_congr_mul hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31 h3 h2, h1]
    exact ⟨rfl, by simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 h3 h2⟩

theorem regular_at_place_of_canonical_coeff_zero (hL : Bou_101) (X : Frame k F) {P : Place_1 k F} (hP : X.K P = 0) {f : F}
    (hf : f ∈ X.R 2 0) : P.finrank_le_sum_local_contributions 0 f := by
  have h := (hL.algebraic_extension_condition_1 k F ((2 : ℤ) • X.K + 0) f).mp hf P
  simpa [hP] using h

def place_sum_divisor (S : Finset (Place_1 k F)) : CartierDivisor k F := ∑ P ∈ S, Finsupp.single P 1

omit [IsCurveFunctionField k F] in
open Classical in
theorem place_indicator_apply (S : Finset (Place_1 k F)) (P : Place_1 k F) :
    place_sum_divisor S P = if P ∈ S then 1 else 0 := by
  unfold place_sum_divisor
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem degree_place_indicator_eq_card (S : Finset (Place_1 k F)) : (place_sum_divisor S).finrank_adjoin_le_card_of_galois_labels = S.card := by
  classical
  unfold place_sum_divisor
  induction S using Finset.induction_on with
  | empty => simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  | insert a s ha ih =>
    have h1 : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single a (1 : ℤ) : CartierDivisor k F) = 1 := by
      unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
      exact Finsupp.sum_single_index rfl
    rw [Finset.sum_insert ha, CartierDivisor.support_partial_degree_add, ih, h1, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem mem_double_canonical_sub_iff (hL : Bou_101) (X : Frame k F) {S : Finset (Place_1 k F)}
    (hK : ∀ P ∈ S, X.K P = 0) (f : F) :
    f ∈ galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor S) ↔ f ∈ X.R 2 0 ∧ ∀ P ∈ S, P.val f = 0 := by
  have hR : f ∈ X.R 2 0 ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-((2 : ℤ) * X.K P)) f := by
    rw [show X.R 2 0 = galois_double_theta_translate k ((2 : ℤ) • X.K + 0) from rfl, hL.algebraic_extension_condition_1 k F]
    simp
  rw [hR, hL.algebraic_extension_condition_1 k F]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    place_indicator_apply]
  constructor
  · intro h
    refine ⟨fun P => P.place_order_antitone ?_ (h P), fun P hP => ?_⟩
    · split_ifs <;> omega
    · have h1 := h P
      simp only [hP, ↓reduceIte, hK P hP] at h1
      apply P.transfer_of_surjective_reindexing hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 hL.field_algebra_condition hL.field_extension_condition_31
      rw [map_zero, sub_zero]
      exact P.place_order_antitone (by norm_num) h1
  · rintro ⟨h, h0⟩ P
    by_cases hP : P ∈ S
    · have h2 := h P
      rw [hK P hP] at h2
      have h1 := P.sub_residue_mem_next hL.field_extension_condition_31 (P.place_order_antitone (by norm_num) h2)
      rw [h0 P hP, map_zero, sub_zero] at h1
      simp only [hP, ↓reduceIte, hK P hP]
      exact P.place_order_antitone (by norm_num) h1
    · simpa [hP] using h P

theorem marked_dimension_formula (hL : Bou_101) (X : Frame k F) (S : Finset (Place_1 k F))
    (hS : S.card + 2 < 2 * prime_matrix_condition_of_siegel_geometry k F) :
    (finrank k (galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor S)) : ℤ) = 3 * prime_matrix_condition_of_siegel_geometry k F - 3 - S.card := by
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • X.K - place_sum_divisor S).finrank_adjoin_le_card_of_galois_labels = 2 * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) - S.card := by
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.integral_relation_over_fraction_field, hL.algebraic_extension_condition_2 k F X, degree_place_indicator_eq_card]
  rw [hL.field_algebra_condition_16 k F _ (by rw [exists_weighted_homogeneous_monic_relation]; omega), exists_weighted_homogeneous_monic_relation]
  ring

open Classical in
theorem bounded_interpolation_on_disjoint_sets (hL : Bou_101) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (hU : U ≤ X.R 2 0) (hc : 3 * prime_matrix_condition_of_siegel_geometry k F ≤ finrank k U + c + 3)
    (B G : Finset (Place_1 k F)) (h_lt_646 : Disjoint B G) (hK : ∀ P ∈ B ∪ G, X.K P = 0)
    (hsize : B.card + G.card + 2 < 2 * prime_matrix_condition_of_siegel_geometry k F) :
    ∃ Y : Submodule k (↥G → k), G.card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ u ∈ U, (∀ P ∈ B, P.val u = 0) ∧ ∀ P : ↥G, y P = P.1.val u := by
  have h_le_6544 : ∀ P ∈ B, X.K P = 0 := fun P hP => hK P (Finset.mem_union_left G hP)
  have hKG : ∀ P ∈ G, X.K P = 0 := fun P hP => hK P (Finset.mem_union_right B hP)
  have hR : X.R 2 0 = galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor ∅) := by
    simp [Frame.R, place_sum_divisor]
  have : FiniteDimensional k (X.R 2 0) := hL.field_algebra_condition_18 k F _
  have : FiniteDimensional k (galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor B)) := hL.field_algebra_condition_18 k F _
  have : FiniteDimensional k (galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor (B ∪ G))) := hL.field_algebra_condition_18 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have h_loc_14727 : galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor B) ≤ X.R 2 0 :=
    fun f hf => ((mem_double_canonical_sub_iff hL X h_le_6544 f).mp hf).1
  have h_loc_10467 : U ⊓ galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor B) ≤ place_interpolation_space hL G :=
    fun f hf P hP => regular_at_place_of_canonical_coeff_zero hL X (hKG P hP) (hU (Submodule.mem_inf.mp hf).1)
  let φ := place_evaluation_map hL _ h_loc_10467
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · have exists_det_difference_representation : ∀ v : LinearMap.ker φ, (v.1.1 : F) ∈ galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor (B ∪ G)) := by
      intro v
      have hv1 := (mem_double_canonical_sub_iff hL X h_le_6544 v.1.1).mp (Submodule.mem_inf.mp v.1.2).2
      refine (mem_double_canonical_sub_iff hL X hK v.1.1).mpr ⟨hv1.1, fun P hP => ?_⟩
      rcases Finset.mem_union.mp hP with h_loc_24806 | hPG
      · exact hv1.2 P h_loc_24806
      · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨P, hPG⟩
    let ψ : LinearMap.ker φ →ₗ[k] galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor (B ∪ G)) :=
      LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.ker φ).subtype) exists_det_difference_representation
    have hψ : Function.Injective ψ := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    have e1 := LinearMap.finrank_range_add_finrank_ker φ
    have e2 := LinearMap.finrank_le_finrank_of_injective hψ
    have spe_100 := Submodule.finrank_sup_add_finrank_inf_eq U (galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor B))
    have finite_prime_condition_of_max_valuation_diff : finrank k ↥(U ⊔ galois_double_theta_translate k ((2 : ℤ) • X.K - place_sum_divisor B)) ≤ finrank k (X.R 2 0) :=
      Submodule.finrank_mono (sup_le hU h_loc_14727)
    have pair_eq_code_of_equality := marked_dimension_formula hL X ∅ (by simp; omega)
    have f1 := marked_dimension_formula hL X B (by omega)
    have f2 := marked_dimension_formula hL X (B ∪ G) (by rw [Finset.card_union_of_disjoint h_lt_646]; omega)
    rw [← hR] at pair_eq_code_of_equality
    rw [Finset.card_union_of_disjoint h_lt_646] at f2
    simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero] at pair_eq_code_of_equality
    omega
  · intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨v.1, (Submodule.mem_inf.mp v.2).1,
      ((mem_double_canonical_sub_iff hL X h_le_6544 v.1).mp (Submodule.mem_inf.mp v.2).2).2, fun P => rfl⟩

open Classical in
theorem card_filter_subtype_eq {α : Type} (s : Finset α) (p : α → Prop) :
    (Finset.univ.filter fun x : ↥s => p x.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]

end w_arith.IntermediateFieldIndependence_2.Pair.FiniteSupportSpan_1
