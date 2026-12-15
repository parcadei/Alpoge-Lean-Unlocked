module
public import P.WeightedFiltrationOfAbsoluteValue_M16056
public import P.LogAbsoluteValueDiv_M77151

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset
open Corollaries_1.Curves_1.NumberFieldPlace_2

def extension_degree_bound_of_functions (valuation_intertwining_error_le I : ℕ) : ℝ := 100 * (1 + I * 2 ^ I) * (valuation_intertwining_error_le + 1)

set_option maxHeartbeats 4000000 in
open Classical w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1 w_arith.tower_pairing_criterion.finite_feature_condition in
theorem reduced_period_matrix_log_bound (hpf : polynomial_extension_conclusion) (h_le_5527 : finite_place_log_sum_nat_inv) (h_loc_12721 : log_norm_condition)
    (h_le_7000 : ultrametric_norm_condition) (h_arg_2278 : ultrametric_log_bound) (exists_adic_ultraproduct_field : nonarchimedean_weighted_minor_bound) (h_arg_8064 : intermediate_field_degree_bound)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {M : Type} [Fintype M]
    [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100) (k : ℕ)
    (ho : o ∉ Set.range j) (z : FieldValuedPoint P.L F) (S Sc h_loc_17745 : Finset F) (Ξ h_arg_3910 h_arg_1553 : M → Finset P.L) (h_arg_5302 h_loc_11587 : Finset K)
    (c : 𝓑.sta_100 → F) (h : M → P.L) (m : 𝓑.sta_100 → ℕ) (e : 𝓑.sta_100 → 𝓑.sta_100 → ℕ) (r N : ℕ) (E Hc : ℝ)
    (hconst : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c)
    (hc : ∀ i, ∀ u ∈ h_arg_1553 i, u ∈ Ξ i ∧ u ∈ h_arg_3910 i)
    (wed_100 : ∀ i, ∀ f ∈ h_arg_5302, P.x (.inr i) f ∈ Ξ i ∧ P.x (.inr i) f ∈ h_arg_3910 i)
    (h0 : ∀ i, ∀ f ∈ h_loc_11587, P.x (.inr i) f ∈ Ξ i)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_arg_3910 i)
    (log_height_rat_cast_le_1 : ∀ i ∉ insert o (Set.range j), tangent_minor_cross_identity P j o a₀ a₁ i ∈ Ξ i)
    (extended_function_family : ∀ i, ∀ u ∈ Ξ i ∪ h_arg_3910 i, z.val u ≠ 0 ∧ z.val (P.pd (.inr i) u) ≠ 0)
    (weierstrass_root_parameters : ∀ i a, exi_110 P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A)
    (hdc : ∀ a b, complex_matrix_coefficient P j a b ∈ z.A)
    (h_loc_17015 : ∀ a, ∀ i ∉ Set.range j, z.val (dual_number_eval_1 P j a i) ≠ 0)
    (hh : ∀ i, z.val (h i) ≠ 0)
    (exists_bounded_automorphy_factor_1 : ∀ i ∉ insert o (Set.range j), z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ≠ 0)
    (h_le_1069 : ∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.sta_100 * m a) (hr : 0 < r) (hN : 0 < N)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (h_le_7064 : (N : F) ∈ S)
    (h_arg_37 : h_arg_5302.Nonempty) (h_subset_48 : Sc ⊆ S) (h_arg_5929 : ∀ s ∈ Sc ∪ h_loc_17745, ht s ≤ Hc) (h_loc_1738 : 0 ≤ Hc)
    (hcov : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ h_arg_5302, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (exi_110 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (exi_110 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (exi_110 P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3)
    (h_loc_19563 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) →
      (∀ i, 0 < μ i) →
      (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ Sc, w s ≤ ν) → (∀ s ∈ h_loc_17745, w s ≤ ν) → (∀ i, ∀ u ∈ h_arg_1553 i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤
          max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
        ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
          w (c a * z.val (dual_number_eval_1 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
            ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
      (IsNonarchimedean w → (∀ s ∈ Sc, w s ≤ 1) → w (N : F) = 1 →
        (∀ i a, w (z.val (exi_110 P (.inr i) a)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (complex_matrix_coefficient P j a b) ^ m a) ≤
          ∏ b', μ (j b') ^ e a b'))
    (hE : 0 ≤ E)
    (hsF : projective_point_field_condition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E)
    (hsB : projective_point_field_condition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_arg_3910 E) :
    (∀ i, projective_point_field_condition (fun _ : Unit => P.pd (.inr i)) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩)
      (fun _ => h_loc_11587.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
        (E + Fintype.card M * ((Sc.card + h_loc_17745.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
    ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      (∀ a, ht (z.val (tangent_minor_cross_identity P j o a₀ a i)) ≤ extension_degree_bound_of_functions (Fintype.card M) (Fintype.card 𝓑.sta_100) *
        (E + ((Sc.card + h_loc_17745.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
      ht (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')) ≤
        extension_degree_bound_of_functions (Fintype.card M) (Fintype.card 𝓑.sta_100) * (E + ((Sc.card + h_loc_17745.card) * Hc / (k + 1) + 2 * Real.log N)) := by
  classical
  open w_arith.tower_pairing_criterion.finite_feature_condition.NumberFieldAbsoluteValue_1 w_arith.tower_pairing_criterion.finite_feature_condition.FiniteTypeFinset
    w_arith.tower_pairing_criterion.finite_feature_condition.FiniteMatrixSums_4 in
  set S' : Finset P.L := S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩ with hS'
  have h_loc_10001 : ∀ {u : P.L}, z.val u ≠ 0 → u ∈ z.A := fun {u} hu => by
    by_contra hA; exact hu (val_eq_zero_of_not_mem z hA)
  have h_loc_21885 : ∀ {u : P.L}, z.val u ≠ 0 → u⁻¹ ∈ z.A := fun {u} hu => hinv u (h_loc_10001 hu) hu
  have hnez : ∀ {u : P.L}, z.val u ≠ 0 → u ≠ 0 := fun {u} hu h0 => hu (by rw [h0, place_val_zero])
  have h_loc_75 : ∀ w : FinitePlace F, (∀ c' ∈ S', w (z.val c') = 1) ↔ ∀ s ∈ S, w s = 1 := by
    intro w
    constructor
    · intro hw s hs
      have := hw _ (Finset.mem_map_of_mem _ hs)
      rwa [Function.Embedding.coeFn_mk, (hconst s).2] at this
    · intro hw c' hc'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hc'
      rw [Function.Embedding.coeFn_mk, (hconst s).2]
      exact hw s hs
  have hfA : ∀ i, ∀ u ∈ Ξ i ∪ h_arg_3910 i, (u ∈ z.A ∧ u⁻¹ ∈ z.A) ∧ (P.pd (.inr i) u ∈ z.A ∧ (P.pd (.inr i) u)⁻¹ ∈ z.A) :=
    fun i u hu => ⟨⟨h_loc_10001 (extended_function_family i u hu).1, h_loc_21885 (extended_function_family i u hu).1⟩,
      ⟨h_loc_10001 (extended_function_family i u hu).2, h_loc_21885 (extended_function_family i u hu).2⟩⟩
  have h_mem_2429 : ∀ i, ∀ u ∈ Ξ i ∪ h_arg_3910 i,
      z.val (P.pd (.inr i) u / u) = z.val (P.pd (.inr i) u) / z.val u := fun i u hu =>
    val_aeval_div z (hfA i u hu).2.1 (hfA i u hu).1.1 (hfA i u hu).1.2
  have house_zero_2 : ∀ i, ∀ u ∈ Ξ i ∪ h_arg_3910 i, z.val (P.pd (.inr i) u / u) ≠ 0 := fun i u hu => by
    rw [h_mem_2429 i u hu]; exact div_ne_zero (extended_function_family i u hu).2 (extended_function_family i u hu).1
  have hxv : ∀ i, ∀ u ∈ h_arg_5302, P.x (.inr i) u ∈ Ξ i ∧ P.x (.inr i) u ∈ h_arg_3910 i := wed_100
  have h_loc_20347 : ∀ i (w : FinitePlace F), (∀ c' ∈ S', w (z.val c') = 1) → ∃ u ∈ h_arg_5302,
      w (z.val (P.x (.inr i) u)) = 1 ∧ (∀ a, w (z.val (exi_110 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u)))) ∧
      ∀ a b, w (z.val (exi_110 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (exi_110 P (.inr i) b)) ≤
          w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := fun i w hw => by
    obtain ⟨u, hu, h1, h2⟩ := hcov i w ((h_loc_75 w).1 hw)
    obtain ⟨a₂⟩ : Nonempty 𝓑.sta_100 := ⟨a₀⟩
    exact ⟨u, hu, h1, fun a => (h2 a a₂).1, fun a b => (h2 a b).2⟩
  obtain ⟨u₀, h_mem_1062⟩ := h_arg_37
  obtain ⟨h_arg_8326, h_arg_1291, h_loc_4903, h_loc_18006, h_arg_11379, h_arg_3456, h_arg_1135, -, hEF⟩ := h_arg_8064 F P.L F M (P.pd ∘ Sum.inr) z S' Ξ E
    (fun i => ⟨_, (hxv i u₀ h_mem_1062).1⟩) (fun i u hu => house_zero_2 i u (Finset.mem_union_left _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_loc_20347 i w hw
      exact ⟨_, (hxv i u hu).1, h1⟩) hsF
  obtain ⟨μB, h_arg_6137, hμB, h_arg_4645, h_arg_1400, h_arg_7047, h_arg_5394, -, h_loc_9518⟩ := h_arg_8064 F P.L F M (P.pd ∘ Sum.inr) z S' h_arg_3910 E
    (fun i => ⟨_, (hxv i u₀ h_mem_1062).2⟩) (fun i u hu => house_zero_2 i u (Finset.mem_union_right _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_loc_20347 i w hw
      exact ⟨_, (hxv i u hu).2, h1⟩) hsB
  set X : Finset F := (Finset.univ.biUnion fun i : M =>
      ((Ξ i ∪ h_arg_3910 i).image fun u => z.val (P.pd (.inr i) u / u)) ∪
      ({z.val (h i), z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i)} ∪
      ((Finset.univ.image fun a => z.val (dual_number_eval_1 P j a i)) ∪
      (Finset.univ.image fun a => z.val (tangent_minor_cross_identity P j o a₀ a i))))) ∪
      ((Sc ∪ h_loc_17745) ∪ insert (N : F) (Finset.univ.image c)) with h_loc_21112
  have h_loc_24861 : ∀ i, ∀ u ∈ Ξ i ∪ h_arg_3910 i, z.val (P.pd (.inr i) u / u) ∈ X := fun i u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩)
  have h_le_8709 : ∀ i (y : F), (y = z.val (h i) ∨ y = z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ∨
      (∃ a, y = z.val (dual_number_eval_1 P j a i)) ∨ ∃ a, y = z.val (tangent_minor_cross_identity P j o a₀ a i)) → y ∈ X := by
    intro i y hy
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    rcases hy with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hXs : ∀ s ∈ Sc ∪ h_loc_17745, s ∈ X := fun s hs => Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have h_le_5481 : (N : F) ∈ X := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have h_loc_8274 : ∀ a, c a ∈ X := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  obtain ⟨T, h_le_169, hTν⟩ := exists_common_finite_support_2 hpf X (Sum.elim h_arg_1291 h_arg_6137)
    (fun s => by cases s with | inl i => exact h_arg_11379 i | inr i => exact h_arg_1400 i)
  have h_lt_1271 : ∀ y ∈ X, ∀ w : FinitePlace F, Real.log (w y) ≠ 0 → w ∈ T := fun y hy w hw => by
    by_cases h0 : y = 0
    · rw [h0, map_zero, Real.log_zero] at hw; exact absurd rfl hw
    · exact h_le_169 y hy h0 w hw
  have h_ne_zero_933 : ∀ y ∈ X, y ≠ 0 → ∑ p : Place_1 T, p.weighted_norm_mul_le * Real.log (p.place_absolute_value y) = 0 :=
    fun y hy h0 => weighted_log_product_formula hpf T h0 (h_lt_1271 y hy)
  set mF : M → Place_1 T → ℝ := fun i => Sum.elim (h_arg_8326 i) (fun w => h_arg_1291 i w.1)
  set mul_pair_indexed_matrix_apply : M → Place_1 T → ℝ := fun i => Sum.elim (μB i) (fun w => h_arg_6137 i w.1)
  have definable_is_homogeneous : ∀ i p, 0 < mF i p := fun i p => by
    cases p with
    | inl v => exact h_loc_4903 i v
    | inr w => exact h_loc_18006 i w.1
  have h_le_1496 : ∀ i p, 0 < mul_pair_indexed_matrix_apply i p := fun i p => by
    cases p with
    | inl v => exact hμB i v
    | inr w => exact h_arg_4645 i w.1
  set lF : M → Place_1 T → ℝ := fun i p => Real.log (mF i p)
  set h_le_5680 : M → Place_1 T → ℝ := fun i p => Real.log (mul_pair_indexed_matrix_apply i p)
  set lam : M → Place_1 T → ℝ := fun i p => max (lF i p) (h_le_5680 i p)
  set exists_monic_annihilator : M → Place_1 T → ℝ := fun i p => min (lF i p) (h_le_5680 i p)
  set h_loc_13148 : Place_1 T → ℝ := fun p => ∑ s ∈ Sc ∪ h_loc_17745, max 0 (Real.log (p.place_absolute_value s)) with h_arg_10533
  set height_degree_bound_3 : Place_1 T → ℝ := fun p => Real.log (max 1 (p.place_absolute_value (N : F)) * max 1 (p.place_absolute_value (N : F)⁻¹))
    with hrN
  have h_le_4442 : ∀ p, 0 ≤ h_loc_13148 p := fun p => Finset.sum_nonneg fun g _ => le_max_left _ _
  have h_le_4246 : ∀ p, 0 ≤ height_degree_bound_3 p := fun p =>
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have h_loc_24643 : ∀ p : Place_1 T, ∀ s ∈ Sc ∪ h_loc_17745, p.place_absolute_value s ≤ Real.exp (h_loc_13148 p) := fun p s hs => by
    by_cases h0 : s = 0
    · rw [h0, map_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < p.place_absolute_value s := (AbsoluteValue.pos_iff p.place_absolute_value).2 h0
      calc p.place_absolute_value s = Real.exp (Real.log (p.place_absolute_value s)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (h_loc_13148 p) := Real.exp_le_exp.2 ((le_max_right 0 _).trans
            (Finset.single_le_sum (f := fun s => max 0 (Real.log (p.place_absolute_value s)))
              (fun s _ => le_max_left _ _) hs))
  have h_loc_14326 : ∀ p, 1 ≤ Real.exp (h_loc_13148 p) := fun p => Real.one_le_exp (h_le_4442 p)
  have h_loc_13561 : ∀ i p, Real.log (min (mF i p) (mul_pair_indexed_matrix_apply i p)) = exists_monic_annihilator i p := fun i p =>
    log_min_eq_min_log (definable_is_homogeneous i p) (h_le_1496 i p)
  have h_loc_11102 : ∀ i p, Real.log (max (mF i p) (mul_pair_indexed_matrix_apply i p)) = lam i p := fun i p =>
    log_max_eq_max_log (definable_is_homogeneous i p) (h_le_1496 i p)
  have h_loc_17098 : ∀ p : Place_1 T, ∀ i, ∀ u ∈ Ξ i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.place_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ mF i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_arg_3456 i v u hu
    | inr w => exact h_arg_1135 i w.1 u hu (hadm w rfl)
  have h_loc_7474 : ∀ p : Place_1 T, ∀ i, ∀ u ∈ h_arg_3910 i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.place_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ mul_pair_indexed_matrix_apply i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_arg_7047 i v u hu
    | inr w => exact h_arg_5394 i w.1 u hu (hadm w rfl)
  set reduction_of_canonical_height_hypotheses : Place_1 T → Prop := fun p => ∀ w : T, p = .inr w → ¬ ∀ c' ∈ S', w.1 (z.val c') = 1
  have hcases : ∀ p : Place_1 T, reduction_of_canonical_height_hypotheses p ∨ ∃ w : T, p = .inr w ∧ ∀ c' ∈ S', w.1 (z.val c') = 1 := fun p => by
    cases p with
    | inl v => exact Or.inl fun w h => absurd h Sum.inl_ne_inr
    | inr w =>
      by_cases hw : ∀ c' ∈ S', w.1 (z.val c') = 1
      · exact Or.inr ⟨w, rfl, hw⟩
      · exact Or.inl fun w' h => by cases Sum.inr_injective h; exact hw
  have h_le_6313 : ∀ p, reduction_of_canonical_height_hypotheses p → ∀ i, ∀ u ∈ Ξ i, p.place_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ mF i p :=
    fun p hb i u hu => h_loc_17098 p i u hu fun w hp hg => absurd hg (hb w hp)
  have h_le_8666 : ∀ p, reduction_of_canonical_height_hypotheses p → ∀ i, ∀ u ∈ h_arg_3910 i, p.place_absolute_value (z.val (P.pd (.inr i) u / u)) ≤ mul_pair_indexed_matrix_apply i p :=
    fun p hb i u hu => h_loc_7474 p i u hu fun w hp hg => absurd hg (hb w hp)
  have hlo_168 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ i,
      (∀ a, w.1 (z.val (exi_110 P (.inr i) a)) ≤ min (mF i (.inr w)) (mul_pair_indexed_matrix_apply i (.inr w))) ∧
      ∀ a b, w.1 (z.val (exi_110 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (exi_110 P (.inr i) b)) ≤
          min (mF i (.inr w)) (mul_pair_indexed_matrix_apply i (.inr w)) ^ 3 := by
    intro w hw i
    obtain ⟨u, hu, h1, hs, hW⟩ := h_loc_20347 i w.1 hw
    have hxu := hxv i u hu
    have heq : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) =
        w.1 (z.val (P.x (.inr i) (𝓑.D u))) := by
      rw [h_mem_2429 i _ (Finset.mem_union_left _ hxu.1), pd_eval_inr, map_div₀, h1, div_one]
    have hadm : ∀ w' : T, (Sum.inr w : Place_1 T) = .inr w' → (∀ c' ∈ S', w'.1 (z.val c') = 1) →
        w'.1 (z.val (P.x (.inr i) u)) = 1 := fun w' hw' _ => by
      cases Sum.inr_injective hw'; exact h1
    have hF : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mF i (.inr w) :=
      h_loc_17098 (.inr w) i _ hxu.1 hadm
    have hB : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mul_pair_indexed_matrix_apply i (.inr w) :=
      h_loc_7474 (.inr w) i _ hxu.2 hadm
    rw [heq] at hF hB
    have hm := le_min hF hB
    exact ⟨fun a => (hs a).trans hm, fun a b => (hW a b).trans (pow_le_pow_left₀ (by positivity) hm 3)⟩
  have h_loc_24317 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ s ∈ Sc, w.1 s ≤ 1 := fun w hw s hs =>
    ((h_loc_75 w.1).1 hw s (h_subset_48 hs)).le
  have hN1 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → w.1 (N : F) = 1 := fun w hw =>
    (h_loc_75 w.1).1 hw _ h_le_7064
  have h_mem_1609 : ∀ w : T, IsNonarchimedean (Place_1.place_absolute_value (Sum.inr w : Place_1 T)) := fun w x y =>
    FinitePlace.add_le w.1 x y
  have h_loc_5752 : ∀ p : Place_1 T, IsNonarchimedean p.place_absolute_value ∨ ∀ n : ℕ, (n : ℝ) ≤ p.place_absolute_value n := fun p => by
    cases p with
    | inl v =>
      right
      intro n
      show (n : ℝ) ≤ v (n : F)
      rw [infinite_place_nat_cast_8]
    | inr w => exact Or.inl (h_mem_1609 w)
  set η : ℝ := 1 / (k + 1) with hη
  have hlt_103 : 0 ≤ η := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have joint_observable_filtration : ∀ i p, Real.log (p.place_absolute_value (z.val (h i))) ≤ r * exists_monic_annihilator i p + η * r * h_loc_13148 p + height_degree_bound_3 p := by
    intro i p
    have hμ : ∀ i, 0 < min (mF i p) (mul_pair_indexed_matrix_apply i p) := fun i => lt_min (definable_is_homogeneous i p) (h_le_1496 i p)
    have hpos : 0 < p.place_absolute_value (z.val (h i)) := (AbsoluteValue.pos_iff _).2 (hh i)
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have noe_100 := ((h_loc_19563 p.place_absolute_value _ (h_loc_5752 p) hμ).1 (Real.exp (h_loc_13148 p)) (h_loc_14326 p)
        (fun s hs => h_loc_24643 p s (Finset.mem_union_left _ hs)) (fun s hs => h_loc_24643 p s (Finset.mem_union_right _ hs))
        (fun i u hu => le_min (h_le_6313 p hb i u (hc i u hu).1) (h_le_8666 p hb i u (hc i u hu).2))).1 i
      beta_reduce at noe_100
      have hLp : 0 < max 1 (p.place_absolute_value (N : F)) * max 1 (p.place_absolute_value (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hl := Real.log_le_log hpos noe_100
      rw [Real.log_mul (mul_pos hLp (pow_pos (hμ i) r)).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_mul hLp.ne' (pow_pos (hμ i) r).ne', Real.log_pow, Real.log_rpow (Real.exp_pos _), Real.log_exp,
        h_loc_13561] at hl
      have h_loc_13315 : height_degree_bound_3 p = Real.log (max 1 (p.place_absolute_value (N : F)) * max 1 (p.place_absolute_value (N : F)⁻¹)) := rfl
      have : (r : ℝ) / (k + 1) * h_loc_13148 p = η * r * h_loc_13148 p := by rw [hη]; ring
      linarith
    · have hgd := ((h_loc_19563 _ _ (h_loc_5752 _) hμ).2 (h_mem_1609 w) (h_loc_24317 w hw) (hN1 w hw)
        (fun i a => (hlo_168 w hw i).1 a)).1 i
      have hl := Real.log_le_log hpos hgd
      rw [Real.log_pow, h_loc_13561] at hl
      have h1 : 0 ≤ η * r * h_loc_13148 (.inr w) := by have := h_le_4442 (.inr w); positivity
      have := h_le_4246 (.inr w)
      linarith
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_loc_1546 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_14103 : ∀ v : InfinitePlace F, height_degree_bound_3 (.inl v) = Real.log N := fun v => by
    show Real.log (max 1 (v (N : F)) * max 1 (v (N : F)⁻¹)) = _
    rw [map_inv₀, infinite_place_nat_cast_8, max_eq_right h_loc_1546, max_eq_left (inv_le_one_of_one_le₀ h_loc_1546), mul_one]
  have h_loc_13209 : ∀ w : T, height_degree_bound_3 (.inr w) = Real.log (max 1 (w.1 (N : F)⁻¹)) := fun w => by
    show Real.log (max 1 (w.1 (N : F)) * max 1 (w.1 (N : F)⁻¹)) = _
    rw [max_eq_left (finite_place_nat_cast_le_one_8 w.1 N), one_mul]
  have hsupp : ∀ w : FinitePlace F, Real.log (max 1 (w (N : F)⁻¹)) ≠ 0 → w ∈ T := fun w hw => by
    by_contra h_mem_1890
    have h0 : Real.log (w (N : F)) = 0 := by
      by_contra h; exact h_mem_1890 (h_lt_1271 _ h_le_5481 w h)
    have h_loc_25007 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : w (N : F) = 1 := Real.eq_one_of_pos_of_log_eq_zero ((AbsoluteValue.pos_iff _).2 h_loc_25007) h0
    apply hw
    rw [map_inv₀, h1, inv_one, max_self, Real.log_one]
  have h_loc_15259 : ∑ p : Place_1 T, p.weighted_norm_mul_le * height_degree_bound_3 p = 2 * Real.log N := by
    have h1 : ∑ p : Place_1 T, p.weighted_norm_mul_le * height_degree_bound_3 p = ∑ p : Place_1 T, p.weighted_norm_mul_le *
        Sum.elim (fun _ => Real.log N) (fun w : T => Real.log (max 1 (w.1 (N : F)⁻¹))) p :=
      Finset.sum_congr rfl fun p _ => by
        cases p with
        | inl v => rw [h_loc_14103 v]; rfl
        | inr w => rw [h_loc_13209 w]; rfl
    have h2 := weighted_sum_places_eq T (fun _ => Real.log N) (fun w => Real.log (max 1 (w (N : F)⁻¹))) hsupp
    rw [h1]
    refine h2.trans ?_
    rw [(h_le_5527 F N hN).2, ← Finset.sum_mul,
      show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    field_simp
    ring
  set V : ℝ := ∑ p : Place_1 T, p.weighted_norm_mul_le * h_loc_13148 p with hV
  set ρ : ℝ := 2 * Real.log N with h_loc_19799
  have h_lt_505 : 0 ≤ ρ := by have := Real.log_natCast_nonneg N; positivity
  have hwt : ∀ p : Place_1 T, 0 ≤ p.weighted_norm_mul_le := fun p => p.weight_nonneg_of_depth_bound
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (h_le_4442 p)
  have h_loc_13353 : V ≤ (Sc.card + h_loc_17745.card) * Hc := by
    have h_loc_21031 : V = ∑ s ∈ Sc ∪ h_loc_17745, ht s := by
      rw [hV]
      simp only [h_arg_10533, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [height_eq_weighted_place_sum T s (h_lt_1271 s (hXs s hs))]
    rw [h_loc_21031]
    calc ∑ s ∈ Sc ∪ h_loc_17745, ht s ≤ ∑ _s ∈ Sc ∪ h_loc_17745, Hc := Finset.sum_le_sum fun s hs => h_arg_5929 s hs
      _ = (Sc ∪ h_loc_17745).card * Hc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Sc.card + h_loc_17745.card) * Hc := by
        gcongr
        exact_mod_cast Finset.card_union_le Sc h_loc_17745
  set lo : ℝ := η * V + ρ / r with hlo
  have hle_130 : 0 ≤ lo := by positivity
  have stable_subspace_of_commuting_span : ∀ i, -lo ≤ ∑ p : Place_1 T, p.weighted_norm_mul_le * min (lF i p) (h_le_5680 i p) := fun i => by
    have log_height_linear_family : z.val (h i) ∈ X := h_le_8709 i _ (Or.inl rfl)
    have := h_arg_2278 (Place_1 T) Place_1.weighted_norm_mul_le (fun p => Real.log (p.place_absolute_value (z.val (h i)))) (exists_monic_annihilator i) h_loc_13148 height_degree_bound_3 r η hr'
      hwt (h_ne_zero_933 _ log_height_linear_family (hh i)) (joint_observable_filtration i)
    rw [h_loc_15259] at this
    rw [hlo]
    linarith
  have h_loc_8241 : ∀ i, ∑ p : Place_1 T, p.weighted_norm_mul_le * lF i p =
      (∑ v, v.mult * Real.log (h_arg_8326 i v) + ∑ᶠ w, Real.log (h_arg_1291 i w)) / finrank ℚ F := fun i => by
    rw [← weighted_sum_places_eq T (fun v => Real.log (h_arg_8326 i v)) (fun w => Real.log (h_arg_1291 i w))
      (fun w hw => hTν (.inl i) w (fun h1 : h_arg_1291 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have h_loc_21470 : ∀ i, ∑ p : Place_1 T, p.weighted_norm_mul_le * h_le_5680 i p =
      (∑ v, v.mult * Real.log (μB i v) + ∑ᶠ w, Real.log (h_arg_6137 i w)) / finrank ℚ F := fun i => by
    rw [← weighted_sum_places_eq T (fun v => Real.log (μB i v)) (fun w => Real.log (h_arg_6137 i w))
      (fun w hw => hTν (.inr i) w (fun h1 : h_arg_6137 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hFE : ∑ i, ∑ p : Place_1 T, p.weighted_norm_mul_le * lF i p ≤ E := by simp only [h_loc_8241]; exact hEF
  have h_loc_14001 : ∑ i, ∑ p : Place_1 T, p.weighted_norm_mul_le * h_le_5680 i p ≤ E := by simp only [h_loc_21470]; exact h_loc_9518
  have h_mem_1510 := fun i => weighted_min_sum_lower_bound Place_1.weighted_norm_mul_le hwt lF h_le_5680 hle_130 hFE h_loc_14001 stable_subspace_of_commuting_span i
  set U : ℝ := 2 * E + (2 * Fintype.card M + 1) * lo with hU
  have h_loc_10578 : 0 ≤ U := by positivity
  have h_loc_21999 : ∀ i, ∑ p : Place_1 T, p.weighted_norm_mul_le * lam i p ≤ U := fun i => (h_mem_1510 i).2
  have : Nonempty 𝓑.sta_100 := ⟨a₀⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (h_le_1069 a).1
  have h_mem_401 : ∀ a, ∀ i ∉ Set.range j, dual_number_eval_1 P j a i ∈ z.A ∧ (dual_number_eval_1 P j a i)⁻¹ ∈ z.A :=
    fun a i hi => ⟨h_loc_10001 (h_loc_17015 a i hi), h_loc_21885 (h_loc_17015 a i hi)⟩
  have hlo_100 : ∀ i, ∀ u ∈ Ξ i ∪ h_arg_3910 i, P.pd (.inr i) u / u ∈ z.A := fun i u hu => by
    rw [div_eq_mul_inv]; exact z.A.mul_mem (hfA i u hu).2.1 (hfA i u hu).1.2
  have h_loc_23587 : ∀ i p, Real.exp (lam i p) = max (mF i p) (mul_pair_indexed_matrix_apply i p) := fun i p => by
    rw [← h_loc_11102, Real.exp_log (lt_max_of_lt_left (definable_is_homogeneous i p))]
  have h_loc_10262 : ∀ a i, z.val (dual_number_eval_1 P j a i) =
      ∑ b, z.val (complex_matrix_coefficient P j a b) * z.val (exi_110 P (.inr i) b) := fun a i => by
    unfold dual_number_eval_1
    rw [place_val_linear_combination z _ _ (fun b _ => z.A.mul_mem (hdc a b) (weierstrass_root_parameters i b).1)]
    exact Finset.sum_congr rfl fun b _ => residue_congr_mul z (hdc a b) (weierstrass_root_parameters i b).1
  have h_ne_190 : ∀ p, reduction_of_canonical_height_hypotheses p → ∀ i l, l ≠ i →
      p.place_absolute_value (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ max (mF i p) (mul_pair_indexed_matrix_apply i p) := by
    intro p hb i l hl
    have hm := hdiff i l hl
    have heq : (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ =
        z.val (P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) / (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)) := by
      rw [h_mem_2429 i _ hm, pd_right_coordinate_sub P hl, val_100, one_div]
    rw [heq]
    rcases Finset.mem_union.1 hm with hm' | hm'
    · exact (h_le_6313 p hb i _ hm').trans (le_max_left _ _)
    · exact (h_le_8666 p hb i _ hm').trans (le_max_right _ _)
  have h_le_110 : ∀ a (p : Place_1 T), Real.log (∏ b, max (mF (j b) p) (mul_pair_indexed_matrix_apply (j b) p) ^ e a b) =
      ∑ b, (e a b : ℝ) * lam (j b) p := fun a p => by
    rw [Real.log_prod (fun b _ => pow_ne_zero _ (lt_max_of_lt_left (definable_is_homogeneous (j b) p)).ne')]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.log_pow, h_loc_11102]
  have h_le_6186 : ∀ a (p : Place_1 T), ∑ b, (e a b : ℝ) * lam (j b) p ≤
      height_degree_bound_3 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_loc_13148 p := fun a p => by
    have := h_le_4246 p
    have : 0 ≤ η * m a * h_loc_13148 p := by have := h_le_4442 p; positivity
    linarith
  have binary_cubic_value_1 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : Place_1 T),
      Real.log (p.place_absolute_value (c a)) +
          m a * (Real.log (p.place_absolute_value (z.val (dual_number_eval_1 P j a i.1))) - lam i.1 p) ≤
        height_degree_bound_3 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_loc_13148 p := by
    intro a i p
    have hμ : ∀ i, 0 < max (mF i p) (mul_pair_indexed_matrix_apply i p) := fun i => lt_max_of_lt_left (definable_is_homogeneous i p)
    have height_cons_one_le_sum : c a * z.val (dual_number_eval_1 P j a i.1) ^ m a ≠ 0 :=
      mul_ne_zero (hc0 a) (pow_ne_zero _ (h_loc_17015 a i.1 i.2))
    have exh_100 : Real.log (p.place_absolute_value (c a * z.val (dual_number_eval_1 P j a i.1) ^ m a)) =
        Real.log (p.place_absolute_value (c a)) + m a * Real.log (p.place_absolute_value (z.val (dual_number_eval_1 P j a i.1))) := by
      rw [log_abs_mul _ (hc0 a) (pow_ne_zero _ (h_loc_17015 a i.1 i.2)), log_absolute_value_pow]
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have noe_100 := ((h_loc_19563 p.place_absolute_value _ (h_loc_5752 p) hμ).1 (Real.exp (h_loc_13148 p)) (h_loc_14326 p)
        (fun s hs => h_loc_24643 p s (Finset.mem_union_left _ hs)) (fun s hs => h_loc_24643 p s (Finset.mem_union_right _ hs))
        (fun i u hu => (h_le_6313 p hb i u (hc i u hu).1).trans (le_max_left _ _))).2 (h_ne_190 p hb) a i.1
      beta_reduce at noe_100
      have hLp : 0 < max 1 (p.place_absolute_value (N : F)) * max 1 (p.place_absolute_value (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hB : 0 < (∏ b, max (mF (j b) p) (mul_pair_indexed_matrix_apply (j b) p) ^ e a b) * max (mF i.1 p) (mul_pair_indexed_matrix_apply i.1 p) ^ m a *
          Real.exp (h_loc_13148 p) ^ ((m a : ℝ) / (k + 1)) :=
        mul_pos (mul_pos (Finset.prod_pos fun b _ => pow_pos (hμ (j b)) _) (pow_pos (hμ i.1) _))
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 height_cons_one_le_sum) noe_100
      rw [Real.log_mul hLp.ne' hB.ne', log_weighted_product (fun b => max (mF (j b) p) (mul_pair_indexed_matrix_apply (j b) p)) (e a) _ _ _ (m a)
        (fun b => hμ (j b)) (hμ i.1) (Real.exp_pos _), Real.log_exp, exh_100, h_loc_11102] at hl
      simp only [h_loc_11102] at hl
      have h_loc_13315 : height_degree_bound_3 p = Real.log (max 1 (p.place_absolute_value (N : F)) * max 1 (p.place_absolute_value (N : F)⁻¹)) := rfl
      have : (m a : ℝ) / (k + 1) * h_loc_13148 p = η * m a * h_loc_13148 p := by rw [hη]; ring
      linarith
    · have hgd := ((h_loc_19563 _ _ (h_loc_5752 _) hμ).2 (h_mem_1609 w) (h_loc_24317 w hw) (hN1 w hw)
        (fun i a => ((hlo_168 w hw i).1 a).trans min_le_max)).2 a
      have hdl := polynomial_projection_bound (Place_1.place_absolute_value (Sum.inr w : Place_1 T)) (h_mem_1609 w) (c a)
        (fun b => z.val (complex_matrix_coefficient P j a b)) (fun b => z.val (exi_110 P (.inr i.1) b)) (m a) _
        (max (mF i.1 (.inr w)) (mul_pair_indexed_matrix_apply i.1 (.inr w))) (hμ i.1).le hgd
        (fun b => ((hlo_168 w hw i.1).1 b).trans min_le_max)
      rw [← h_loc_10262] at hdl
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 height_cons_one_le_sum) hdl
      rw [exh_100, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ (j b)).ne')
        (pow_ne_zero _ (hμ i.1).ne'), h_le_110, Real.log_pow, h_loc_11102] at hl
      have := h_le_6186 a (.inr w)
      linarith
  set o' : {i : M // i ∉ Set.range j} := ⟨o, ho⟩
  set L : 𝓑.sta_100 → {i : M // i ∉ Set.range j} → Place_1 T → ℝ :=
    fun a i p => Real.log (p.place_absolute_value (z.val (dual_number_eval_1 P j a i.1)))
  set extension_set_of_finset : 𝓑.sta_100 → Place_1 T → ℝ := fun a p => Real.log (p.place_absolute_value (c a))
  set h_loc_8685 : {i : M // i ∉ Set.range j} → Place_1 T → ℝ := fun i => lam i.1
  set R : 𝓑.sta_100 → Place_1 T → ℝ := fun a p => height_degree_bound_3 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_loc_13148 p
  set mem_theta_addition_law_iff : 𝓑.sta_100 → ℝ := fun a => (m a : ℝ) with h_loc_23855
  have h_loc_12935 : ∀ a i, tangent_minor_cross_identity P j o a₀ a i = dual_number_eval_1 P j a i * (dual_number_eval_1 P j a o)⁻¹ *
      (dual_number_eval_1 P j a₀ i)⁻¹ * dual_number_eval_1 P j a₀ o := fun a i => by
    simp only [tangent_minor_cross_identity, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have h_le_755 : ∀ a, ∀ i ∉ Set.range j,
      z.val (dual_number_eval_1 P j a i * (dual_number_eval_1 P j a o)⁻¹ * (dual_number_eval_1 P j a₀ i)⁻¹ * dual_number_eval_1 P j a₀ o) =
      z.val (dual_number_eval_1 P j a i) * (z.val (dual_number_eval_1 P j a o))⁻¹ * (z.val (dual_number_eval_1 P j a₀ i))⁻¹ *
        z.val (dual_number_eval_1 P j a₀ o) := fun a i hi => by
    have h1 := (h_mem_401 a i hi).1
    have h2 := (h_mem_401 a o ho).1
    have h2' := (h_mem_401 a o ho).2
    have h3 := (h_mem_401 a₀ i hi).1
    have h_loc_24669 := (h_mem_401 a₀ i hi).2
    have h4 := (h_mem_401 a₀ o ho).1
    rw [residue_congr_mul z (z.A.mul_mem (z.A.mul_mem h1 h2') h_loc_24669) h4, residue_congr_mul z (z.A.mul_mem h1 h2') h_loc_24669,
      residue_congr_mul z h1 h2', map_inv_of_mem z h2 h2', map_inv_of_mem z h3 h_loc_24669]
  have h_loc_10641 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : Place_1 T),
      Real.log (p.place_absolute_value (z.val (tangent_minor_cross_identity P j o a₀ a i.1))) = L a i p - L a o' p - L a₀ i p + L a₀ o' p :=
    fun a i p => by
      rw [h_loc_12935, h_le_755 a i.1 i.2, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
      exact log_quotient_product ((AbsoluteValue.pos_iff _).2 (h_loc_17015 a i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_loc_17015 a o ho)) ((AbsoluteValue.pos_iff _).2 (h_loc_17015 a₀ i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_loc_17015 a₀ o ho))
  have dedekind_weierstrass_of_integrality : ∀ i : {i : M // i ∉ Set.range j}, i.1 ≠ o → ∀ p : Place_1 T,
      Real.log (p.place_absolute_value (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i.1))) ≤
          h_loc_8685 i p + L a₁ i p - L a₁ o' p - 2 * L a₀ i p + L a₀ o' p ∨
        Real.log (p.place_absolute_value (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i.1))) ≤ L a₀ o' p - L a₁ o' p +
          (R a₀ p - extension_set_of_finset a₀ p) / mem_theta_addition_law_iff a₀ + (R a₁ p - extension_set_of_finset a₁ p) / mem_theta_addition_law_iff a₁ + 3 * h_loc_8685 i p - 3 * L a₀ i p := by
    intro i h_loc_3846 p
    have hi' : i.1 ∉ insert o (Set.range j) := fun h => (Set.mem_insert_iff.1 h).elim h_loc_3846 i.2
    have hs0 : z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i.1) ≠ 0 := exists_bounded_automorphy_factor_1 i.1 hi'
    have h_integrable_63 := h_loc_17015 a₁ i.1 i.2
    have h_loc_4324 := h_loc_17015 a₁ o ho
    have h_loc_20358 := h_loc_17015 a₀ i.1 i.2
    have h_loc_11034 := h_loc_17015 a₀ o ho
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · left
      have h_mem_17 : tangent_minor_cross_identity P j o a₀ a₁ i.1 ∈ Ξ i.1 := log_height_rat_cast_le_1 i.1 hi'
      have hrm : tangent_minor_cross_identity P j o a₀ a₁ i.1 ∈ Ξ i.1 ∪ h_arg_3910 i.1 := Finset.mem_union_left _ h_mem_17
      have hr0 : tangent_minor_cross_identity P j o a₀ a₁ i.1 ≠ 0 := hnez (extended_function_family i.1 _ hrm).1
      have com_102 := tangent_minor_specialization P j o a₀ a₁ i.1 z hr0 (hlo_100 i.1 _ hrm) (hfA i.1 _ hrm).1.1
        (h_mem_401 a₀ i.1 i.2).1 (h_mem_401 a₀ i.1 i.2).2 (by rw [h_loc_12935, h_le_755 a₁ i.1 i.2])
      have hq : p.place_absolute_value (z.val (P.pd (.inr i.1) (tangent_minor_cross_identity P j o a₀ a₁ i.1) / tangent_minor_cross_identity P j o a₀ a₁ i.1)) ≤
          Real.exp (lam i.1 p) := by
        rw [h_loc_23587]
        exact (h_le_6313 p hb i.1 _ h_mem_17).trans (le_max_left _ _)
      exact absolute_value_ratio_bound p.place_absolute_value com_102 hs0 h_integrable_63 h_loc_4324 h_loc_20358 h_loc_11034 hq
    · right
      have hμ : ∀ i, 0 < max (mF i (.inr w)) (mul_pair_indexed_matrix_apply i (.inr w)) := fun i => lt_max_of_lt_left (definable_is_homogeneous i _)
      have hgd := ((h_loc_19563 _ _ (h_loc_5752 _) hμ).2 (h_mem_1609 w) (h_loc_24317 w hw) (hN1 w hw)
        (fun i a => ((hlo_168 w hw i).1 a).trans min_le_max)).2
      have com_102 := tangent_minor_outside_range P j a₀ a₁ z i.2 (Ne.symm h_loc_3846) (h_mem_401 a₀ i.1 i.2).1
        (h_mem_401 a₀ i.1 i.2).2 (h_mem_401 a₁ i.1 i.2).1 (h_mem_401 a₀ o ho).1 (h_mem_401 a₁ o ho).1 (h_mem_401 a₁ o ho).2 hdc
        (weierstrass_root_parameters i.1) (hnez h_loc_20358) (hnez h_loc_11034) (hnez h_loc_4324)
      have hα : ∀ a', ∀ b, Place_1.place_absolute_value (Sum.inr w : Place_1 T) (z.val (complex_matrix_coefficient P j a' b)) ≤
          Real.exp ((R a' (.inr w) - extension_set_of_finset a' (.inr w)) / mem_theta_addition_law_iff a') := fun a' b =>
        projection_le_exp _ (h_le_1069 a').1 (h_le_1069 a').2.1 (hgd a' b) (by rw [h_le_110]; exact h_le_6186 a' (.inr w))
      exact log_scale_parameter_bound (Place_1.place_absolute_value (Sum.inr w : Place_1 T)) exists_adic_ultraproduct_field (h_mem_1609 w)
        (fun b => z.val (exi_110 P (.inr i.1) b))
        (fun b => z.val (P.x (.inr i.1) (𝓑.D (𝓑.s b)))) (fun b => z.val (complex_matrix_coefficient P j a₀ b))
        (fun b => z.val (complex_matrix_coefficient P j a₁ b)) (lam := lam i.1 (.inr w)) com_102 hs0 h_loc_11034 h_loc_4324 h_loc_20358
        (fun a b => ((hlo_168 w hw i.1).2 a b).trans (by
          rw [h_loc_23587]; exact pow_le_pow_left₀ (lt_min (definable_is_homogeneous _ _) (h_le_1496 _ _)).le min_le_max 3)) (hα a₀) (hα a₁)
  have h_le_7693 : ∀ a, ∑ p : Place_1 T, p.weighted_norm_mul_le * extension_set_of_finset a p = 0 := fun a => h_ne_zero_933 _ (h_loc_8274 a) (h_le_1069 a).1
  have h_loc_2737 : ∀ a (i : {i : M // i ∉ Set.range j}), ∑ p : Place_1 T, p.weighted_norm_mul_le * L a i p = 0 := fun a i =>
    h_ne_zero_933 _ (h_le_8709 i.1 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) (h_loc_17015 a i.1 i.2)
  have h_lt_203 : ∀ a, 0 < mem_theta_addition_law_iff a := fun a => by simp only [h_loc_23855]; exact_mod_cast (h_le_1069 a).2.1
  set g₂ : ℝ := Fintype.card 𝓑.sta_100 * 2 ^ Fintype.card 𝓑.sta_100 with hg₂
  set Q : ℝ := ρ + g₂ * U + η * V with h_loc_22225
  have hQ : ∀ a, (∑ p : Place_1 T, p.weighted_norm_mul_le * R a p) / mem_theta_addition_law_iff a ≤ Q := fun a => by
    have := bounded_exponent_sum_estimate Place_1.weighted_norm_mul_le height_degree_bound_3 h_loc_13148 (fun b => lam (j b)) (fun b => (e a b : ℝ)) (m a) η ρ U V
      h_loc_15259 h_lt_505 (by exact_mod_cast (h_le_1069 a).2.1) hlt_103 (fun b => ⟨by positivity, by exact_mod_cast (h_le_1069 a).2.2 b⟩)
      h_loc_10578 (fun b => h_loc_21999 (j b)) le_rfl
    calc _ ≤ _ := this
      _ = Q := by rw [h_loc_22225, hg₂]
  have hUI : ∀ i : {i : M // i ∉ Set.range j}, ∑ p : Place_1 T, p.weighted_norm_mul_le * h_loc_8685 i p ≤ U := fun i => h_loc_21999 i.1
  set h_loc_19327 : ℝ := (Sc.card + h_loc_17745.card) * Hc / (k + 1) + 2 * Real.log N with h_lt_325
  have h_mem_1149 : η * V ≤ (Sc.card + h_loc_17745.card) * Hc / (k + 1) := by
    rw [hη, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h_loc_13353 (by positivity)
  have h_ne_zero_180 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hρr : ρ / r ≤ ρ := div_le_self h_lt_505 (by exact_mod_cast hr)
  have h_le_1849 : lo ≤ h_loc_19327 := by rw [hlo, h_lt_325]; linarith
  have h_loc_14869 : ρ ≤ h_loc_19327 := by
    rw [h_lt_325]; have : 0 ≤ (Sc.card + h_loc_17745.card) * Hc / (k + 1) := by positivity
    linarith
  have h_le_2699 : η * V ≤ h_loc_19327 := by rw [h_lt_325]; linarith
  have h_le_7985 : 0 ≤ η * V := mul_nonneg hlt_103 hV0
  have h_le_3987 := valuation_error_estimate (valuation_intertwining_error_le := Fintype.card M) (g₂ := g₂) (E := E) (h_loc_19327 := h_loc_19327) (lo := lo) (ρ := ρ)
    (h_arg_8690 := η * V) (U := U) (Q := Q) (Nat.cast_nonneg _) (by positivity) hE hle_130 h_le_1849 h_lt_505 h_loc_14869 h_le_7985 h_le_2699 rfl rfl
  have hκ : 100 * (1 + g₂) * (Fintype.card M + 1) = extension_degree_bound_of_functions (Fintype.card M) (Fintype.card 𝓑.sta_100) := by
    rw [hg₂, extension_degree_bound_of_functions]
  rw [hκ] at h_le_3987
  refine ⟨fun i => ?_, fun i hi i' hi' => ⟨fun a => ?_, ?_⟩⟩
  ·
    intro a b ha' hb' hadm
    have h_mem_410 : ∀ w, b () w ∈ Ξ i := fun w => by
      obtain ⟨u, hu, h_loc_231⟩ := Finset.mem_map.1 (hb' () w)
      rw [← h_loc_231]
      exact h0 i u hu
    have h_mem_2374 : ∀ v, a () v ∈ Ξ i := fun v => by
      obtain ⟨u, hu, h_loc_231⟩ := Finset.mem_map.1 (ha' () v)
      rw [← h_loc_231]
      exact h0 i u hu
    have key : adelic_height_sum (fun v => z.val (P.pd (.inr i) (a () v) / a () v))
        (fun w => z.val (P.pd (.inr i) (b () w) / b () w)) ≤ ∑ p : Place_1 T, p.weighted_norm_mul_le * lF i p := by
      unfold adelic_height_sum
      rw [← weighted_sum_places_eq T (fun v => Real.log (v (z.val (P.pd (.inr i) (a () v) / a () v))))
        (fun w => Real.log (w (z.val (P.pd (.inr i) (b () w) / b () w))))
        (fun w hw => h_lt_1271 _ (h_loc_24861 i _ (Finset.mem_union_left _ (h_mem_410 w))) w hw)]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwt p)
      cases p with
      | inl v =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (house_zero_2 i _ (Finset.mem_union_left _ (h_mem_2374 v))))
          (h_arg_3456 i v _ (h_mem_2374 v))
      | inr w =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (house_zero_2 i _ (Finset.mem_union_left _ (h_mem_410 w.1))))
          (h_arg_1135 i w.1 _ (h_mem_410 w.1) (fun hg => hadm w.1 hg ()))
    have h1 := (h_mem_1510 i).1
    refine (le_of_eq (Fintype.sum_unique _)).trans (key.trans ?_)
    have := mul_le_mul_of_nonneg_left h_le_1849 (Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ Fintype.card M)
    linarith
  ·
    have h_loc_22587 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    rw [height_eq_weighted_place_sum T _ (h_lt_1271 _ (h_le_8709 i _ (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))]
    have hr := wei_123 Place_1.weighted_norm_mul_le h_loc_12721 hwt L h_loc_8685 extension_set_of_finset R mem_theta_addition_law_iff Q U h_lt_203 h_le_7693 h_loc_2737 binary_cubic_value_1 hQ hUI a a₀ ⟨i, h_loc_22587⟩ o'
    have heq : ∑ p : Place_1 T, p.weighted_norm_mul_le * max 0 (Real.log (p.place_absolute_value (z.val (tangent_minor_cross_identity P j o a₀ a i)))) =
        ∑ p : Place_1 T, p.weighted_norm_mul_le * max 0 (L a ⟨i, h_loc_22587⟩ p - L a o' p - L a₀ ⟨i, h_loc_22587⟩ p + L a₀ o' p) :=
      Finset.sum_congr rfl fun p _ => by rw [h_loc_10641 a ⟨i, h_loc_22587⟩ p]
    linarith [h_le_3987.1]
  ·
    have h_loc_22587 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    have h_loc_25074 : i' ∉ Set.range j := fun h => hi' (Set.mem_insert_of_mem _ h)
    have h_loc_3846 : i ≠ o := fun h => hi (h ▸ Set.mem_insert _ _)
    have h_ne_63 : i' ≠ o := fun h => hi' (h ▸ Set.mem_insert _ _)
    have hs0 := exists_bounded_automorphy_factor_1 i hi
    have h_ne_zero_1215 := exists_bounded_automorphy_factor_1 i' hi'
    have h_mem_1261 : z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ∈ X := h_le_8709 i _ (Or.inr (Or.inl rfl))
    have h_mem_3 : z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i') ∈ X := h_le_8709 i' _ (Or.inr (Or.inl rfl))
    rw [height_eq_weighted_place_sum T _ (fun w hw => ?_)]
    · have h_loc_21119 := height_bound_of_mul_le Place_1.weighted_norm_mul_le h_le_7000 hwt L h_loc_8685 extension_set_of_finset R mem_theta_addition_law_iff Q U a₀ a₁ o' ⟨i, h_loc_22587⟩ ⟨i', h_loc_25074⟩
        (fun p => Real.log (p.place_absolute_value (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i))))
        (fun p => Real.log (p.place_absolute_value (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')))) h_lt_203 h_le_7693 h_loc_2737 binary_cubic_value_1 hQ hUI
        (h_ne_zero_933 _ h_mem_1261 hs0) (h_ne_zero_933 _ h_mem_3 h_ne_zero_1215) (dedekind_weierstrass_of_integrality ⟨i, h_loc_22587⟩ h_loc_3846) (dedekind_weierstrass_of_integrality ⟨i', h_loc_25074⟩ h_ne_63)
      have heq : ∑ p : Place_1 T, p.weighted_norm_mul_le * max 0 (Real.log (p.place_absolute_value
            (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) / z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')))) =
          ∑ p : Place_1 T, p.weighted_norm_mul_le * max 0 (Real.log (p.place_absolute_value (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i))) -
            Real.log (p.place_absolute_value (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')))) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_div₀, Real.log_div ((AbsoluteValue.pos_iff _).2 hs0).ne' ((AbsoluteValue.pos_iff _).2 h_ne_zero_1215).ne']
      linarith [h_le_3987.2]
    · have hw1 : w (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i)) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0).ne'
      have exists_norm_reduction : w (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i')) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 h_ne_zero_1215).ne'
      rw [map_div₀, Real.log_div hw1 exists_norm_reduction] at hw
      by_cases h1 : Real.log (w (z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i))) = 0
      · exact h_lt_1271 _ h_mem_3 w fun h2 => hw (by rw [h1, h2, sub_zero])
      · exact h_lt_1271 _ h_mem_1261 w h1

end Corollaries_1.Curves_1
