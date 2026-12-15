module
public import P.WordLinearMapCons_M91418
public import P.ResidueCongrMul_M72177
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace subextension_degree_bound_2
open MvPolynomial w_arith.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem coefficients_mem_range_of_independent {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
    (c : Fin g → k) (h : ∀ a, ∑ j, f j * algebraMap k K (e j a) = algebraMap k K (c a)) (j : Fin n) :
    f j ∈ (algebraMap k K).range := by
  have hK : LinearIndependent K (fun j => algebraMap k K ∘ e j) := linearIndependent_algebraMap_comp_iff.mpr he
  have hc : c ∈ Submodule.span k (Set.range e) := by
    by_contra hc
    have h2 := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_option'.mpr ⟨he, hc⟩)
    have h3 := Fintype.linearIndependent_iff.mp h2 (fun o => Option.casesOn' o (-1) f) ?_ none
    · simp at h3
    · funext a
      simp [Fintype.sum_option, h]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hc
  have h4 := Fintype.linearIndependent_iff.mp hK (fun i => f i - algebraMap k K (d i)) ?_ j
  · exact ⟨d j, (sub_eq_zero.mp h4).symm⟩
  · funext a
    have hca : c a = ∑ i, d i * e i a := by rw [← hd]; simp
    simp [sub_mul, Finset.sum_sub_distrib, h, hca, map_sum]

private theorem finite_derivation_apply {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem generating_point_derivation (Φ : ω.GeneratingPointData o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value_1 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [finite_derivation_apply, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.value_eq_sum_over_extensions, HomogeneousCoefficientSystem.value_1, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem derivation_repr_mem_range (Φ : ω.GeneratingPointData o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.value_1 a o ξ D ∈ (algebraMap k K).range) (j : Fin Φ.n) :
    Φ.D.repr D j ∈ (algebraMap k K).range := by
  choose c hc using hD
  exact coefficients_mem_range_of_independent Φ.independent _ c (fun a => by rw [hc a, generating_point_derivation Φ D a]) j

private theorem smul_mem_nonunits (O : ValuationSubring K) (hk : ∀ c, algebraMap k K c ∈ O) (c : k) {x : K}
    (hx : x ∈ O.nonunits) : c • x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hk c))) hx

private theorem word_linear_map_append_singleton (Φ : ω.GeneratingPointData o ξ) (u : List (Fin Φ.n)) (j : Fin Φ.n) (x : K) :
    word_linear_map Φ (u ++ [j]) x = word_linear_map Φ u (Φ.D j x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, word_linear_map_cons, word_linear_map_cons, ih]

private theorem iterated_derivation_place_condition (Φ : ω.GeneratingPointData o ξ) (O : ValuationSubring K)
    (hk : ∀ c, algebraMap k K c ∈ O) {x : K} (hx : ∀ u, word_linear_map Φ u x ∈ O.nonunits) (w : List (Derivation k K K))
    (hw : ∀ D ∈ w, ∀ a, ω.value_1 a o ξ D ∈ (algebraMap k K).range) (u : List (Fin Φ.n)) :
    word_linear_map Φ u (w.foldr (fun D f => D f) x) ∈ O.nonunits := by
  induction w generalizing u with
  | nil => exact hx u
  | cons D w ih =>
    have ih' := ih fun D' hD' => hw D' (List.mem_cons_of_mem _ hD')
    choose d hd using derivation_repr_mem_range Φ D (hw D (by simp))
    have hlo_117 : ∀ y, D y = ∑ j, d j • Φ.D j y := fun y => by
      conv_lhs => rw [← Φ.D.sum_repr D]
      simp only [finite_derivation_apply, Derivation.smul_apply, ← hd, Algebra.smul_def, smul_eq_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [List.foldr_cons, hlo_117, map_sum]
    exact sum_mem fun j _ => by
      rw [map_smul, ← word_linear_map_append_singleton]
      exact smul_mem_nonunits O hk _ (ih' _)

private def tangent_minor_polynomial (Φ : ω.GeneratingPointData o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (b : Fin (r + 1)) : Fin (r + 1) ⊕ (ι' × List (Fin Φ.n)) → K :=
  Sum.elim (fun l => ξ l / ξ b) fun p => word_linear_map Φ p.2 (polynomial_coordinate_value ξ σ b p.1)

private theorem exists_adjoin_linear_combination (Φ : ω.GeneratingPointData o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.pointed_polynomial_condition o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (T : Finset (ι' × List (Fin Φ.n))) (c : ι' × List (Fin Φ.n) → K),
      (∀ p, c p ∈ Algebra.adjoin k (Set.range (tangent_minor_polynomial Φ σ b))) ∧
      ∑ p ∈ T, c p * tangent_minor_polynomial Φ σ b (Sum.inr p) = 1 := by
  set S := Algebra.adjoin k (Set.range (tangent_minor_polynomial Φ σ b))
  have hmem : ∀ v, tangent_minor_polynomial Φ σ b v ∈ S := fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let y : ι' × List (Fin Φ.n) → S.toSubring := fun p => ⟨_, hmem (Sum.inr p)⟩
  have h1 : (1 : S.toSubring) ∈ Ideal.span (Set.range y) := by
    by_contra h
    obtain ⟨B, hAB, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span (Set.range y))
      fun h' => h (by rw [h']; exact Submodule.mem_top)
    have hk : ∀ c, algebraMap k K c ∈ B := fun c => hAB (S.algebraMap_mem c)
    obtain ⟨i, w, hw, wed_100⟩ := hσ B b hk hb fun l => hAB (hmem (Sum.inl l))
    have h2 := iterated_derivation_place_condition Φ B hk (x := polynomial_coordinate_value ξ σ b i)
      (fun u => hsub ⟨y (i, u), Ideal.subset_span ⟨(i, u), rfl⟩, rfl⟩) w hw []
    rw [word_linear_map_nil, ValuationSubring.mem_nonunits_iff] at h2
    exact not_le.mpr h2 wed_100
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support, fun p => c p, fun p => (c p).2, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Finsupp.sum, y] using this

private theorem residue_sum_2 {F : Type} [Field F] (z : FieldValuedPoint K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∑ i ∈ s, g i ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  refine ⟨sum_mem h, ?_⟩
  rw [← Finset.sum_coe_sort s g, AffineRatioCover.MultiplicativeMajorantFamily.place_val_linear_combination z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.sum_coe_sort s fun i => z.val (g i)

private theorem prod_mem_and_val_prod {F : Type} [Field F] (z : FieldValuedPoint K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∏ i ∈ s, g i ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  refine ⟨prod_mem h, ?_⟩
  rw [← Finset.prod_coe_sort s g, AffineRatioCover.MultiplicativeMajorantFamily.has_value_at_prod z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.prod_coe_sort s fun i => z.val (g i)

private theorem valuation_aeval_le_pow_total_degree_1 {σ' : Type} (gen : σ' → K) (P : MvPolynomial σ' k) {F : Type} [Field F]
    (z : FieldValuedPoint K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) (hgen : ∀ v ∈ P.vars, gen v ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcs : ∀ m ∈ P.support, w (z.val (algebraMap k K (P.coeff m))) ≤ μ)
    (h1 : ∀ v ∈ P.vars, w (z.val (gen v)) ≤ 1) :
    aeval gen P ∈ z.A ∧ w (z.val (aeval gen P)) ≤ P.support.card * μ ∧
      (IsNonarchimedean w → w (z.val (aeval gen P)) ≤ μ) := by
  classical
  have h_loc_8305 : ∀ m ∈ P.support, ∀ v ∈ m.support, v ∈ P.vars := fun m hm v wed_100 => (mem_vars v).mpr ⟨m, hm, wed_100⟩
  set t : (σ' →₀ ℕ) → K := fun m => algebraMap k K (P.coeff m) * ∏ v ∈ m.support, gen v ^ m v with h_arg_6956
  have hP : aeval gen P = ∑ m ∈ P.support, t m := by simp only [aeval_def, eval₂_eq, t]
  have ht : ∀ m ∈ P.support, t m ∈ z.A ∧ w (z.val (t m)) ≤ μ := by
    intro m hm
    obtain ⟨projection_intertwines_matrix, h_loc_17970⟩ := prod_mem_and_val_prod z m.support (fun v => gen v ^ m v)
      fun v wed_100 => pow_mem (hgen v (h_loc_8305 m hm v wed_100)) _
    refine ⟨mul_mem (hk _) projection_intertwines_matrix, ?_⟩
    rw [h_arg_6956, AffineRatioCover.MultiplicativeMajorantFamily.residue_congr_mul z (hk _) projection_intertwines_matrix, h_loc_17970, map_mul, map_prod]
    refine (mul_le_mul (hcs m hm) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun v wed_100 => ?_)
      (Finset.prod_nonneg fun _ _ => w.nonneg _) hμ).trans (mul_one μ).le
    rw [AffineRatioCover.MultiplicativeMajorantFamily.valuation_bound_of_curve_expansion z (hgen v (h_loc_8305 m hm v wed_100)), map_pow]
    exact pow_le_one₀ (w.nonneg _) (h1 v (h_loc_8305 m hm v wed_100))
  obtain ⟨eval2_smul_of_is_homogeneous, intermediate_field_valuation_condition_holds_3⟩ := residue_sum_2 z P.support t fun m hm => (ht m hm).1
  rw [hP]
  refine ⟨eval2_smul_of_is_homogeneous, ?_, fun hna => ?_⟩
  · rw [intermediate_field_valuation_condition_holds_3]
    calc _ ≤ ∑ m ∈ P.support, w (z.val (t m)) := w.sum_le _ _
      _ ≤ ∑ _m ∈ P.support, μ := Finset.sum_le_sum fun m hm => (ht m hm).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [intermediate_field_valuation_condition_holds_3]
    rcases P.support.eq_empty_or_nonempty with he | eva_108
    · rw [he, Finset.sum_empty, map_zero]
      exact hμ
    · obtain ⟨m, hm, hle⟩ := hna.finset_image_add_of_nonempty (fun m => z.val (t m)) eva_108
      exact hle.trans (ht m hm).2

theorem exists_integral_polynomial_relation (Φ : ω.GeneratingPointData o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.pointed_polynomial_condition o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (Y : Finset (ι' × List (Fin Φ.n))) (𝒢 : Finset K) (cs : Finset k) (M : ℕ),
      ∀ (F : Type) [Field F] (z : w_arith.V.FieldValuedPoint K F), (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ cs, w (z.val (algebraMap k K c)) ≤ μ) →
      (∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∃ y ∈ Y, 1 ≤ M * μ * w (z.val (word_linear_map Φ y.2 (polynomial_coordinate_value ξ σ b y.1))) ∧
        (IsNonarchimedean w → 1 ≤ μ * w (z.val (word_linear_map Φ y.2 (polynomial_coordinate_value ξ σ b y.1)))) := by
  classical
  obtain ⟨T, c, h_mem_621, hc1⟩ := exists_adjoin_linear_combination Φ σ hσ b hb
  set gen := tangent_minor_polynomial Φ σ b
  have hP : ∀ p, ∃ P : MvPolynomial (Fin (r + 1) ⊕ (ι' × List (Fin Φ.n))) k, aeval gen P = c p := fun p => by
    have := h_mem_621 p
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hP
  refine ⟨T ∪ T.biUnion fun p => (P p).vars.toRight,
    T.image (fun p => gen (Sum.inr p)) ∪ T.biUnion (fun p => (P p).vars.image gen),
    T.biUnion (fun p => (P p).support.image (P p).coeff), 1 + ∑ p ∈ T, (P p).support.card, ?_⟩
  intro F _ z h𝒢 hk w μ hμ hcs hξ
  have hM : (1 : ℝ) ≤ ((1 + ∑ p ∈ T, (P p).support.card : ℕ) : ℝ) := by
    push_cast
    linarith [(Finset.sum_nonneg fun p _ => Nat.cast_nonneg (P p).support.card :
      (0 : ℝ) ≤ ∑ p ∈ T, ((P p).support.card : ℝ))]
  have hgA : ∀ p ∈ T, ∀ v ∈ (P p).vars, gen v ∈ z.A := fun p hp v wed_100 =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ wed_100⟩))
  have hyA : ∀ p ∈ T, gen (Sum.inr p) ∈ z.A := fun p hp =>
    h𝒢 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  by_cases h_loc_15676 : ∃ p ∈ T, ∃ q ∈ (P p).vars.toRight, 1 ≤ w (z.val (gen (Sum.inr q)))
  · obtain ⟨p, hp, q, hq, h1⟩ := h_loc_15676
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩), ?_, fun _ => ?_⟩
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) (one_le_mul_of_one_le_of_one_le hM hμ))
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) hμ)
  push_neg at h_loc_15676
  have h_le_6466 : ∀ p ∈ T, ∀ v ∈ (P p).vars, w (z.val (gen v)) ≤ 1 := by
    intro p hp v wed_100
    cases v with
    | inl l => exact hξ l
    | inr q => exact (h_loc_15676 p hp q (Finset.mem_toRight.mpr wed_100)).le
  have hbound : ∀ p ∈ T, c p ∈ z.A ∧ w (z.val (c p)) ≤ (P p).support.card * μ ∧
      (IsNonarchimedean w → w (z.val (c p)) ≤ μ) := fun p hp => by
    rw [← hP p]
    exact valuation_aeval_le_pow_total_degree_1 gen (P p) z hk (hgA p hp) w (by linarith)
      (fun m hm => hcs _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hm⟩)) (h_le_6466 p hp)
  have hsum := residue_sum_2 z T (fun p => c p * gen (Sum.inr p)) fun p hp => mul_mem (hbound p hp).1 (hyA p hp)
  rw [hc1, AffineRatioCover.MultiplicativeMajorantFamily.val_100] at hsum
  have h_loc_5629 : ∀ p ∈ T, z.val (c p * gen (Sum.inr p)) = z.val (c p) * z.val (gen (Sum.inr p)) := fun p hp =>
    AffineRatioCover.MultiplicativeMajorantFamily.residue_congr_mul z (hbound p hp).1 (hyA p hp)
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hc1
  obtain ⟨q, h_loc_17165, h_loc_19374⟩ := T.exists_max_image (fun p => w (z.val (gen (Sum.inr p)))) hT
  have bounded_field_representation_one : (1 : ℝ) = w (∑ p ∈ T, z.val (c p * gen (Sum.inr p))) := by rw [← hsum.2, map_one]
  refine ⟨q, Finset.mem_union_left _ h_loc_17165, ?_, fun hna => ?_⟩
  · have h1 : (1 : ℝ) ≤ (∑ p ∈ T, ((P p).support.card : ℝ)) * μ * w (z.val (gen (Sum.inr q))) := by
      rw [Finset.sum_mul, Finset.sum_mul, bounded_field_representation_one]
      refine (w.sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [h_loc_5629 p hp, map_mul]
      exact mul_le_mul (hbound p hp).2.1 (h_loc_19374 p hp) (w.nonneg _) (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (w.nonneg _))
    push_cast
    linarith
  · obtain ⟨p, hp, hle⟩ := hna.finset_image_add_of_nonempty (fun p => z.val (c p * gen (Sum.inr p))) hT
    rw [bounded_field_representation_one]
    refine hle.trans ?_
    rw [h_loc_5629 p hp, map_mul]
    exact mul_le_mul ((hbound p hp).2.2 hna) (h_loc_19374 p hp) (w.nonneg _) (by linarith)

end subextension_degree_bound_2
end Corollaries_1.LogCotangent_1
