module
public import P.PrimeFamilyCompatibility_M64160
public import P.FiberEntropyFormula_M90936

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace AdicLiftingConditions
variable {Ω Ω' α β β' γ : Type}

private lemma fiber_entropy_formula (μ : AdicLiftingConditions Ω) (X : Ω → α) :
    μ.exists_uniform_residue_bound X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.analytic_component_size fun ω' => X ω' = X ω)) := by
  unfold exists_uniform_residue_bound
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  calc negMulLog (μ.analytic_component_size fun ω => X ω = x)
      = ∑ ω ∈ μ.supp with X ω = x, -(μ.w ω * Real.log (μ.analytic_component_size fun ω' => X ω' = x)) := by
        simp only [negMulLog, neg_mul, sum_neg_distrib, ← sum_mul]; rfl
    _ = _ := sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

private lemma residue_bound_congr (μ : AdicLiftingConditions Ω) (X : Ω → α) (Y : Ω → β) (h₁ : μ.observable_dependence X Y)
    (h₂ : μ.observable_dependence Y X) : μ.exists_uniform_residue_bound X = μ.exists_uniform_residue_bound Y := by
  rw [fiber_entropy_formula, fiber_entropy_formula]
  refine sum_congr rfl fun ω hω => ?_
  have : (μ.analytic_component_size fun ω' => X ω' = X ω) = μ.analytic_component_size fun ω' => Y ω' = Y ω := by
    unfold analytic_component_size
    rw [filter_congr fun ω' h_loc_10146 => ⟨h₁ ω' h_loc_10146 ω hω, h₂ ω' h_loc_10146 ω hω⟩]
  rw [this]

private lemma joint_information_difference_bound (μ : AdicLiftingConditions Ω) (X : Ω → α) (W : Ω → β) (W' : Ω → β') (Z : Ω → γ)
    (h₁ : μ.observable_dependence (fun ω => (X ω, W ω)) Z) (h₂ : μ.observable_dependence W' fun ω => (W ω, Z ω))
    (h₃ : μ.observable_dependence (fun ω => (W ω, Z ω)) W') : μ.joint_information X W - μ.joint_information X W' = μ.joint_information Z W := by
  unfold joint_information
  have e₁ : μ.exists_uniform_residue_bound (fun ω => (X ω, W ω)) = μ.exists_uniform_residue_bound fun ω => (X ω, W ω, Z ω) :=
    residue_bound_congr _ _ _ (fun ω hω ω' h_loc_10146 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, h₁ ω hω ω' h_loc_10146 (by simp only [Prod.mk.injEq]; exact ⟨h.1, h.2⟩)⟩)
      fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have e₂ : μ.exists_uniform_residue_bound (fun ω => (X ω, W' ω)) = μ.exists_uniform_residue_bound fun ω => (X ω, W ω, Z ω) :=
    residue_bound_congr _ _ _ (fun ω hω ω' h_loc_10146 h => by
        simp only [Prod.mk.injEq] at h ⊢
        have h' := h₂ ω hω ω' h_loc_10146 h.2
        simp only [Prod.mk.injEq] at h'
        exact ⟨h.1, h'⟩)
      fun ω hω ω' h_loc_10146 h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h₃ ω hω ω' h_loc_10146 (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)⟩
  have e₃ : μ.exists_uniform_residue_bound W' = μ.exists_uniform_residue_bound fun ω => (Z ω, W ω) :=
    residue_bound_congr _ _ _ (fun ω hω ω' h_loc_10146 h => by
        have h' := h₂ ω hω ω' h_loc_10146 h
        simp only [Prod.mk.injEq] at h' ⊢
        exact ⟨h'.2, h'.1⟩)
      fun ω hω ω' h_loc_10146 h => by
        simp only [Prod.mk.injEq] at h
        exact h₃ ω hω ω' h_loc_10146 (by simp only [Prod.mk.injEq]; exact ⟨h.2, h.1⟩)
  rw [e₁, e₂, e₃]
  ring

private lemma event_mass_congr (μ : AdicLiftingConditions Ω) {E F : Ω → Prop} (h : ∀ ω ∈ μ.supp, E ω ↔ F ω) :
    μ.analytic_component_size E = μ.analytic_component_size F := by
  unfold analytic_component_size
  rw [filter_congr h]

private lemma sum_eq_of_normalized_weights {s : Finset Ω} {v : Ω → ℝ} (wed_100 : ∑ x ∈ s, v x = 1) (g : Ω → ℝ) (c : ℝ)
    (h : ∀ x, g x = v x * c) : ∑ x ∈ s, g x = c := by
  simp only [h, ← sum_mul, wed_100, one_mul]

private lemma prod_component_size_snd (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (E : Ω' → Prop) :
    (μ.witt_filtration_finset_prod ν).analytic_component_size (fun ω => E ω.2) = ν.analytic_component_size E := by
  simp only [analytic_component_size, AdicLiftingConditions.witt_filtration_finset_prod, sum_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ite_true]
    exact sum_eq_of_normalized_weights hμ _ _ fun x => by ring
  · simp [hy]

private lemma entropy_product_fst_1 (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) :
    (μ.witt_filtration_finset_prod ν).exists_uniform_residue_bound (fun ω => X ω.1) = μ.exists_uniform_residue_bound X := by
  rw [fiber_entropy_formula, fiber_entropy_formula]
  have hp : ∀ ω : Ω × Ω', ((μ.witt_filtration_finset_prod ν).analytic_component_size fun ω' => X ω'.1 = X ω.1) = μ.analytic_component_size fun ω' => X ω' = X ω.1 := by
    intro ω
    simp only [analytic_component_size, AdicLiftingConditions.witt_filtration_finset_prod, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : X x = X ω.1
    · simp only [hx, ite_true]
      exact sum_eq_of_normalized_weights hν _ _ fun y => by ring
    · simp [hx]
  simp only [hp]
  simp only [AdicLiftingConditions.witt_filtration_finset_prod, sum_product]
  exact sum_congr rfl fun x _ => sum_eq_of_normalized_weights hν _ _ fun y => by ring

private lemma entropy_product_snd_1 (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (Y : Ω' → α) :
    (μ.witt_filtration_finset_prod ν).exists_uniform_residue_bound (fun ω => Y ω.2) = ν.exists_uniform_residue_bound Y := by
  rw [fiber_entropy_formula, fiber_entropy_formula]
  have hp : ∀ ω : Ω × Ω', ((μ.witt_filtration_finset_prod ν).analytic_component_size fun ω' => Y ω'.2 = Y ω.2) = ν.analytic_component_size fun ω' => Y ω' = Y ω.2 :=
    fun ω => prod_component_size_snd μ ν hμ fun ω' => Y ω' = Y ω.2
  simp only [hp]
  simp only [AdicLiftingConditions.witt_filtration_finset_prod, sum_product_right]
  exact sum_congr rfl fun y _ => sum_eq_of_normalized_weights hμ _ _ fun x => by ring

private lemma joint_information_prod_fst (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (hν : ∑ ω ∈ ν.supp, ν.w ω = 1) (X : Ω → α) (Y : Ω → β) :
    (μ.witt_filtration_finset_prod ν).joint_information (fun ω => X ω.1) (fun ω => Y ω.1) = μ.joint_information X Y :=
  congrArg₂ (· - ·) (entropy_product_fst_1 μ ν hν fun ω => (X ω, Y ω)) (entropy_product_fst_1 μ ν hν Y)

private lemma joint_information_middle_projection (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (X : Ω' → α) (Y : Ω' → β) :
    (μ.witt_filtration_finset_prod ν).joint_information (fun ω => X ω.2) (fun ω => Y ω.2) = ν.joint_information X Y :=
  congrArg₂ (· - ·) (entropy_product_snd_1 μ ν hμ fun ω => (X ω, Y ω)) (entropy_product_snd_1 μ ν hμ Y)

private lemma integral_prod_snd (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (hμ : ∑ ω ∈ μ.supp, μ.w ω = 1) (g : Ω' → ℝ) :
    (μ.witt_filtration_finset_prod ν).adic_integral (fun ω => g ω.2) = ν.adic_integral g := by
  simp only [adic_integral, AdicLiftingConditions.witt_filtration_finset_prod, sum_product_right]
  exact sum_congr rfl fun y _ => sum_eq_of_normalized_weights hμ _ _ fun x => by ring

private lemma integral_nonneg_1 {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ μ.adic_integral g :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hg ω)

private lemma adic_bound_condition_of_nonempty {s : Finset Ω} (hs : s.Nonempty) : (exists_uniform_eventual_bound s).adic_lifting_property := by
  refine ⟨fun _ => by simp only [exists_uniform_eventual_bound]; positivity, ?_⟩
  simp only [exists_uniform_eventual_bound, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne')

private lemma adic_lifting_product {μ : AdicLiftingConditions Ω} {ν : AdicLiftingConditions Ω'} (hμ : μ.adic_lifting_property) (hν : ν.adic_lifting_property) : (μ.witt_filtration_finset_prod ν).adic_lifting_property := by
  refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), ?_⟩
  simp only [AdicLiftingConditions.witt_filtration_finset_prod, sum_product, ← mul_sum, hν.2, mul_one, hμ.2]

private lemma component_size_eq_filter_ratio (s : Finset Ω) (E : Ω → Prop) : (exists_uniform_eventual_bound s).analytic_component_size E = #(s.filter E) / #s := by
  simp only [analytic_component_size, exists_uniform_eventual_bound, sum_const, nsmul_eq_mul, mul_one_div]

private lemma holds_on_support_of_mass_one {μ : AdicLiftingConditions Ω} (hμ : μ.adic_lifting_property) (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω)
    {E : Ω → Prop} (h : μ.analytic_component_size E = 1) : ∀ ω ∈ μ.supp, E ω := by
  intro ω hω
  by_contra hE
  have hsplit := sum_filter_add_sum_filter_not μ.supp E μ.w
  have hnot : 0 < ∑ x ∈ μ.supp with ¬ E x, μ.w x :=
    sum_pos' (fun x hx => (hpos x (mem_filter.1 hx).1).le) ⟨ω, mem_filter.2 ⟨hω, hE⟩, hpos ω hω⟩
  unfold analytic_component_size at h
  linarith [hμ.2]

end AdicLiftingConditions

private lemma exists_integer_median {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∃ m : ℤ, 2 * #(s.filter (m < f ·)) ≤ #s ∧ 2 * #(s.filter (f · < m)) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp, by simp⟩
  let T := (s.image f).filter fun t => #s ≤ 2 * #(s.filter (f · ≤ t))
  have hT : T.Nonempty := by
    refine ⟨(s.image f).max' (hs.image f), mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [filter_true_of_mem fun x hx => le_max' _ _ (mem_image_of_mem f hx)]
    omega
  have h_le_4108 := mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ?_, ?_⟩
  · have h := card_filter_add_card_filter_not (s := s) fun x => f x ≤ T.min' hT
    simp only [not_le] at h
    omega
  · by_cases hex : ∃ x ∈ s, f x < T.min' hT
    · let U := (s.filter (f · < T.min' hT)).image f
      have hU : U.Nonempty := by
        obtain ⟨x, hx, hlt⟩ := hex
        exact ⟨f x, mem_image_of_mem f (mem_filter.2 ⟨hx, hlt⟩)⟩
      obtain ⟨x, hx, hxt⟩ := mem_image.1 (U.max'_mem hU)
      have htm : U.max' hU < T.min' hT := hxt ▸ (mem_filter.1 hx).2
      have heq : s.filter (f · < T.min' hT) = s.filter (f · ≤ U.max' hU) :=
        filter_congr fun y hy => ⟨fun h => le_max' _ _ (mem_image_of_mem f (mem_filter.2 ⟨hy, h⟩)),
          fun h => lt_of_le_of_lt h htm⟩
      have hnot : ¬ #s ≤ 2 * #(s.filter (f · ≤ U.max' hU)) := fun h =>
        (not_le.2 htm) (T.min'_le _ (mem_filter.2 ⟨hxt ▸ mem_image_of_mem f (mem_filter.1 hx).1, h⟩))
      rw [heq]
      omega
    · push Not at hex
      rw [filter_false_of_mem fun x hx => not_lt.2 (hex x hx)]
      simp

private def finite_integer_aggregate {ι : Type} (s : Finset ι) (f : ι → ℤ) : ℤ := (exists_integer_median s f).choose

private lemma class_filter_congr {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) {x y : ι}
    (h : r.r x y) : finite_integer_aggregate (s.filter (r.r x ·)) f = finite_integer_aggregate (s.filter (r.r y ·)) f := by
  congr 1
  exact filter_congr fun z _ => ⟨fun hz => r.iseqv.trans (r.iseqv.symm h) hz, fun hz => r.iseqv.trans h hz⟩

private lemma fiber_median_deviation_bound {ι : Type} (s : Finset ι) (r : Setoid ι) (f : ι → ℤ) (l : Quotient r) (t : ℤ)
    (ht : t = 1 ∨ t = -1) :
    2 * (AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size (fun x => Quotient.mk r x = l ∧ 0 < t * (f x - finite_integer_aggregate (s.filter (r.r x ·)) f)) ≤
      (AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size fun x => Quotient.mk r x = l := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective l
  have h_mem_1036 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a) = s.filter (r.r a ·) :=
    filter_congr fun x _ => Quotient.eq.trans ⟨r.iseqv.symm, r.iseqv.symm⟩
  have h_loc_2669 : s.filter (fun x => Quotient.mk r x = Quotient.mk r a ∧
      0 < t * (f x - finite_integer_aggregate (s.filter (r.r x ·)) f)) =
      (s.filter (r.r a ·)).filter fun x => 0 < t * (f x - finite_integer_aggregate (s.filter (r.r a ·)) f) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, he, hp⟩
      have hr : r.r x a := Quotient.eq.1 he
      exact ⟨⟨hx, r.iseqv.symm hr⟩, by rwa [class_filter_congr s r f hr] at hp⟩
    · rintro ⟨⟨hx, hr⟩, hp⟩
      exact ⟨hx, Quotient.sound (r.iseqv.symm hr), by rwa [class_filter_congr s r f (r.iseqv.symm hr)]⟩
  have hm : 2 * #((s.filter (r.r a ·)).filter (finite_integer_aggregate (s.filter (r.r a ·)) f < f ·)) ≤ #(s.filter (r.r a ·)) ∧
      2 * #((s.filter (r.r a ·)).filter (f · < finite_integer_aggregate (s.filter (r.r a ·)) f)) ≤ #(s.filter (r.r a ·)) :=
    (exists_integer_median _ f).choose_spec
  have : 2 * #((s.filter (r.r a ·)).filter fun x => 0 < t * (f x - finite_integer_aggregate (s.filter (r.r a ·)) f)) ≤
      #(s.filter (r.r a ·)) := by
    rcases ht with rfl | rfl
    · simpa only [one_mul, sub_pos] using hm.1
    · simpa only [neg_one_mul, neg_pos, sub_neg] using hm.2
  rw [← h_loc_2669, ← h_mem_1036] at this
  have key := (Nat.cast_le (α := ℝ)).2 this
  push_cast at key
  rw [AdicLiftingConditions.component_size_eq_filter_ratio, AdicLiftingConditions.component_size_eq_filter_ratio, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  convert key

private lemma valuation_exponent_mul {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {a c : K} (ha : a ≠ 0)
    (hc : c ≠ 0) : valuation_pow_degree_le_of_total_degree_le q (a * c) = valuation_pow_degree_le_of_total_degree_le q a + valuation_pow_degree_le_of_total_degree_le q c := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hc)]
  ring

private lemma quotient_inf_kernel_eq_iff {ι δ : Type} (r : Setoid ι) (f : ι → δ) (x y : ι) :
    Quotient.mk (r ⊓ Setoid.ker f) x = Quotient.mk (r ⊓ Setoid.ker f) y ↔
      Quotient.mk r x = Quotient.mk r y ∧ f x = f y :=
  Quotient.eq.trans (Setoid.inf_iff_and.trans (and_congr Quotient.eq.symm Setoid.ker_def))

namespace RationalShadowApproximation
variable {K : Type} [Field K] [NumberField K] {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K}
  {σ : RationalShadowApproximation K}

private lemma mem_of_triple_support {ω : K × K × K} (h : ω ∈ (σ.exists_computable_theta_level B C).supp) : ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
  simpa [RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, mem_product] using h

private lemma product_filtration_bound : σ.exists_computable_theta_level B C = (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod ((AdicLiftingConditions.exists_uniform_eventual_bound B).witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound C)) := by
  simp only [RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, AdicLiftingConditions.witt_filtration_finset_prod, card_product, Nat.cast_mul, one_div, mul_inv]

private lemma gap_distribution_normalized (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : (σ.exists_computable_theta_level B C).adic_lifting_property :=
  AdicLiftingConditions.adic_bound_condition_of_nonempty (hA.product (hB.product hC))

private lemma projection_coloring_eq (τ : RationalShadowApproximation K) (f : RationalShadowApproximation K → ℝ) (h : τ.A' = σ.A') (eva_108 : σ.A'.Nonempty) :
    RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ {σ with A' := ∅} f = f τ := by
  simp only [RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average, h, card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by exact_mod_cast eva_108.card_pos.ne'), one_mul]

private lemma bit_information_left (hL : number_field_arithmetic_condition_2) {ε κ : ℝ} {R₀ : ℕ} (hst : σ.approximation_threshold P A B C ε κ R₀)
    (h_loc_13934 : (0 : K) ∉ C) (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) = 0 ∨
      ε * (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) <
        (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.1) σ.differential_lie_comparison_sigma := by
  obtain ⟨wed_100, -, -, hnc⟩ := hst
  have h_loc_7596 := gap_distribution_normalized wed_100.2.1 hB hC
  have hG := (hL (σ.exists_computable_theta_level B C) (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) (fun ω => bit ω.1) h_loc_7596).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hne_106, hle⟩ := hcon
  have h_le_3117 : σ.local_log_height P B C - RationalShadowApproximation.local_log_height P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.1) σ.differential_lie_comparison_sigma := by
    have h := AdicLiftingConditions.joint_information_difference_bound (σ.exists_computable_theta_level B C) (fun ω => ω.2.2) σ.differential_lie_comparison_sigma
      (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => bit ω.1)
      (fun ω hω ω' _ h => by
        simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq] at h
        obtain ⟨hc, hz, -, -⟩ := h
        have hc0 : ω.2.2 ≠ 0 := fun h0 => h_loc_13934 (by rw [← h0]; exact (mem_of_triple_support hω).2.2)
        rw [← hc] at hz
        exact congrArg bit (mul_right_cancel₀ hc0 hz))
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotient_inf_kernel_eq_iff] at h
        obtain ⟨hz, ⟨hl, hb⟩, hm⟩ := h
        simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotient_inf_kernel_eq_iff]
        exact ⟨hz, ⟨hl, hb⟩, hm⟩)
    rw [← h]
    show (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) σ.differential_lie_comparison_sigma -
      ((σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1, Quotient.mk σ.mu ω.2.2))) = _
    ring
  have h_loc_21441 : σ.wedge_derivative_formula P B C - RationalShadowApproximation.wedge_derivative_formula P B C {σ with lam := σ.lam ⊓ Setoid.ker bit} =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.1) (fun ω => Quotient.mk σ.lam ω.1) := by
    have h := AdicLiftingConditions.joint_information_difference_bound (σ.exists_computable_theta_level B C) (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
      (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) (fun ω => bit ω.1)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotient_inf_kernel_eq_iff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotient_inf_kernel_eq_iff]; exact h)
    rw [← h]
    show (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => Quotient.mk (σ.lam ⊓ Setoid.ker bit) ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))) = _
    ring
  apply hnc {σ with lam := σ.lam ⊓ Setoid.ker bit} {σ with A' := ∅}
  refine ⟨⟨wed_100, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, inf_le_left, le_rfl, le_rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [projection_coloring_eq (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl wed_100.2.1,
      projection_coloring_eq (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl wed_100.2.1, h_le_3117, h_loc_21441]
    exact hle
  · rw [projection_coloring_eq (σ := σ) {σ with lam := σ.lam ⊓ Setoid.ker bit} _ rfl wed_100.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hne_106)]

private lemma bit_information_right_dichotomy (hL : number_field_arithmetic_condition_2) {ε κ : ℝ} {R₀ : ℕ} (hε : 0 < ε) (hst : σ.approximation_threshold P A B C ε κ R₀)
    (hB : B.Nonempty) (hC : C.Nonempty) (bit : K → Prop) :
    (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) = 0 ∨
      ε * (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) <
        (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.2.2) σ.differential_lie_comparison_sigma := by
  obtain ⟨wed_100, -, -, hnc⟩ := hst
  have h_loc_7596 := gap_distribution_normalized wed_100.2.1 hB hC
  have hG := (hL (σ.exists_computable_theta_level B C) (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => bit ω.2.2)
    h_loc_7596).1
  by_contra hcon
  push Not at hcon
  obtain ⟨hne_106, hle⟩ := hcon
  have h_ne_zero_82 : RationalShadowApproximation.theta_value_entry_nonvanishing P A C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    refine ⟨wed_100.1, wed_100.2.1, fun a ha a' ha' c hc c' hc' h => ?_, fun a ha a' ha' c hc c' hc' hz hm => ?_,
      fun a ha a' ha' c hc hres => ?_⟩
    · have h' := Setoid.inf_iff_and.1 h
      exact Setoid.inf_iff_and.2 ⟨wed_100.2.2.1 a ha a' ha' c hc c' hc' h'.1, h'.2⟩
    · have hm' := Setoid.inf_iff_and.1 hm
      exact Setoid.inf_iff_and.2 ⟨wed_100.2.2.2.1 a ha a' ha' c hc c' hc' hz hm'.1, hm'.2⟩
    · exact Setoid.inf_iff_and.2 ⟨wed_100.2.2.2.2 a ha a' ha' c hc hres, (Setoid.ker_def.2 rfl : (Setoid.ker bit).r c c)⟩
  have h_le_3117 : σ.local_log_height P B C - RationalShadowApproximation.local_log_height P B C
      {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} =
      (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.2.2) σ.differential_lie_comparison_sigma := by
    have h := AdicLiftingConditions.joint_information_difference_bound (σ.exists_computable_theta_level B C) (fun ω => ω.2.2) σ.differential_lie_comparison_sigma
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))
      (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by
        simp only [Prod.mk.injEq, quotient_inf_kernel_eq_iff] at h
        obtain ⟨hz, hl, hm, hb⟩ := h
        simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq]
        exact ⟨⟨hz, hl, hm⟩, hb⟩)
      (fun ω _ ω' _ h => by
        simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq] at h
        obtain ⟨⟨hz, hl, hm⟩, hb⟩ := h
        simp only [Prod.mk.injEq, quotient_inf_kernel_eq_iff]
        exact ⟨hz, hl, hm, hb⟩)
    rw [← h]
    show (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) σ.differential_lie_comparison_sigma -
      ((σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2))) = _
    ring
  have h_loc_21441 : (σ.exists_computable_theta_level B C).joint_information (fun ω => bit ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
      σ.wedge_derivative_formula P B C - RationalShadowApproximation.wedge_derivative_formula P B C
        {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} := by
    have h := AdicLiftingConditions.joint_information_difference_bound (σ.exists_computable_theta_level B C) (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) (fun ω => bit ω.2.2)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; exact congrArg bit h.1)
      (fun ω _ ω' _ h => by simp only [quotient_inf_kernel_eq_iff] at h; simp only [Prod.mk.injEq]; exact h)
      (fun ω _ ω' _ h => by simp only [Prod.mk.injEq] at h; simp only [quotient_inf_kernel_eq_iff]; exact h)
    have hF := (hL (σ.exists_computable_theta_level B C) (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)) h_loc_7596).2.2.2.1
      (fun ω _ ω' _ h => Quotient.sound (Setoid.inf_iff_and.1 (Quotient.exact h)).1)
    show _ ≤ (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
      ((σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.2.2) (fun ω => Quotient.mk (σ.mu ⊓ Setoid.ker bit) ω.2.2) +
        (σ.exists_computable_theta_level B C).joint_information (fun ω => ω.1 * ω.2.2)
          (fun ω => Quotient.mk (σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)) (ω.1, ω.2.2)))
    linarith
  set τ : RationalShadowApproximation K :=
    {σ with mu := σ.mu ⊓ Setoid.ker bit, F := σ.F ⊓ Setoid.comap Prod.snd (Setoid.ker bit)} with hτ
  apply hnc τ {σ with A' := ∅}
  refine ⟨⟨h_ne_zero_82, Or.inl rfl, disjoint_empty_right _, union_empty _, ?_⟩, ?_, Or.inl ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨le_rfl, le_rfl, inf_le_left, inf_le_left⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · rw [projection_coloring_eq (σ := σ) τ _ rfl wed_100.2.1, projection_coloring_eq (σ := σ) τ _ rfl wed_100.2.1, h_le_3117]
    exact hle.trans (mul_le_mul_of_nonneg_left h_loc_21441 hε.le)
  · rw [projection_coloring_eq (σ := σ) τ _ rfl wed_100.2.1]
    linarith [lt_of_le_of_ne hG (Ne.symm hne_106)]

end RationalShadowApproximation

end Corollaries_1.SumProduct_1

namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset Real NumberField IsDedekindDomain
open scoped Classical

theorem dedekind_field_estimate_holds_2 : dedekind_field_estimate_5 := by
  intro ε κ κ₁ K₁ hε congruent_one_pow hκ₁ hK₁ hB R₀ K _ _ P A B C σ h_exists_12 h_ne_38 h_lt_478 h_loc_13934 hst q hq
  have hL : number_field_arithmetic_condition_2 := dedekind_field_condition_holds_3
  have hA := hst.1.2.1
  have hsA : ∑ a ∈ σ.A', (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').w a = 1 := (AdicLiftingConditions.adic_bound_condition_of_nonempty hA).2
  have hsB : ∑ b ∈ B, (AdicLiftingConditions.exists_uniform_eventual_bound B).w b = 1 := (AdicLiftingConditions.adic_bound_condition_of_nonempty h_exists_12).2
  have h_loc_11455 := RationalShadowApproximation.product_filtration_bound (σ := σ) (B := B) (C := C)
  set μ₂ := (AdicLiftingConditions.exists_uniform_eventual_bound B).witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound C) with hμ₂
  have h_loc_23228 : μ₂.adic_lifting_property := AdicLiftingConditions.adic_lifting_product (AdicLiftingConditions.adic_bound_condition_of_nonempty h_exists_12) (AdicLiftingConditions.adic_bound_condition_of_nonempty h_ne_38)
  set h_loc_19909 : K → ℤ := fun a => finite_integer_aggregate (σ.A'.filter (σ.lam.r a ·)) (valuation_pow_degree_le_of_total_degree_le q) with h_arg_1967
  set h_loc_6090 : K → ℤ := fun c => finite_integer_aggregate (C.filter (σ.mu.r c ·)) (valuation_pow_degree_le_of_total_degree_le q) with h_arg_3367
  have h_loc_2487 : ∀ (l : Quotient σ.lam) (s : ℤ), s = 1 ∨ s = -1 →
      2 * (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').analytic_component_size (fun a => Quotient.mk σ.lam a = l ∧ 0 < s * (valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a)) ≤
        (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').analytic_component_size fun a => Quotient.mk σ.lam a = l :=
    fun l s hs => fiber_median_deviation_bound σ.A' σ.lam (valuation_pow_degree_le_of_total_degree_le q) l s hs
  have h_loc_11855 : ∀ (l : Quotient σ.mu) (s : ℤ), s = 1 ∨ s = -1 →
      2 * μ₂.analytic_component_size (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2)) ≤
        μ₂.analytic_component_size fun p => Quotient.mk σ.mu p.2 = l := by
    intro l s hs
    have e₁ : μ₂.analytic_component_size (fun p => Quotient.mk σ.mu p.2 = l ∧ 0 < s * (valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2)) =
        (AdicLiftingConditions.exists_uniform_eventual_bound C).analytic_component_size fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuation_pow_degree_le_of_total_degree_le q c - h_loc_6090 c) :=
      AdicLiftingConditions.prod_component_size_snd _ _ hsB fun c => Quotient.mk σ.mu c = l ∧ 0 < s * (valuation_pow_degree_le_of_total_degree_le q c - h_loc_6090 c)
    have e₂ : μ₂.analytic_component_size (fun p => Quotient.mk σ.mu p.2 = l) = (AdicLiftingConditions.exists_uniform_eventual_bound C).analytic_component_size fun c => Quotient.mk σ.mu c = l :=
      AdicLiftingConditions.prod_component_size_snd _ _ hsB fun c => Quotient.mk σ.mu c = l
    rw [e₁, e₂]
    exact fiber_median_deviation_bound C σ.mu (valuation_pow_degree_le_of_total_degree_le q) l s hs
  have eva_108 : ∀ x ∈ σ.A', x ≠ 0 := fun x hx h0 => h_lt_478 (by rw [← h0]; exact hst.1.1 hx)
  have h_exists_87 : ∀ x ∈ C, x ≠ 0 := fun x hx h0 => h_loc_13934 (by rw [← h0]; exact hx)
  have dif_105 : ((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod μ₂).observable_dependence σ.differential_lie_comparison_sigma
      (fun ω => (Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2, valuation_pow_degree_le_of_total_degree_le q ω.1 - h_loc_19909 ω.1 +
          (valuation_pow_degree_le_of_total_degree_le q ω.2.2 - h_loc_6090 ω.2.2))) := by
    rw [← h_loc_11455]
    intro ω hω ω' h_loc_10146 h
    obtain ⟨ha, -, hc⟩ := RationalShadowApproximation.mem_of_triple_support hω
    obtain ⟨ha', -, hc'⟩ := RationalShadowApproximation.mem_of_triple_support h_loc_10146
    simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq] at h
    obtain ⟨hz, hl, hm⟩ := h
    have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le q ω.1 + valuation_pow_degree_le_of_total_degree_le q ω.2.2 = valuation_pow_degree_le_of_total_degree_le q ω'.1 + valuation_pow_degree_le_of_total_degree_le q ω'.2.2 := by
      rw [← valuation_exponent_mul q (eva_108 _ ha) (h_exists_87 _ hc), ← valuation_exponent_mul q (eva_108 _ ha') (h_exists_87 _ hc'), hz]
    have parabolic_automorphism_of_scale : h_loc_19909 ω.1 = h_loc_19909 ω'.1 := class_filter_congr σ.A' σ.lam (valuation_pow_degree_le_of_total_degree_le q) (Quotient.exact hl)
    have parabolic_automorphism_and_mul_inv : h_loc_6090 ω.2.2 = h_loc_6090 ω'.2.2 := class_filter_congr C σ.mu (valuation_pow_degree_le_of_total_degree_le q) (Quotient.exact hm)
    simp only [Prod.mk.injEq]
    refine ⟨hl, hm, ?_⟩
    rw [parabolic_automorphism_of_scale, parabolic_automorphism_and_mul_inv]
    linarith
  have h_loc_8960 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').joint_information (fun a => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) = 0 ∨
        ε * (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').joint_information (fun a => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a) : ℤ) : ℝ))
          (fun a => Quotient.mk σ.lam a) <
          ((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod μ₂).joint_information (fun ω => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q ω.1 - h_loc_19909 ω.1) : ℤ) : ℝ)) σ.differential_lie_comparison_sigma := by
    intro s ρ _ _
    have h := RationalShadowApproximation.bit_information_left hL hst h_loc_13934 h_exists_12 h_ne_38 fun a => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a) : ℤ) : ℝ)
    have e₁ : (σ.exists_computable_theta_level B C).joint_information (fun ω => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q ω.1 - h_loc_19909 ω.1) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.lam ω.1) = (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').joint_information
          (fun a => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a) : ℤ) : ℝ)) (fun a => Quotient.mk σ.lam a) := by
      rw [h_loc_11455]
      exact AdicLiftingConditions.joint_information_prod_fst (AdicLiftingConditions.exists_uniform_eventual_bound σ.A') μ₂ h_loc_23228.2 (fun a => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a) : ℤ) : ℝ))
        (fun a => Quotient.mk σ.lam a)
    rw [e₁, h_loc_11455] at h
    exact h
  have h_loc_18814 : ∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
      μ₂.joint_information (fun p => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) = 0 ∨
        ε * μ₂.joint_information (fun p => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) <
          ((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod μ₂).joint_information
            (fun ω => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q ω.2.2 - h_loc_6090 ω.2.2) : ℤ) : ℝ)) σ.differential_lie_comparison_sigma := by
    intro s ρ _ _
    have h := RationalShadowApproximation.bit_information_right_dichotomy hL hε hst h_exists_12 h_ne_38 fun c => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q c - h_loc_6090 c) : ℤ) : ℝ)
    have e₁ : (σ.exists_computable_theta_level B C).joint_information (fun ω => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q ω.2.2 - h_loc_6090 ω.2.2) : ℤ) : ℝ))
        (fun ω => Quotient.mk σ.mu ω.2.2) = μ₂.joint_information
          (fun p => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2) : ℤ) : ℝ)) (fun p => Quotient.mk σ.mu p.2) := by
      rw [h_loc_11455]
      exact AdicLiftingConditions.joint_information_middle_projection (AdicLiftingConditions.exists_uniform_eventual_bound σ.A') μ₂ hsA (fun p => ρ < ((s * (valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2) : ℤ) : ℝ))
        (fun p => Quotient.mk σ.mu p.2)
    rw [e₁, h_loc_11455] at h
    exact h
  rcases hB (AdicLiftingConditions.exists_uniform_eventual_bound σ.A') μ₂ (fun a => valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a) (fun a => Quotient.mk σ.lam a)
      (fun p => valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2) (fun p => Quotient.mk σ.mu p.2) σ.differential_lie_comparison_sigma (AdicLiftingConditions.adic_bound_condition_of_nonempty hA) h_loc_23228
      h_loc_2487 h_loc_11855 dif_105 h_loc_8960 h_loc_18814 with house_zero_2 | ⟨Δ, hΔ, h_mem_832, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩
  · exfalso
    have hpos : ∀ ω ∈ ((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod μ₂).supp, 0 < ((AdicLiftingConditions.exists_uniform_eventual_bound σ.A').witt_filtration_finset_prod μ₂).w ω := fun ω _ =>
      mul_pos (one_div_pos.2 (by exact_mod_cast hA.card_pos))
        (mul_pos (one_div_pos.2 (by exact_mod_cast h_exists_12.card_pos)) (one_div_pos.2 (by exact_mod_cast h_ne_38.card_pos)))
    have szp_100 := AdicLiftingConditions.holds_on_support_of_mass_one (AdicLiftingConditions.adic_lifting_product (AdicLiftingConditions.adic_bound_condition_of_nonempty hA) h_loc_23228) hpos house_zero_2
    obtain ⟨b, hb⟩ := h_exists_12
    obtain ⟨c₀, hc₀⟩ := h_ne_38
    obtain ⟨a₀, ha₀⟩ := hA
    have h_loc_2332 : ∀ a ∈ σ.A', valuation_pow_degree_le_of_total_degree_le q a = h_loc_19909 a := fun a ha => by
      have h : valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a = 0 :=
        (szp_100 (a, b, c₀) (show (a, b, c₀) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc₀⟩⟩)).1
      omega
    have h_exists_169 : ∀ c ∈ C, valuation_pow_degree_le_of_total_degree_le q c = h_loc_6090 c := fun c hc => by
      have h : valuation_pow_degree_le_of_total_degree_le q c - h_loc_6090 c = 0 :=
        (szp_100 (a₀, b, c) (show (a₀, b, c) ∈ σ.A' ×ˢ (B ×ˢ C) from mem_product.2 ⟨ha₀, mem_product.2 ⟨hb, hc⟩⟩)).2
      omega
    simp only [RationalShadowApproximation.exceptional_prime_set, mem_filter] at hq
    rcases hq.2 with h | h
    · exact h fun a ha a' ha' hr => by
        rw [h_loc_2332 a ha, h_loc_2332 a' ha']
        exact class_filter_congr σ.A' σ.lam (valuation_pow_degree_le_of_total_degree_le q) hr
    · exact h fun c hc c' hc' hr => by
        rw [h_exists_169 c hc, h_exists_169 c' hc']
        exact class_filter_congr C σ.mu (valuation_pow_degree_le_of_total_degree_le q) hr
  · refine ⟨Δ, h_loc_6090, hΔ, fun c _ c' _ h => class_filter_congr C σ.mu (valuation_pow_degree_le_of_total_degree_le q) h, ?_, ?_⟩
    · have e : (σ.exists_computable_theta_level B C).adic_integral (fun ω => |(valuation_pow_degree_le_of_total_degree_le q ω.2.2 : ℝ) - (h_loc_6090 ω.2.2 : ℝ)|) =
          μ₂.adic_integral fun p => |((valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2 : ℤ) : ℝ)| := by
        rw [h_loc_11455]
        refine (AdicLiftingConditions.integral_prod_snd (AdicLiftingConditions.exists_uniform_eventual_bound σ.A') μ₂ hsA fun p => |(valuation_pow_degree_le_of_total_degree_le q p.2 : ℝ) - (h_loc_6090 p.2 : ℝ)|).trans ?_
        push_cast
        rfl
      have h_loc_24386 : 0 ≤ (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').adic_integral fun a => |((valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a : ℤ) : ℝ)| :=
        AdicLiftingConditions.integral_nonneg_1 (AdicLiftingConditions.adic_bound_condition_of_nonempty hA) fun _ => abs_nonneg _
      have h_le_873 : (AdicLiftingConditions.exists_uniform_eventual_bound σ.A').adic_integral (fun a => |((valuation_pow_degree_le_of_total_degree_le q a - h_loc_19909 a : ℤ) : ℝ)|) +
          μ₂.adic_integral (fun p => |((valuation_pow_degree_le_of_total_degree_le q p.2 - h_loc_6090 p.2 : ℤ) : ℝ)|) ≤ K₁ * Δ := parabolic_lie_automorphism_exp_of_nilpotent_ad
      rw [e]
      linarith
    · rw [h_loc_11455]
      refine h_mem_832.trans (le_of_eq (AdicLiftingConditions.event_mass_congr _ fun p hp => ?_))
      have hw : σ.differential_lie_comparison_sigma p.1 = σ.differential_lie_comparison_sigma p.2 := by simp only [AdicLiftingConditions.nonempty_limit_model_reindex, mem_filter] at hp; exact hp.2
      have hm : h_loc_6090 p.1.2.2 = h_loc_6090 p.2.2.2 :=
        class_filter_congr C σ.mu (valuation_pow_degree_le_of_total_degree_le q) (Quotient.exact (congrArg (fun w => w.2.2) hw))
      show (Δ : ℤ) ≤ |valuation_pow_degree_le_of_total_degree_le q p.1.2.2 - h_loc_6090 p.1.2.2 - (valuation_pow_degree_le_of_total_degree_le q p.2.2.2 - h_loc_6090 p.2.2.2)| ↔ _
      rw [hm, sub_sub_sub_cancel_right]

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
