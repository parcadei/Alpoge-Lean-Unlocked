import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1

section value
variable {R : Type} [CommRing R]

private lemma finite_support_negative_coeff_mul_2 (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ))).Finite := by
  refine (Set.finite_Iic (-z.order).toNat).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by have := Int.self_le_toNat (-z.order); omega))

private lemma finite_support_negative_coeff_mul_1 (p : ℕ → R) (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ)) * p l).Finite :=
  (finite_support_negative_coeff_mul_2 z).subset (Function.support_mul_subset_left _ _)

private lemma value_derivation_add (p : ℕ → R) (u v : R⸨X⸩) : value_1 p (u + v) = value_1 p u + value_1 p v := by
  unfold value_1
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (finite_support_negative_coeff_mul_1 p u) (finite_support_negative_coeff_mul_1 p v)

private lemma value_smul_of_weighted_homogeneous (p : ℕ → R) (r : R) (u : R⸨X⸩) : value_1 p (r • u) = r * value_1 p u := by
  unfold value_1
  rw [mul_finsum' _ _ (finite_support_negative_coeff_mul_1 p u)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private lemma map_bivariate_value {S : Type} [CommRing S] (φ : R →+* S) (p : ℕ → R) (z : R⸨X⸩) :
    φ (value_1 p z) = value_1 (φ ∘ p) (z.map φ) := by
  unfold value_1
  rw [show φ (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) = φ.toAddMonoidHom (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) from rfl,
    AddMonoidHom.map_finsum _ (finite_support_negative_coeff_mul_1 p z)]
  simp

end value

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {g : ℕ}

private def evaluate_pluriform (p : ℕ → K) : O⸨X⸩ →ₗ[O] K where
  toFun z := value_1 p (z.map (algebraMap O K))
  map_add' u v := by
    rw [← value_derivation_add]; congr 1; ext n; simp
  map_smul' c u := by
    rw [RingHom.id_apply, Algebra.smul_def, ← value_smul_of_weighted_homogeneous]; congr 1; ext n; simp [Algebra.smul_def]

private lemma series_value_eq_value_map (p : ℕ → K) (z : O⸨X⸩) :
    evaluate_pluriform p z = value_1 p (z.map (algebraMap O K)) := rfl

private lemma laurent_series_map_mul (u v : O⸨X⸩) :
    (u * v).map (algebraMap O K) = u.map (algebraMap O K) * v.map (algebraMap O K) :=
  HahnSeries.map_mul (algebraMap O K).toNonUnitalRingHom

private lemma ring_subset_span_gap_basis (D : FixedPairDecomposition O g) (hD : D.theta_value_entry_nonvanishing) :
    (D.ring : Set O⸨X⸩) ⊆ Submodule.span O (Set.range D.f) := by
  have hmul : ∀ x y : O⸨X⸩, x ∈ Submodule.span O (Set.range D.f) → y ∈ Submodule.span O (Set.range D.f) →
      x * y ∈ Submodule.span O (Set.range D.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hD.mul i j
      | zero => simp
      | add u v _ _ hu wed_100 => rw [mul_add]; exact Submodule.add_mem _ hu wed_100
      | smul r u _ hu =>
        rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
        exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add u v _ _ hu wed_100 => rw [add_mul]; exact Submodule.add_mem _ hu wed_100
    | smul r u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]
      exact Submodule.smul_mem _ _ hu
  have bounded_field_representation_one : (1 : O⸨X⸩) ∈ Submodule.span O (Set.range D.f) :=
    hD.one ▸ Submodule.subset_span ⟨0, rfl⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r bounded_field_representation_one
    rw [← HahnSeries.C_mul_eq_smul, mul_one] at h
    have e : algebraMap O O⸨X⸩ r = HahnSeries.C r := by rw [HahnSeries.algebraMap_apply']; simp
    rw [SetLike.mem_coe, e]
    exact h
  | add u v _ _ hu wed_100 => exact Submodule.add_mem _ hu wed_100
  | mul u v _ _ hu wed_100 => exact hmul u v hu wed_100

private lemma coeff_sum_eq_of_not_mem_gaps (D : FixedPairDecomposition O g) (hD : D.theta_value_entry_nonvanishing) (c : ℕ →₀ O) {i : ℕ} (hi : i ∉ D.card_mul_error_le) :
    (c.sum fun l r => r • D.f l).coeff (-(i : ℤ)) = c i := by
  rw [Finsupp.sum, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hD.exists_optimal_coeff_minor i hi i hi]; simp
  · intro l _ hli
    by_cases hl : l ∈ D.card_mul_error_le
    · simp [hD.zero l hl]
    · rw [hD.exists_optimal_coeff_minor l hl i hi]; simp [Ne.symm hli]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

private lemma mem_span_of_coeff_vanishing (D : FixedPairDecomposition O g) (hD : D.theta_value_entry_nonvanishing) {z : O⸨X⸩} (hz : z ∈ Submodule.span O (Set.range D.f))
    {j : ℕ} (hj : 2 * g ≤ j) (h : ∀ i, j ≤ i → z.coeff (-(i : ℤ)) = 0) :
    z ∈ Submodule.span O (D.f '' Set.Iio j) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · have hg : l ∉ D.card_mul_error_le := fun hg => by have := (hD.range l hg).2; omega
    have := h l (not_lt.mp hl)
    rw [coeff_sum_eq_of_not_mem_gaps D hD c hg] at this
    simp [this]

private lemma laurent_pole_order_and_leading_coeff [Nontrivial O] {k : ℕ} {y : O⸨X⸩} (hy : laurent_series_condition k y) :
    y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have eva_108 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have hle := HahnSeries.order_le_of_coeff_ne_zero eva_108
  have has_independent_restrictions : -(k : ℤ) ≤ y.order := by
    by_contra h'
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero eva_108))
      (hy.2 _ (not_le.mp h'))
  have ho : y.order = -(k : ℤ) := le_antisymm hle has_independent_restrictions
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hy.1]⟩

private lemma laurent_series_condition_mul [Nontrivial O] {k m : ℕ} {y w : O⸨X⸩} (hy : laurent_series_condition k y) (hw : laurent_series_condition m w) :
    laurent_series_condition (k + m) (y * w) := by
  obtain ⟨hyo, uniform_points_of_field_descent⟩ := laurent_pole_order_and_leading_coeff hy
  obtain ⟨hwo, hwl⟩ := laurent_pole_order_and_leading_coeff hw
  have h1 : y.leadingCoeff * w.leadingCoeff ≠ 0 := by rw [uniform_points_of_field_descent, hwl, one_mul]; exact one_ne_zero
  have ho := HahnSeries.order_mul_of_ne_zero h1
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho, hyo, hwo]; push_cast at hn ⊢; omega)⟩
  have := HahnSeries.coeff_mul_order_add_order y w
  rw [hyo, hwo, uniform_points_of_field_descent, hwl, one_mul] at this
  push_cast
  rwa [neg_add]

private lemma laurent_condition_of_not_mem (D : FixedPairDecomposition O g) (hD : D.theta_value_entry_nonvanishing) {k : ℕ} (hk : 2 * g ≤ k) : laurent_series_condition k (D.f k) := by
  have hg : ∀ i, 2 * g ≤ i → i ∉ D.card_mul_error_le := fun i hi hg => by have := (hD.range i hg).2; omega
  refine ⟨by rw [hD.exists_optimal_coeff_minor k (hg k hk) k (hg k hk)]; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [hD.exists_optimal_coeff_minor k (hg k hk) i (hg i (by omega))]
  simp only [ite_eq_right_iff]
  omega

theorem integral_submodule_criterion_2 : abstract_condition := by
  intro _ _ O K _ _ _ _ _ _ g a D p y hD hP ha hy h_monic_17 com_102
  classical
  set φ := algebraMap O K
  have hinj : Function.Injective φ := IsFractionRing.injective O K
  have hf : ∀ l, evaluate_pluriform p (D.f l) = p l := by
    intro l
    have h1 : (D.map φ).f 0 = 1 := by
      show (D.f 0).map φ = 1
      rw [hD.one]; ext n; simp [HahnSeries.coeff_one, apply_ite φ]
    have := hP.2.2 l 0
    rw [hP.1, mul_one, h1, mul_one] at this
    rw [series_value_eq_value_map, this]; rfl
  have hff : ∀ l k, evaluate_pluriform p (D.f l * D.f k) = p l * p k := by
    intro l k
    rw [series_value_eq_value_map, laurent_series_map_mul, hP.2.2 l k]; rfl
  have h_mem_2447 : ∀ k, ∀ z ∈ Submodule.span O (Set.range D.f), evaluate_pluriform p (z * D.f k) = evaluate_pluriform p z * p k := by
    intro k z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; rw [hff, hf]
    | zero => simp
    | add u v _ _ hu wed_100 => rw [add_mul, map_add, map_add, hu, wed_100, add_mul]
    | smul r u _ hu =>
      have e : r • u * D.f k = r • (u * D.f k) := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]
      rw [e, map_smul, map_smul, hu, smul_mul_assoc]
  have hlo_136 : ∀ s : Set ℕ, ∀ z ∈ Submodule.span O (D.f '' s),
      evaluate_pluriform p z ∈ Submodule.span O (p '' s) := by
    intro s z hz
    have := Submodule.mem_map_of_mem (f := evaluate_pluriform p) hz
    rw [Submodule.map_span, Set.image_image] at this
    simpa only [hf] using this
  obtain ⟨o, ho⟩ := com_102
  have h_loc_329 := ring_subset_span_gap_basis D hD hy
  have hy' : evaluate_pluriform p y = φ o := ho.symm
  set m := a + 2 * g
  set N := Submodule.span O (p '' Set.Iio m)
  have szp_100 : ∀ j, p j ∈ N := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < m
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      have hk : 2 * g ≤ j - a := by omega
      have hmono := laurent_series_condition_mul h_monic_17 (laurent_condition_of_not_mem D hD hk)
      rw [show a + (j - a) = j by omega] at hmono
      have h_loc_7991 := laurent_condition_of_not_mem D hD (show 2 * g ≤ j by omega)
      set z := D.f j - y * D.f (j - a)
      have hz : z ∈ Submodule.span O (Set.range D.f) :=
        Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
          (ring_subset_span_gap_basis D hD (Subalgebra.mul_mem _ hy (Algebra.subset_adjoin ⟨j - a, rfl⟩)))
      have hz' : z ∈ Submodule.span O (D.f '' Set.Iio j) := by
        refine mem_span_of_coeff_vanishing D hD hz (by omega) fun i hi => ?_
        rcases hi.lt_or_eq with hi | rfl
        · rw [HahnSeries.coeff_sub, h_loc_7991.2 _ (by omega), hmono.2 _ (by omega), sub_zero]
        · rw [HahnSeries.coeff_sub, h_loc_7991.1, hmono.1, sub_self]
      have hle : Submodule.span O (p '' Set.Iio j) ≤ N :=
        Submodule.span_le.mpr (by rintro _ ⟨l, hl, rfl⟩; exact ih l hl)
      have e : p j = evaluate_pluriform p z + o • p (j - a) := by
        rw [map_sub, hf, mul_comm y, ← mul_comm, h_mem_2447 _ y h_loc_329, hy', Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.add_mem _ (hle (hlo_136 _ z hz')) (Submodule.smul_mem _ _ (ih _ (by omega)))
  have hrange : Submodule.span O (Set.range p) ≤ N :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact szp_100 l)
  have h_loc_9197 : ∀ j, ∀ x ∈ N, p j • x ∈ N := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, _, rfl⟩ := hx
      rw [smul_eq_mul, ← hff]
      have h := hlo_136 Set.univ _ (show D.f j * D.f l ∈ Submodule.span O (D.f '' Set.univ) by
        rw [Set.image_univ]; exact ring_subset_span_gap_basis D hD (Subalgebra.mul_mem _
          (Algebra.subset_adjoin ⟨j, rfl⟩) (Algebra.subset_adjoin ⟨l, rfl⟩)))
      rw [Set.image_univ] at h
      exact hrange h
    | zero => simp
    | add u v _ _ hu wed_100 => rw [smul_add]; exact Submodule.add_mem _ hu wed_100
    | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ _ hu
  have hint : ∀ j, IsIntegral O (p j) := by
    intro j
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span ((Set.finite_Iio m).image p)) (p j) (h_loc_9197 j)
    intro hbot
    have h0 : p 0 ∈ N := szp_100 0
    rw [hbot, Submodule.mem_bot, hP.1] at h0
    exact one_ne_zero h0
  choose p₀ hp₀ using fun j => IsIntegrallyClosed.isIntegral_iff.mp (hint j)
  have hp : φ ∘ p₀ = p := funext hp₀
  refine ⟨p₀, ⟨hinj ?_, fun j hj => hinj ?_, fun a' b' => hinj ?_⟩, hp⟩
  · rw [hp₀, hP.1, map_one]
  · rw [hp₀, hP.2.1 j hj, map_zero]
  · rw [map_mul, hp₀, hp₀, map_bivariate_value, hp, hP.2.2 a' b', laurent_series_map_mul]; rfl

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
