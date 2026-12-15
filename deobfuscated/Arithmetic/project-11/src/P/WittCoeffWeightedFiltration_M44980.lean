import P.PolynomialHeightCondition_M54303
import Q.ArithmeticAction_M31110
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def prime_family_weight (f : ι → ℤ) (v : RelationTerm dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem weight_neg_family (f : ι → ℤ) (a : Mat_100 dep) :
    Finsupp.weight (prime_family_weight p (-f)) a = -Finsupp.weight (prime_family_weight p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, prime_family_weight, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem weight_indicator_eq_sum [DecidableEq ι] (T : Finset ι) (a : Mat_100 dep) :
    Finsupp.weight (prime_family_weight p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (exists_ring_maps_with_nilpotent_images p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [exists_ring_maps_with_nilpotent_images]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [exists_ring_maps_with_nilpotent_images, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [exists_ring_maps_with_nilpotent_images, prime_family_weight, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem normalized_weight_eq_scaled_weight [Fact p.Prime] {n : ℕ} (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (prime_family_weight p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [support_partial_degree_add, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, Pi.one_apply, one_mul, exists_monic_division_degree_bound, prime_family_weight, nsmul_eq_mul]
    push_cast
    ring

private theorem weight_eq_zero_of_mem_support [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : Mat_100
    dep}
    (ha : Finsupp.weight (prime_family_weight p f) a ≤ 0) {v : RelationTerm dep} (wed_100 : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 wed_100)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (prime_family_weight p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • prime_family_weight p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) wed_100
    simpa [nsmul_eq_mul, prime_family_weight] using this
  by_contra eva_108
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm eva_108)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem witt_coeff_weighted_filtration [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (prime_family_weight (dep := dep) p f)) (f l) m (exists_universal_support_polynomial p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (exists_universal_support_polynomial p dep K l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm dep) := dite_eq_left hj
    rw [h]
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (prime_family_weight p f) _
  · have h0 : (exists_universal_support_polynomial p dep K l).coeff j = 0 := by simp [exists_universal_support_polynomial, hj]
    rw [h0]
    exact zero_mem _

private theorem weighted_filtration_coeff_condition [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (prime_family_weight (dep := dep) p f)) 0 m (WittVector.map (C : K →+* Pol_101 K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _

private theorem witt_negative_weight_bound [Fact p.Prime] {x : WittVector p (Pol_101 K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (prime_family_weight p f)) γ m x)
    {γ' : ℤ} (h₂ : MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (prime_family_weight p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : Mat_100 dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (prime_family_weight p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (h₁ j hj) a ha
  have e₂ := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (h₂ j hj) a ha
  rw [weight_neg_family] at e₂
  linarith

private theorem witt_transform_coeff_condition [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : MultivariatePolynomial_2.witt_coefficient_condition Φ s m y) (n : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (s * ((n - 1 : ℕ) : ℤ)) m (witt_vector_transform p n y) := by
  have ht : MultivariatePolynomial_2.witt_coefficient_condition Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (by simpa using hy 0 (Nat.zero_le m))
  have wed_100 : MultivariatePolynomial_2.witt_coefficient_condition Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.exi_106
  unfold witt_vector_transform
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ((ht.pow _).mul (wed_100.pow _)).ideal_morphism_transport ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem witt_sum_filtration_bound [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (prime_family_weight p f)) γ m
      (∑ b, WittVector.map (C : K →+* Pol_101 K fun _ : ι => n) (c b) * exists_universal_support_polynomial p (fun _ : ι => n) K (l b)) :=
  MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun b _ =>
    ((weighted_filtration_coeff_condition f (c b) m).mul (witt_coeff_weighted_filtration f (l b) m)).ideal_morphism_transport (by
        rw [hf, zero_add])

theorem prime_finite_index_property : polynomial_height_condition_59 := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v wed_100
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := witt_sum_filtration_bound (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
    rw [zero_mul] at hw
    have h0 := weight_eq_zero_of_mem_support hg hw wed_100
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := witt_sum_filtration_bound (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := witt_sum_filtration_bound (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := witt_negative_weight_bound h₁ h₂ rfl le_rfl ha
    rw [normalized_weight_eq_scaled_weight, hw]
    push_cast
    ring

private theorem prime_generator_mem_filtration [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (prime_family_weight p f)) (f 0 * m + f i.succ) m (polynomial_atlas_witt_coordinate_lift p K m N i) :=
  ((witt_transform_coeff_condition (witt_coeff_weighted_filtration (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (witt_coeff_weighted_filtration f i.succ m)).ideal_morphism_transport (by simp)

theorem prime_field_polynomial_property_1 : polynomial_growth_condition_9 := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (exists_ring_maps_with_nilpotent_images p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := prime_generator_mem_filtration (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := prime_generator_mem_filtration (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := witt_negative_weight_bound h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [weight_indicator_eq_sum, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem witt_weighted_sum_bound [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K (prime_family_weight p f)) (f u) m
      (exists_universal_support_polynomial p (fun _ : ι => n) K u - exists_universal_support_polynomial p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* Pol_101 K fun _ : ι => n) (c k) * exists_universal_support_polynomial p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (witt_coeff_weighted_filtration f u m).add (MultivariatePolynomial_2.witt_coefficient_condition.exi_106 (((witt_coeff_weighted_filtration f e m).mul
    (witt_sum_filtration_bound (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).ideal_morphism_transport (by ring)))

theorem prime_field_extension_property : multivariate_polynomial_relation_condition_1 := by
  intro p _ K _ ι _ n N c u e y h_loc_5603 hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (exists_ring_maps_with_nilpotent_images p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := witt_weighted_sum_bound (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := witt_weighted_sum_bound (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← weight_indicator_eq_sum]
    exact witt_negative_weight_bound h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v wed_100 => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have h_le_5357 : u ∈ A := Finset.mem_insert_self _ _
    have h_mem_1801 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := witt_weighted_sum_bound (n := n) c u e y g
      (fun k => by simp only [g, if_pos h_le_5357, if_pos h_mem_1801, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
    simp only [g, if_pos h_le_5357, zero_mul] at hw
    have h0 := weight_eq_zero_of_mem_support hg hw wed_100
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair h_loc_5603, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨h_loc_5603.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end ExplicitBounds_1.EffectiveSubspace_1
