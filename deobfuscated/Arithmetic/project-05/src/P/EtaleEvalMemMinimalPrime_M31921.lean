module
public import P.ExistsIntegralTraceDenominator_M82638
public import P.ResidueCongrMul_M79188
public import P.FinitePlaceSumLe_M83490

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
open NumberField MvPolynomial w_arith.V

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

open Classical in
def homogeneous_coefficient_set {n : ℕ} (ω : HomogeneousCoefficientSystem ρ) (lam : Fin n → Fin ω.g → k) : Finset k :=
  Finset.univ.image (fun p : Fin n × Fin ω.g => lam p.1 p.2) ∪
    Finset.univ.biUnion fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c p.1 p.2.1 p.2.2).support.image fun m => (ω.c p.1 p.2.1 p.2.2).coeff m

open Classical in
def fin_105 {n : ℕ} (ω : HomogeneousCoefficientSystem ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) : Finset K :=
  Finset.univ.image ξ ∪ Finset.univ.image (fun p : Fin (r + 1) × Fin (r + 1) => ξ p.1 / ξ p.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) => thr_101 ξ p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin n × Fin (r + 1) =>
      homogeneous_coordinate_coeff ω lam ξ p.1 p.2.1 p.2.2.1 p.2.2.2)

def homogeneous_coefficient_bound (ω : HomogeneousCoefficientSystem ρ) (R : ℕ) : ℝ :=
  1 + 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2

def eva_106 (Φ : ω.GeneratingPointData o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def gen_100 (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmented_coordinate_array ω lam ξ b β (J m) (τ m)) *
      eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m))

private theorem exists_nonzero_max_abs (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  classical
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' analytic_polynomial_condition_of_special_linear).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

section branch_index_type

open Classical

variable (ω) (ξ) {n : ℕ} (lam : Fin n → Fin ω.g → k)

private theorem coeff_mem_of_mem_span (l : Fin (r + 1)) : ξ l ∈ fin_105 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem ξ (Finset.mem_univ l))))

private theorem mem_analytic_algebra_of_monic_mul (l b : Fin (r + 1)) : ξ l / ξ b ∈ fin_105 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(l, b), Finset.mem_univ _, rfl⟩)))

private theorem symbol_coeff_mem_moment_submodule (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    thr_101 ξ b β l ∈ fin_105 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩))

private theorem homogeneous_coordinate_coeff_mem (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    homogeneous_coordinate_coeff ω lam ξ b β j l ∈ fin_105 ω lam ξ :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, j, l), Finset.mem_univ _, rfl⟩)

private theorem scalar_mem_theta_gen (j : Fin n) (a : Fin ω.g) : lam j a ∈ homogeneous_coefficient_set ω lam :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, a), Finset.mem_univ _, rfl⟩)

private theorem etale_eval_mem_minimal_prime {a : Fin ω.g} {b l : Fin (r + 1)} {m : Fin (r + 1) →₀ ℕ}
    (hm : m ∈ (ω.c a b l).support) :
    (ω.c a b l).coeff m ∈ homogeneous_coefficient_set ω lam :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)

private theorem augmented_entry_cases (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    augmented_coordinate_array ω lam ξ b β i t = 1 ∨ augmented_coordinate_array ω lam ξ b β i t = 0 ∨
      ∃ j l, augmented_coordinate_array ω lam ξ b β i t = homogeneous_coordinate_coeff ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [augmented_coordinate_array])
  · exact Or.inr (Or.inl (by simp [augmented_coordinate_array]))
  · exact Or.inr (Or.inl (by simp [augmented_coordinate_array]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [augmented_coordinate_array]⟩)

end branch_index_type

section Values

open Classical

variable {n : ℕ} {lam : Fin n → Fin ω.g → k} {F : Type} [Field F] (z : FieldValuedPoint K F)
  (hG : ∀ g ∈ fin_105 ω lam ξ, g ∈ z.A)
include hG

private theorem theta_coordinate_derivation_specialization {b : Fin (r + 1)} (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (thr_101 ξ b β l) =
      bif β l then 1 + z.val (ξ l) / z.val (ξ b) else z.val (ξ l) / z.val (ξ b) := by
  have hq := val_aeval_div z (hG _ (coeff_mem_of_mem_span ω ξ lam l)) (hG _ (coeff_mem_of_mem_span ω ξ lam b)) (hG _ (mem_analytic_algebra_of_monic_mul ω ξ lam l b)) hb
  unfold thr_101
  cases β l
  · exact hq
  · rw [cond_true, cond_true, has_value_at_add z (one_mem _) (hG _ (mem_analytic_algebra_of_monic_mul ω ξ lam l b)), val_100, hq]

private theorem augmented_coordinate_mem (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    augmented_coordinate_array ω lam ξ b β i t ∈ z.A := by
  rcases augmented_entry_cases ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
  exacts [one_mem _, zero_mem _, hG _ (homogeneous_coordinate_coeff_mem ω ξ lam b β j l)]

private theorem eval_augmented_coordinate_sum (hk : ∀ c : k, algebraMap k K c ∈ z.A) {b : Fin (r + 1)}
    (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    z.val (homogeneous_coordinate_coeff ω lam ξ b β j l) = ∑ a, integer_to_subring z hk (lam j a) *
      eval₂ (integer_to_subring z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
        (if l ∈ ω.Λ b then 1 else z.val (thr_101 ξ b β l)) := by
  have hq : ∀ i, ξ i / ξ b ∈ z.A := fun i => hG _ (mem_analytic_algebra_of_monic_mul ω ξ lam i b)
  have hqv : (fun i => z.val (ξ i / ξ b)) = fun i => z.val (ξ i) / z.val (ξ b) :=
    funext fun i => val_aeval_div z (hG _ (coeff_mem_of_mem_span ω ξ lam i)) (hG _ (coeff_mem_of_mem_span ω ξ lam b)) (hq i) hb
  have hL : (if l ∈ ω.Λ b then (1 : K) else thr_101 ξ b β l) ∈ z.A := by
    split_ifs
    exacts [one_mem _, hG _ (symbol_coeff_mem_moment_submodule ω ξ lam b β l)]
  have h_loc_24748 : z.val (if l ∈ ω.Λ b then (1 : K) else thr_101 ξ b β l) =
      if l ∈ ω.Λ b then 1 else z.val (thr_101 ξ b β l) := by
    split_ifs
    exacts [val_100 z, rfl]
  have hP : ∀ a, aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A := fun a => (place_aeval z hk _ hq _).1
  unfold homogeneous_coordinate_coeff
  rw [(place_val_linear_combination z _ _ fun a _ => mul_mem (mul_mem (hk _) (hP a)) hL).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [residue_congr_mul z (mul_mem (hk _) (hP a)) hL, residue_congr_mul z (hk _) (hP a), (place_aeval z hk _ hq _).2, ← integer_to_subring_apply,
    hqv, h_loc_24748]

end Values

private theorem generating_point_specialization (Φ : ω.GeneratingPointData o ξ) {lam : Fin Φ.n → Fin ω.g → k} {F : Type} [Field F]
    (z : FieldValuedPoint K F) {q : K} {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : gen_100 Φ lam q u₀ J) {b : Fin (r + 1)} (h_mem_1352 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (h_mem_859 : ∀ i t, augmented_coordinate_array ω lam ξ b β i t ∈ z.A)
    (hme_112 : ∀ τ : Fin Φ.n → Fin (r + 2), eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m))) *
      z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m))) := by
  have height_bound_prod : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, augmented_coordinate_array ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, augmented_coordinate_array ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m)) :=
    fun τ => has_value_at_prod z _ _ fun m _ => h_mem_859 _ _
  rw [hq b β h_mem_1352 hβ, (place_val_linear_combination z _ _ fun τ _ => mul_mem (height_bound_prod τ).1 (hme_112 τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [residue_congr_mul z (height_bound_prod τ).1 (hme_112 τ), (height_bound_prod τ).2]

section MarkedSubalgebraFamily

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_scaled_eval_le_one {σ : Type} (w : FinitePlace F) (d : F) (f : k →+* F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m ∈ c.support, w (d * f (c.coeff m)) ≤ 1)
    (hx : ∀ l, w (x l) ≤ 1) : w (d * eval₂ f x c) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine valuation_approximation_property_1.finite_place_sum_le w _ _ zero_le_one fun m hm => ?_
  rw [← mul_assoc, map_mul]
  have h_monic_17 : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m hm) (apply_nonneg w _) h_monic_17

private theorem absolute_value_eval_le_coeff_sum {σ : Type} (v : InfinitePlace F) (f : k →+* F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (eval₂ f x c) ≤ ∑ m ∈ c.support, v (f (c.coeff m)) := by
  rw [MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have h_monic_17 : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) h_monic_17

private theorem absolute_value_sum_le_card_mul (v : InfinitePlace F) {α : Type} (s : Finset α) (f : α → F) (c : α → ℝ)
    (h : ∀ a ∈ s, v (f a) ≤ c a) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, c a :=
  (AbsoluteValue.sum_le v.1 s f).trans (Finset.sum_le_sum h)

private theorem valuation_scaled_triple_product_le_one (w : FinitePlace F) {d a p l : F} (ha : w (d * a) ≤ 1)
    (hp : w (d * p) ≤ 1) (hl : w l ≤ 1) : w (d ^ 2 * (a * p * l)) ≤ 1 := by
  rw [show d ^ 2 * (a * p * l) = d * a * (d * p) * l by ring, map_mul, map_mul]
  exact mul_le_one₀ (mul_le_one₀ ha (apply_nonneg w _) hp) (apply_nonneg w _) hl

end MarkedSubalgebraFamily

theorem exists_frame_at_finite_place (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ fin_105 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ homogeneous_coefficient_set ω lam, ∀ w : FinitePlace F, w ((R : F) * integer_to_subring z hk c) ≤ 1)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : gen_100 Φ lam q u₀ J) (hlo_100 : q ∈ z.A)
    (hme_112 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * z.val q) ≤ w (z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (thr_101 ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have h_ne_208 : w (z.val (ξ o)) = 1 := by rw [Φ.reindex_auxiliary_polynomial.2.1, val_100, map_one]
  obtain ⟨b, hb, h_loc_23906⟩ := exists_nonzero_max_abs (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have h_le_1426 : 1 ≤ w (z.val (ξ b)) := h_ne_208.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_1426; linarith
  have h_mem_1352 : ξ b ≠ 0 := fun h => hzb (by rw [h, place_val_zero])
  have hx : ∀ l, w (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, h_arg_7427⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [h_arg_7427]
    exact decide_eq_false fun h => h.1 hl
  have h_loc_24867 : ∀ l, w (z.val (thr_101 ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (thr_101 ξ b β l)) = 1) := by
    intro l
    rw [theta_coordinate_derivation_specialization z hG hzb β l]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1
    · rw [show β l = true by rw [h_arg_7427]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l) / z.val (ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l) / z.val (ξ b)) (-(z.val (ξ l) / z.val (ξ b)))
      rw [show 1 + z.val (ξ l) / z.val (ξ b) + -(z.val (ξ l) / z.val (ξ b)) = 1 by ring, map_one,
        map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [h_arg_7427]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  have h_loc_17074 : w (R : F) ≤ 1 := valuation_approximation_property_1.finite_place_le_one_of_is_integral w
    (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
  have complex_function_pairing : ∀ j l, w ((R : F) ^ 2 * z.val (homogeneous_coordinate_coeff ω lam ξ b β j l)) ≤ 1 := by
    intro j l
    rw [eval_augmented_coordinate_sum z hG hk hzb β j l, Finset.mul_sum]
    refine valuation_approximation_property_1.finite_place_sum_le w _ _ zero_le_one fun a _ => ?_
    refine valuation_scaled_triple_product_le_one w (hR _ (scalar_mem_theta_gen ω lam j a) w)
      (valuation_scaled_eval_le_one w _ _ _ _ (fun m hm => hR _ (etale_eval_mem_minimal_prime ω lam hm) w) hx) ?_
    split_ifs
    · exact (map_one w).le
    · exact (h_loc_24867 l).1
  have height_bihomogeneous_le : ∀ i t, w ((R : F) ^ 2 * z.val (augmented_coordinate_array ω lam ξ b β i t)) ≤ 1 := by
    intro i t
    rcases augmented_entry_cases ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [val_100, mul_one, map_pow]
      exact pow_le_one₀ (apply_nonneg w _) h_loc_17074
    · rw [place_val_zero, mul_zero, map_zero]
      exact zero_le_one
    · exact complex_function_pairing j l
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := generating_point_specialization Φ z hq h_mem_1352 hβ (augmented_coordinate_mem z hG b β) (hme_112 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m))) ≤ 1 := by
    intro _ τ
    have hsplit : (R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m)) =
        ∏ m, ((R : F) ^ 2 * z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [hsplit, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun m _ => height_bihomogeneous_le _ _
  have hf : ∀ _ : Unit, (R : F) ^ (2 * Φ.n) * z.val q = ∑ τ : Fin Φ.n → Fin (r + 2),
      ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m))) *
        z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m))) := by
    intro _
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  obtain ⟨τ, hτ⟩ := valuation_approximation_property_1.exists_dominating_summand (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) w
    (fun _ => (R : F) ^ (2 * Φ.n) * z.val q)
    (fun _ τ => (R : F) ^ (2 * Φ.n) * ∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) ha hf
  exact ⟨b, β, τ, hτ (), fun l hl o' ho' => h_loc_23906 (fun h0 => hl ((h_loc_24867 l).2 (by simp [h0]))) o' ho'⟩

theorem exists_frame_at_infinite_place (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ fin_105 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ homogeneous_coefficient_set ω lam, ∀ v : InfinitePlace F, v (integer_to_subring z hk c) ≤ R)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : gen_100 Φ lam q u₀ J) (hlo_100 : q ∈ z.A)
    (hme_112 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      v (z.val q) ≤ (((r : ℝ) + 2) * homogeneous_coefficient_bound ω R) ^ Φ.n *
        v (z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) := by
  classical
  have h_ne_208 : v (z.val (ξ o)) = 1 := by rw [Φ.reindex_auxiliary_polynomial.2.1, val_100, map_one]
  obtain ⟨b, hb, -⟩ := exists_nonzero_max_abs (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have h_le_1426 : 1 ≤ v (z.val (ξ b)) := h_ne_208.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_1426; linarith
  have h_mem_1352 : ξ b ≠ 0 := fun h => hzb (by rw [h, place_val_zero])
  have hx : ∀ l, v (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false with h_arg_7427
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  set S : ℝ := ∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have complex_function_pairing : ∀ j l, v (z.val (homogeneous_coordinate_coeff ω lam ξ b β j l)) ≤ homogeneous_coefficient_bound ω R := by
    intro j l
    have h_loc_5629 : ∀ a, v (integer_to_subring z hk (lam j a) *
        eval₂ (integer_to_subring z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
          (if l ∈ ω.Λ b then 1 else z.val (thr_101 ξ b β l))) ≤ (R : ℝ) * (S * R) := by
      intro a
      rw [map_mul, map_mul]
      have hA : v (integer_to_subring z hk (lam j a)) ≤ R := hR _ (scalar_mem_theta_gen ω lam j a) v
      have hP : v (eval₂ (integer_to_subring z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) ≤ S * R := by
        refine (absolute_value_eval_le_coeff_sum v _ _ _ hx).trans ?_
        refine (Finset.sum_le_sum fun m hm => hR _ (etale_eval_mem_minimal_prime ω lam hm) v).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hlo_118
        exact Finset.single_le_sum (f := fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
          ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (a, b, l))
      have hL : v (if l ∈ ω.Λ b then 1 else z.val (thr_101 ξ b β l)) ≤ 1 := by
        split_ifs
        · exact (map_one v).le
        · rw [theta_coordinate_derivation_specialization z hG hzb β l]
          exact hx l
      calc v (integer_to_subring z hk (lam j a)) *
            v (eval₂ (integer_to_subring z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) *
            v (if l ∈ ω.Λ b then 1 else z.val (thr_101 ξ b β l)) ≤ (R : ℝ) * (S * R) * 1 :=
          mul_le_mul (mul_le_mul hA hP (apply_nonneg v _) hlo_118) hL (apply_nonneg v _)
            (mul_nonneg hlo_118 (mul_nonneg hS0 hlo_118))
        _ = (R : ℝ) * (S * R) := mul_one _
    rw [eval_augmented_coordinate_sum z hG hk hzb β j l]
    refine (absolute_value_sum_le_card_mul v Finset.univ _ (fun _ => (R : ℝ) * (S * R)) fun a _ => h_loc_5629 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (ω.g : ℝ) * S * (R : ℝ) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (sq_nonneg _)
    have h1 : (ω.g : ℝ) * ((R : ℝ) * (S * R)) = ω.g * S * (R : ℝ) ^ 2 := by ring
    unfold homogeneous_coefficient_bound
    push_cast
    rw [h1, ← hS]
    linarith
  have h1B : 1 ≤ homogeneous_coefficient_bound ω R := by
    unfold homogeneous_coefficient_bound
    push_cast
    rw [← hS]
    have : 0 ≤ 2 * (ω.g : ℝ) * S * (R : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hS0) (sq_nonneg _)
    linarith
  have height_bihomogeneous_le : ∀ i t, v (z.val (augmented_coordinate_array ω lam ξ b β i t)) ≤ homogeneous_coefficient_bound ω R := by
    intro i t
    rcases augmented_entry_cases ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [val_100, map_one]
      exact h1B
    · rw [place_val_zero, map_zero]
      linarith
    · exact complex_function_pairing j l
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := generating_point_specialization Φ z hq h_mem_1352 hβ (augmented_coordinate_mem z hG b β) (hme_112 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      v (∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m))) ≤ homogeneous_coefficient_bound ω R ^ Φ.n := by
    intro _ τ
    rw [map_prod]
    calc ∏ m, v (z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m))) ≤ ∏ _m : Fin Φ.n, homogeneous_coefficient_bound ω R :=
          Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => height_bihomogeneous_le _ _
      _ = homogeneous_coefficient_bound ω R ^ Φ.n := by simp
  obtain ⟨τ, hτ⟩ := valuation_approximation_property_1.exists_dominating_linear_form (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (augmented_coordinate_array ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) (homogeneous_coefficient_bound ω R ^ Φ.n) ha
    (fun _ => parabolic_lie_automorphism_exp_of_nilpotent_ad)
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, mul_pow]

end Corollaries_1.LogCotangent_1.number_field_extension_of_intermediate
