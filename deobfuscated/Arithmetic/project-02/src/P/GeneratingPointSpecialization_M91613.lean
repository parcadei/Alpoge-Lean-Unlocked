module
public import P.ExistsIndependentSubfamilySpanEq_M24853
public import P.ResidueCongrMul_M79188
public import P.FinitePlaceSumLe_M83490

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift
open NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 number_field_extension_of_intermediate

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def prod_max_one_abs_coeff {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) : ℝ :=
  ∏ j, max 1 (w (c j))

theorem one_le_family_abs_bound {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    1 ≤ prod_max_one_abs_coeff w c :=
  calc (1 : ℝ) = ∏ _j : γ, (1 : ℝ) := by simp
    _ ≤ prod_max_one_abs_coeff w c := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => le_max_left _ _

section Helpers

private theorem exists_nonzero_max_abs (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' analytic_polynomial_condition_of_special_linear).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

private theorem aeval_aeval_sum_constants {γ : Type} {c : γ → k} (x : Fin (r + 1) → K)
    (p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) p) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem aeval_mem_and_residue {F : Type} [Field F] (z : FieldValuedPoint K F) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (p : MvPolynomial σ ℤ) : aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun i => z.val (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : ℤ) : K) ∈ z.A := intCast_mem z.A a
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    refine ⟨ha, ?_⟩
    rw [val_eq_hom_of_mem z ha]
    have h : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [h, map_intCast]
  | add p q hp hq =>
    rw [map_add, map_add, has_value_at_add z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, residue_congr_mul z hp.1 (hx i), hp.2]
    exact ⟨mul_mem hp.1 (hx i), rfl⟩

private theorem abs_monomial_le_sup_pow {F γ σ : Type} [Field F] [Fintype γ] [Fintype σ] (w : AbsoluteValue F ℝ)
    (y : γ ⊕ σ → F) (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (d : γ ⊕ σ →₀ ℕ)
    (hd : (d.sum fun _ e => e) ≤ g) :
    w (∏ i, y i ^ d i) ≤ prod_max_one_abs_coeff w (fun j => y (Sum.inl j)) ^ g := by
  have hdi : ∀ i, d i ≤ g := fun i => by
    by_cases hi : d i = 0
    · rw [hi]
      exact Nat.zero_le _
    · exact (Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)).trans hd
  let M : γ ⊕ σ → ℝ := Sum.elim (fun j => max 1 (w (y (Sum.inl j)))) fun _ => 1
  have hM1 : ∀ i, 1 ≤ M i := by
    rintro (j | l)
    · exact le_max_left _ _
    · exact le_rfl
  have h_mem_436 : ∀ i, w (y i) ≤ M i := by
    rintro (j | l)
    · exact le_max_right _ _
    · exact hy l
  have height_bound_prod : ∏ i, M i = prod_max_one_abs_coeff w (fun j => y (Sum.inl j)) := by
    rw [Fintype.prod_sum_type]
    simp [M, prod_max_one_abs_coeff]
  rw [map_prod, ← height_bound_prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (apply_nonneg w _) (h_mem_436 i) _).trans (pow_le_pow_right₀ (hM1 i) (hdi i))

variable {F : Type} [Field F] [NumberField F]

private theorem abs_aeval_le_of_bounded_1 {γ σ : Type} [Fintype γ] [Fintype σ] (w : FinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded_1 g p) :
    w (aeval y p) ≤ prod_max_one_abs_coeff w.1 (fun j => y (Sum.inl j)) ^ g := by
  rw [aeval_def, eval₂_eq']
  refine valuation_approximation_property_1.finite_place_sum_le w _ _
    (pow_nonneg (zero_le_one.trans (one_le_family_abs_bound _ _)) _) fun d hd => ?_
  rw [map_mul]
  have hc : w (algebraMap ℤ F (p.coeff d)) ≤ 1 :=
    valuation_approximation_property_1.finite_place_le_one_of_is_integral w isIntegral_algebraMap
  calc w (algebraMap ℤ F (p.coeff d)) * w (∏ i, y i ^ d i)
        ≤ 1 * prod_max_one_abs_coeff w.1 (fun j => y (Sum.inl j)) ^ g :=
      mul_le_mul hc (abs_monomial_le_sup_pow w.1 y hy d ((le_totalDegree hd).trans hp.1)) (apply_nonneg w _) zero_le_one
    _ = prod_max_one_abs_coeff w.1 (fun j => y (Sum.inl j)) ^ g := one_mul _

private theorem abs_aeval_le_of_bounded {γ σ : Type} [Fintype γ] [Fintype σ] (v : InfinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, v (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded_1 g p) :
    v (aeval y p) ≤ 2 ^ g * prod_max_one_abs_coeff v.1 (fun j => y (Sum.inl j)) ^ g := by
  have hν : 0 ≤ prod_max_one_abs_coeff v.1 (fun j => y (Sum.inl j)) ^ g :=
    pow_nonneg (zero_le_one.trans (one_le_family_abs_bound _ _)) _
  rw [aeval_def, eval₂_eq']
  refine (AbsoluteValue.sum_le v.1 _ _).trans ?_
  calc ∑ d ∈ p.support, v.1 (algebraMap ℤ F (p.coeff d) * ∏ i, y i ^ d i)
        ≤ ∑ d ∈ p.support, ((p.coeff d).natAbs : ℝ) * prod_max_one_abs_coeff v.1 (fun j => y (Sum.inl j)) ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (abs_monomial_le_sup_pow v.1 y hy d ((le_totalDegree hd).trans hp.1))
          (apply_nonneg _ _) (Nat.cast_nonneg _)
        change v (algebraMap ℤ F (p.coeff d)) = _
        rw [algebraMap_int_eq, eq_intCast, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * prod_max_one_abs_coeff v.1 (fun j => y (Sum.inl j)) ^ g := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) hν

end Helpers

section Values

variable {F : Type} [Field F]

private theorem coordinate_factor_eq_1 {n : ℕ} (s : Fin n → Fin ω.g) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (j : Fin n) (l : Fin (r + 1)) :
    homogeneous_coordinate_coeff ω (exists_independent_subfamily_span_eq s) ξ b β j l =
      aeval (fun i => ξ i / ξ b) (ω.c (s j) b l) * if l ∈ ω.Λ b then 1 else thr_101 ξ b β l := by
  unfold homogeneous_coordinate_coeff exists_independent_subfamily_span_eq
  rw [Finset.sum_eq_single (s j) (fun a _ ha => by simp [ha]) fun h => absurd (Finset.mem_univ _) h]
  simp

private theorem augmented_entry_cases {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (i : Fin (n + 1)) (t : Fin (r + 2)) :
    augmented_coordinate_array ω lam ξ b β i t = 1 ∨ augmented_coordinate_array ω lam ξ b β i t = 0 ∨
      ∃ j l, augmented_coordinate_array ω lam ξ b β i t = homogeneous_coordinate_coeff ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [augmented_coordinate_array])
  · exact Or.inr (Or.inl (by simp [augmented_coordinate_array]))
  · exact Or.inr (Or.inl (by simp [augmented_coordinate_array]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [augmented_coordinate_array]⟩)

private theorem specialize_shifted_ratio (z : FieldValuedPoint K F) {b : Fin (r + 1)} (h_le_1793 : ∀ l, ξ l / ξ b ∈ z.A)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    thr_101 ξ b β l ∈ z.A ∧
      z.val (thr_101 ξ b β l) = bif β l then 1 + z.val (ξ l / ξ b) else z.val (ξ l / ξ b) := by
  unfold thr_101
  cases β l
  · exact ⟨h_le_1793 l, rfl⟩
  · exact ⟨add_mem (one_mem _) (h_le_1793 l), by rw [cond_true, cond_true, has_value_at_add z (one_mem _) (h_le_1793 l), val_100]⟩

private theorem exists_integral_coordinate_representation {γ : Type} {c : γ → k} {g : ℕ} (hc : ∀ a b l, mv_polynomial_parameter_condition g c (ω.c a b l))
    (z : FieldValuedPoint K F) (h_loc_24499 : ∀ j, algebraMap k K (c j) ∈ z.A) {b : Fin (r + 1)} (h_le_1793 : ∀ l, ξ l / ξ b ∈ z.A)
    (a : Fin ω.g) (l : Fin (r + 1)) :
    ∃ p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded_1 g p ∧ aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A ∧
      z.val (aeval (fun i => ξ i / ξ b) (ω.c a b l)) =
        aeval (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) p := by
  obtain ⟨p, hp, hpe⟩ := hc a b l
  have hx : ∀ i, Sum.elim (fun j => algebraMap k K (c j)) (fun i => ξ i / ξ b) i ∈ z.A := by
    rintro (j | i)
    exacts [h_loc_24499 j, h_le_1793 i]
  obtain ⟨h1, h2⟩ := aeval_mem_and_residue z _ hx p
  rw [← hpe, aeval_aeval_sum_constants]
  refine ⟨p, hp, h1, h2.trans ?_⟩
  congr 2
  funext i
  cases i <;> rfl

private theorem generating_point_specialization (Φ : ω.GeneratingPointData o ξ) {lam : Fin Φ.n → Fin ω.g → k} (z : FieldValuedPoint K F) {q : K}
    {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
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

private theorem exists_dominating_summand_1 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] {f : F} (a L : Θ → F) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ, w (a θ) ≤ B)
    (hf : f = ∑ θ, a θ * L θ) : ∃ θ, w f ≤ B * w (L θ) := by
  obtain ⟨measure_parameter, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨measure_parameter, ?_⟩
  rw [hf]
  refine valuation_approximation_property_1.finite_place_sum_le w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

end Values

theorem exists_frame_at_finite_place (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, mv_polynomial_parameter_condition g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (h_loc_24499 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_mem_2277 : ∀ l, ξ l ∈ z.A) (h_le_1793 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : gen_100 Φ (exists_independent_subfamily_span_eq s) q u₀ J) (hlo_100 : q ∈ z.A)
    (hme_112 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      w (z.val q) ≤ prod_max_one_abs_coeff w.1 (fun j => z.val (algebraMap k K (c j))) ^ (g * Φ.n) *
        w (z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (thr_101 ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have h_ne_208 : w (z.val (ξ o)) = 1 := by rw [Φ.reindex_auxiliary_polynomial.2.1, val_100, map_one]
  obtain ⟨b, hb, h_loc_23906⟩ := exists_nonzero_max_abs (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have h_le_1426 : 1 ≤ w (z.val (ξ b)) := h_ne_208.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_1426; linarith
  have h_mem_1352 : ξ b ≠ 0 := fun h => hzb (by rw [h, place_val_zero])
  have computability_principle_3 : ∀ l, ξ l / ξ b ∈ z.A := fun l => h_le_1793 b l h_mem_1352
  have hx : ∀ l, w (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [val_aeval_div z (h_mem_2277 l) (h_mem_2277 b) (computability_principle_3 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, h_arg_7427⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [h_arg_7427]
    exact decide_eq_false fun h => h.1 hl
  have h_loc_24867 : ∀ l, w (z.val (thr_101 ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (thr_101 ξ b β l)) = 1) := by
    intro l
    rw [(specialize_shifted_ratio z computability_principle_3 β l).2]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1
    · rw [show β l = true by rw [h_arg_7427]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l / ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l / ξ b)) (-z.val (ξ l / ξ b))
      rw [show 1 + z.val (ξ l / ξ b) + -z.val (ξ l / ξ b) = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [h_arg_7427]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  set ν := prod_max_one_abs_coeff w.1 (fun j => z.val (algebraMap k K (c j)))
  have h_loc_14326 : 1 ≤ ν ^ g := one_le_pow₀ (one_le_family_abs_bound _ _)
  have complex_function_pairing : ∀ j l, homogeneous_coordinate_coeff ω (exists_independent_subfamily_span_eq s) ξ b β j l ∈ z.A ∧
      w (z.val (homogeneous_coordinate_coeff ω (exists_independent_subfamily_span_eq s) ξ b β j l)) ≤ ν ^ g := by
    intro j l
    obtain ⟨p, hp, h_loc_6093, h_mem_1051⟩ := exists_integral_coordinate_representation hc z h_loc_24499 computability_principle_3 (s j) l
    have h_loc_14464 : (if l ∈ ω.Λ b then (1 : K) else thr_101 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (specialize_shifted_ratio z computability_principle_3 β l).1]
    have hL : w (z.val (if l ∈ ω.Λ b then (1 : K) else thr_101 ξ b β l)) ≤ 1 := by
      split_ifs
      exacts [by rw [val_100, map_one], (h_loc_24867 l).1]
    rw [coordinate_factor_eq_1]
    refine ⟨mul_mem h_loc_6093 h_loc_14464, ?_⟩
    rw [residue_congr_mul z h_loc_6093 h_loc_14464, map_mul, h_mem_1051]
    have hP := abs_aeval_le_of_bounded_1 w (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b))
      hx p hp
    calc _ ≤ ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg w _) (zero_le_one.trans h_loc_14326)
      _ = ν ^ g := mul_one _
  have height_bihomogeneous_le : ∀ i t, augmented_coordinate_array ω (exists_independent_subfamily_span_eq s) ξ b β i t ∈ z.A ∧
      w (z.val (augmented_coordinate_array ω (exists_independent_subfamily_span_eq s) ξ b β i t)) ≤ ν ^ g := by
    intro i t
    rcases augmented_entry_cases (ξ := ξ) (exists_independent_subfamily_span_eq s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [val_100, map_one]; exact h_loc_14326⟩
    · exact ⟨zero_mem _, by rw [place_val_zero, map_zero]; exact zero_le_one.trans h_loc_14326⟩
    · exact complex_function_pairing j l
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := generating_point_specialization Φ z hq h_mem_1352 hβ (fun i t => (height_bihomogeneous_le i t).1) fun τ => hme_112 b β τ h_mem_1352
  have h_loc_5653 : 0 ≤ ν := zero_le_one.trans (one_le_family_abs_bound _ _)
  obtain ⟨τ, hτ⟩ := exists_dominating_summand_1 w (fun τ : Fin Φ.n → Fin (r + 2) =>
      ∏ m, z.val (augmented_coordinate_array ω (exists_independent_subfamily_span_eq s) ξ b β (J m) (τ m)))
    (fun τ => z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) (B := ν ^ (g * Φ.n))
    (pow_nonneg h_loc_5653 _) (fun τ => by
      rw [map_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _) fun m _ => (height_bihomogeneous_le _ _).2).trans (le_of_eq ?_)
      simp) parabolic_lie_automorphism_exp_of_nilpotent_ad
  exact ⟨b, β, τ, h_mem_1352, hτ, fun l hl o' ho' => h_loc_23906 (fun h0 => hl ((h_loc_24867 l).2 (by simp [h0]))) o' ho'⟩

theorem exists_frame_at_infinite_place (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, mv_polynomial_parameter_condition g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (h_loc_24499 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_mem_2277 : ∀ l, ξ l ∈ z.A) (h_le_1793 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : gen_100 Φ (exists_independent_subfamily_span_eq s) q u₀ J) (hlo_100 : q ∈ z.A)
    (hme_112 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * prod_max_one_abs_coeff v.1 (fun j => z.val (algebraMap k K (c j))) ^ g) ^ Φ.n *
        v (z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) := by
  classical
  have h_ne_208 : v (z.val (ξ o)) = 1 := by rw [Φ.reindex_auxiliary_polynomial.2.1, val_100, map_one]
  obtain ⟨b, hb, -⟩ := exists_nonzero_max_abs (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have h_le_1426 : 1 ≤ v (z.val (ξ b)) := h_ne_208.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_1426; linarith
  have h_mem_1352 : ξ b ≠ 0 := fun h => hzb (by rw [h, place_val_zero])
  have computability_principle_3 : ∀ l, ξ l / ξ b ∈ z.A := fun l => h_le_1793 b l h_mem_1352
  have hx : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [val_aeval_div z (h_mem_2277 l) (h_mem_2277 b) (computability_principle_3 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  set ν := prod_max_one_abs_coeff v.1 (fun j => z.val (algebraMap k K (c j)))
  have h_loc_14326 : 1 ≤ 2 ^ g * ν ^ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ (one_le_family_abs_bound _ _))
  have complex_function_pairing : ∀ j l, homogeneous_coordinate_coeff ω (exists_independent_subfamily_span_eq s) ξ b β j l ∈ z.A ∧
      v (z.val (homogeneous_coordinate_coeff ω (exists_independent_subfamily_span_eq s) ξ b β j l)) ≤ 2 ^ g * ν ^ g := by
    intro j l
    obtain ⟨p, hp, h_loc_6093, h_mem_1051⟩ := exists_integral_coordinate_representation hc z h_loc_24499 computability_principle_3 (s j) l
    have h_loc_14464 : (if l ∈ ω.Λ b then (1 : K) else thr_101 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (specialize_shifted_ratio z computability_principle_3 β l).1]
    have hL : v (z.val (if l ∈ ω.Λ b then (1 : K) else thr_101 ξ b β l)) ≤ 1 := by
      split_ifs
      · rw [val_100, map_one]
      · rw [(specialize_shifted_ratio z computability_principle_3 β l).2]
        exact hx l
    rw [coordinate_factor_eq_1]
    refine ⟨mul_mem h_loc_6093 h_loc_14464, ?_⟩
    rw [residue_congr_mul z h_loc_6093 h_loc_14464, map_mul, h_mem_1051]
    have hP := abs_aeval_le_of_bounded v
      (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) hx p hp
    calc _ ≤ 2 ^ g * ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg v _) (zero_le_one.trans h_loc_14326)
      _ = 2 ^ g * ν ^ g := mul_one _
  have height_bihomogeneous_le : ∀ i t, augmented_coordinate_array ω (exists_independent_subfamily_span_eq s) ξ b β i t ∈ z.A ∧
      v (z.val (augmented_coordinate_array ω (exists_independent_subfamily_span_eq s) ξ b β i t)) ≤ 2 ^ g * ν ^ g := by
    intro i t
    rcases augmented_entry_cases (ξ := ξ) (exists_independent_subfamily_span_eq s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [val_100, map_one]; exact h_loc_14326⟩
    · exact ⟨zero_mem _, by rw [place_val_zero, map_zero]; exact zero_le_one.trans h_loc_14326⟩
    · exact complex_function_pairing j l
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := generating_point_specialization Φ z hq h_mem_1352 hβ (fun i t => (height_bihomogeneous_le i t).1) fun τ => hme_112 b β τ h_mem_1352
  obtain ⟨τ, hτ⟩ := valuation_approximation_property_1.exists_dominating_linear_form (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (augmented_coordinate_array ω (exists_independent_subfamily_span_eq s) ξ b β (J m) (τ m)))
    (fun τ => z.val (eva_106 Φ (fun m => derivation_minor_term ξ b β (u₀ b β) (τ m)))) ((2 ^ g * ν ^ g) ^ Φ.n)
    (fun _ τ => by
      rw [map_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => (height_bihomogeneous_le _ _).2).trans (le_of_eq ?_)
      simp) fun _ => parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, h_mem_1352, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, ← mul_pow, ← mul_assoc]

end Corollaries_1.LogCotangent_1.growth_duality_lift
