import P.MemWeightFiltrationOfTotalDegree_M27940
import P.MemMulOfLeOfLe_M81306
import P.ExistsDenominatorOfPolynomialRelation_M70909
import P.WittCoordinateEqFrobeniusPow_M25719
import P.IntegralPolynomialModelProperty_M85731

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial IntegralPolynomialModel

section prime_measure_data_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem mem_weight_filtration_of_total_degree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree) :=
  ExplicitBounds_1.weighted_order_bound.mem_weight_filtration_of_total_degree m F τ t₀ ht hτ

theorem lifted_variable_mem_weight_filtration_one (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) ∈ weight_filtration_1 p _ K τ (τ l) := by
  simpa using mem_weight_filtration_of_total_degree (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end prime_measure_data_1

section frobenius
variable {p : ℕ} [Fact p.Prime]

def witt_component_hom (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem witt_component_eq_frobenius (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    witt_component_hom R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem eval_support_polynomial_2 {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    witt_component_hom (Pol_101 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) P) =
      disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (rename y (map (witt_component_hom K m) P)) := by
  have h : (witt_component_hom (Pol_101 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (witt_component_hom K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, witt_component_eq_frobenius,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, disjoint_average_norm_dist_bounds,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', witt_component_eq_frobenius, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section complex_base_fiber_tuple_term
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem fin_prod_mem_weight_filtration_mul {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → Pol_101 K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_1 (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow_sub_pow_mem_weight_filtration {M : Submodule K (Pol_101 K dep)} {x y : Pol_101 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weight_filtration_1 p dep K 1 c) (hy : y ∈ weight_filtration_1 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * weight_filtration_1 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ weight_filtration_1 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine weight_filtration_mono_of_le ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx i) (pow_mem_weight_filtration_4 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_mem_and_sub_prod_mem {ι' : Type} {M : Submodule K (Pol_101 K dep)} (S : Finset ι')
    (f g : ι' → Pol_101 K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ weight_filtration_1 p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * weight_filtration_1 p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * weight_filtration_1 p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have h_le_396 : ∏ i ∈ S, g i ∈ weight_filtration_1 p dep K 1 (S.card * c) := by
      have := fin_prod_mem_weight_filtration_mul S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (mem_mul_filtration_mono le_rfl ?_ (weight_filtration_mul_mem
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (mem_mul_filtration_mono le_rfl ?_
        (weight_filtration_mul_mem (hfg j (Finset.mem_insert_self j S)) h_le_396)) <;>
      · push_cast
        linarith

theorem weight_filtration_span_mul_le {M : Submodule K (Pol_101 K dep)} {y : Pol_101 K dep} {s t : ℝ}
    (hy : y ∈ M * weight_filtration_1 p dep K 1 s) :
    Submodule.span K {y} * weight_filtration_1 p dep K 1 t ≤ M * weight_filtration_1 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (weight_filtration_mul_mem hy hb)

private theorem weighted_product_bound_3 {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (Pol_101 K dep)) (N Z : Submodule K (Pol_101 K dep)) (g : ι' → Pol_101 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_filtration_1 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_filtration_1 p dep K 1 c₂)
    (int_109 : ∀ q : ι' → Pol_101 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → Pol_101 K dep, (∀ i, z i ∈ weight_filtration_1 p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * weight_filtration_1 p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * weight_filtration_1 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact mem_mul_weight_filtration (by simpa using hA)
      (Submodule.mem_sup_left (int_109 z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ h_mem_158 hzV
    let com_108 : Pol_101 K dep → Pol_101 K dep := fun y => ∏ i, g i * Function.update z j y i
    have h_mem_588 : ∀ y, com_108 y = y * com_108 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [com_108, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : com_108 1 ∈ weight_filtration_1 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := fin_prod_mem_weight_filtration_mul Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => mul_mem_weight_filtration_add_2 (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact one_mem_weight_filtration_1 hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * com_108 1 := by
      rw [← h_mem_588]; simp only [com_108, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * com_108 1 ∈
        (Z ⊔ N) * weight_filtration_1 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (h_mem_158 j (Finset.mem_insert_self j S)) (fun v wed_100 b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 wed_100
      have h1 : v₁ * com_108 1 ∈
          (Z ⊔ N) * weight_filtration_1 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← h_mem_588]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact h_mem_158 i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * com_108 1 ∈ (Z ⊔ N) * weight_filtration_1 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        mem_mul_filtration_mono le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * com_108 1 = v₁ * com_108 1 * b + n₁ * com_108 1 * b by ring]
      refine add_mem (mem_mul_filtration_mono le_rfl ?_ (weight_filtration_mul_mem h1 hb))
        (mem_mul_filtration_mono le_rfl ?_ (weight_filtration_mul_mem h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem polynomial_subspace_family_bound {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (Pol_101 K dep)) (N Z : Submodule K (Pol_101 K dep)) (g z : ι' → Pol_101 K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_filtration_1 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_filtration_1 p dep K 1 c₂)
    (int_109 : ∀ q : ι' → Pol_101 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weight_filtration_1 p dep K 1 c) (hz₁ : ∀ i, z i ∈ weight_filtration_1 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weight_filtration_1 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := weighted_product_bound_3 V N Z g hc hc₁ hc₂ hV hg int_109 Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact mem_mul_filtration_mono le_rfl (le_of_eq (by ring)) h

end complex_base_fiber_tuple_term

section h_arg_483
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem sum_coordinate_succ {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    sum_variable_polynomial p K (m + 1) (β := β) den =
      disjoint_average_norm_dist_bounds p _ K (rename Sum.inl (map (witt_component_hom K m) den)) := by
  rw [← eval_support_polynomial_2 m Sum.inl den, witt_component_eq_frobenius, sum_variable_polynomial, witt_vector_mv_polynomial_eval,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem left_coordinate_inclusion {α β : Type} (n : ℕ) (a : α) :
    left_variable p K n (β := β) a = disjoint_average_norm_dist_bounds p _ K (X (.inl a)) := by
  rw [left_variable, disjoint_average_norm_dist_bounds, aeval_X]

end h_arg_483

theorem bivariate_total_degree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
