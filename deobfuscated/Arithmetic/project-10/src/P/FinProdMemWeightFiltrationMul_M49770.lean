module
public import P.IndependentTriple_M16869
public import P.ConstantDepthWeightFiltrationMono_M29971
public import P.UpInjective_M21827
public import P.ExistsUniformTraceBound_M44118

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.V.is_adapted_family.WittBaseChange
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

section prime_measure_data_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def coordinate_relation_term_2 (m : ℕ) (l : ι) : RelationTerm fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem universal_witt_coeff_zero (m : ℕ) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 = X (coordinate_relation_term_2 m l) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem lift_variable_eq_prime_power (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (coordinate_relation_term_2 m l) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero, Nat.add_sub_cancel]

theorem prime_pow_mul_coordinate_weight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * exists_monic_division_degree_bound p (coordinate_relation_term_2 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, coordinate_relation_term_2, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem constant_power_mem_submodule (m : ℕ) {κ : Type} (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ associated_submodule_2 p K (m + 1) k r := by
  have hd : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ)
      (Finsupp.single (coordinate_relation_term_2 m i) (p ^ m)) = 1 := by
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
    exact prime_pow_mul_coordinate_weight m 1 i
  have hs : ∀ a ∈ (X (coordinate_relation_term_2 m i) ^ p ^ m :
      Pol_101 K fun _ : κ => m + 1).support, a = Finsupp.single (coordinate_relation_term_2 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (coordinate_relation_term_2 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 fun a ha => ?_, mem_iff_support_weight_le.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (coordinate_relation_term_2 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem mem_weight_filtration_of_total_degree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution
    (f := fun l => coordinate_relation_term_2 m l) (e := fun _ => p ^ m)
    (fun l => lift_variable_eq_prime_power m l) hb
  have hw : finrank_adjoin_le_card_of_galois_labels p τ (MultivariatePolynomialCoefficients.up (fun l => coordinate_relation_term_2 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    MultivariatePolynomialCoefficients.weight_up_eq (fun l => prime_pow_mul_coordinate_weight m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end prime_measure_data_1

section frobenius
variable {p : ℕ} [Fact p.Prime]

def witt_ghost_component_1 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem ghost_component_eq_coeff_zero_pow (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    witt_ghost_component_1 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eval_rename {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    witt_ghost_component_1 (Pol_101 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) P) =
      disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (rename y (map (witt_ghost_component_1 K m) P)) := by
  have h : (witt_ghost_component_1 (Pol_101 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (witt_ghost_component_1 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, ghost_component_eq_coeff_zero_pow, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, disjoint_average_norm_dist_bounds, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', ghost_component_eq_coeff_zero_pow, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem sum_coordinate_succ {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    sum_coordinate_data p K (m + 1) (β := β) den = disjoint_average_norm_dist_bounds p _ K (rename Sum.inl (map (witt_ghost_component_1 K m) den)) := by
  rw [← witt_eval_rename m Sum.inl den, ghost_component_eq_coeff_zero_pow, sum_coordinate_data, witt_vector_mv_polynomial_eval, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem left_coordinate_inclusion {α β : Type} (n : ℕ) (a : α) : left_coordinate_data p K n (β := β) a = disjoint_average_norm_dist_bounds p _ K (X (.inl a)) := by
  rw [left_coordinate_data, disjoint_average_norm_dist_bounds, aeval_X]

theorem witt_relation_mem_submodule {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k) (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (rename (y q) (map (witt_ghost_component_1 K m) (Rel q))) ∈
      associated_submodule_2 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y q l)) (Rel q)) := by
  rw [← witt_eval_rename, ghost_component_eq_coeff_zero_pow]
  exact constant_power_mem_submodule m _ k q hk

theorem bivariate_total_degree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem lifted_variable_mem_weight_filtration_one {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) ∈ weight_filtration_1 p _ K τ (τ l) := by
  have h := mem_weight_filtration_of_total_degree (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_constant {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem map_support_polynomial {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (exists_universal_support_polynomial p (fun _ : σ => n) K l) = exists_universal_support_polynomial p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (exists_universal_support_polynomial p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_variable _ _
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem witt_eval_substitution {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ) (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pull_constant]
  · funext l
    exact map_support_polynomial n e (y l)
end pull

section complex_base_fiber_tuple_term
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem fin_prod_mem_weight_filtration_mul {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → Pol_101 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_filtration_zero_1 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weight_filtration_add_2 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_mem_and_sub_prod_mem {ι' : Type} {M : Submodule K (Pol_101 K dep)} (S : Finset ι') (f g : ι' → Pol_101 K dep) {c s : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K 1 c) (hg : ∀ i ∈ S, g i ∈ weight_filtration_1 p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * weight_filtration_1 p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * weight_filtration_1 p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hf' : ∀ i ∈ S, f i ∈ weight_filtration_1 p dep K 1 c := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ S, g i ∈ weight_filtration_1 p dep K 1 c := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ S, f i - g i ∈ M * weight_filtration_1 p dep K 1 s := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have h_le_396 : ∏ i ∈ S, g i ∈ weight_filtration_1 p dep K 1 (S.card * c) := by
      have := fin_prod_mem_weight_filtration_mul S g (fun _ => c) hg'
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i := by ring
    rw [e]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem ?_ ?_
    · refine mem_mul_weight_filtration_mono_1 le_rfl ?_ (mul_mem_mul_weight_filtration (ih hf' hg' hfg') (hf j (Finset.mem_insert_self j S)))
      push_cast
      linarith
    · refine mem_mul_weight_filtration_mono_1 le_rfl ?_ (mul_mem_mul_weight_filtration (hfg j (Finset.mem_insert_self j S)) h_le_396)
      push_cast
      linarith

theorem pow_sub_pow_mem_weight_filtration {M : Submodule K (Pol_101 K dep)} {x y : Pol_101 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weight_filtration_1 p dep K 1 c)
    (hy : y ∈ weight_filtration_1 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weight_filtration_1 p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine constant_depth_weight_filtration_mono_1 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx i) (pow_mem_weight_filtration_4 hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

theorem weight_filtration_span_mul_le {M : Submodule K (Pol_101 K dep)} {y : Pol_101 K dep} {s t : ℝ} (hy : y ∈ M * weight_filtration_1 p dep K 1 s) :
    Submodule.span K {y} * weight_filtration_1 p dep K 1 t ≤ M * weight_filtration_1 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mul_mem_mul_weight_filtration hy hb)

theorem prod_update_eq_mul_update_one {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → Pol_101 K dep) (j : ι') (y : Pol_101 K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  have h1 : ∀ y' : Pol_101 K dep,
      ∏ i, g i * Function.update z j y' i = g j * y' * ∏ i ∈ Finset.univ.erase j, g i * z i := by
    intro y'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1 y, h1 1]
  ring

theorem weighted_product_bound_3 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (Pol_101 K dep))
    (N Z : Submodule K (Pol_101 K dep)) (g : ι' → Pol_101 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_filtration_1 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_filtration_1 p dep K 1 c₂)
    (int_109 : ∀ q : ι' → Pol_101 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → Pol_101 K dep, (∀ i, z i ∈ weight_filtration_1 p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * weight_filtration_1 p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * weight_filtration_1 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine mem_mul_weight_filtration_2 (by simpa using hA) (Submodule.mem_sup_left (int_109 z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ h_mem_158 hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ weight_filtration_1 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := fin_prod_mem_weight_filtration_mul Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine mul_mem_weight_filtration_add_2 (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact one_mem_weight_filtration_zero_1 hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * weight_filtration_1 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * weight_filtration_1 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (h_mem_158 j (Finset.mem_insert_self j S)) (fun v wed_100 b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 wed_100
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weight_filtration_1 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← prod_update_eq_mul_update_one]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact h_mem_158 i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine mem_mul_weight_filtration_mono_1 le_rfl ?_ (mul_mem_mul_weight_filtration h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weight_filtration_1 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            mem_mul_weight_filtration_mono_1 le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine mem_mul_weight_filtration_mono_1 le_rfl ?_ (mul_mem_mul_weight_filtration h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← prod_update_eq_mul_update_one, Function.update_eq_self]
    rw [e]
    exact key

theorem polynomial_subspace_family_bound {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (Pol_101 K dep))
    (N Z : Submodule K (Pol_101 K dep)) (g z : ι' → Pol_101 K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_filtration_1 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_filtration_1 p dep K 1 c₂)
    (int_109 : ∀ q : ι' → Pol_101 K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weight_filtration_1 p dep K 1 c) (hz₁ : ∀ i, z i ∈ weight_filtration_1 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weight_filtration_1 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := weighted_product_bound_3 V N Z g hc hc₁ hc₂ hV hg int_109 Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine mem_mul_weight_filtration_mono_1 le_rfl (le_of_eq ?_) h
  ring
end complex_base_fiber_tuple_term

end w_arith.V.is_adapted_family.WittBaseChange
