module
public import P.ExistsAlgClosedValuationExtension_M28047
public import P.ConstantDepthWeightFiltrationMono_M29971
public import P.UpInjective_M21827

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

namespace witt_power_mem_filtered_product

section prime_measure_data_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def single_variable_term (m : ℕ) (l : ι) : RelationTerm fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem universal_witt_coeff_zero (m : ℕ) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 = X (single_variable_term m l) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem lift_variable_eq_prime_power (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (single_variable_term m l) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero, Nat.add_sub_cancel]
  try rfl

theorem prime_pow_mul_coordinate_weight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * exists_monic_division_degree_bound p (single_variable_term m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, single_variable_term, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem mem_weight_filtration_of_total_degree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution
    (f := fun l => (single_variable_term m l)) (e := fun _ => p ^ m)
    (fun l => lift_variable_eq_prime_power m l) hb
  have hw : finrank_adjoin_le_card_of_galois_labels p τ (MultivariatePolynomialCoefficients.up (fun l => (single_variable_term m l))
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

theorem pow_sub_pow_mem_weight_filtration {M : Submodule K (Pol_101 K dep)} {x y : Pol_101 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weight_filtration_1 p dep K 1 c)
    (hy : y ∈ weight_filtration_1 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weight_filtration_1 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ weight_filtration_1 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine constant_depth_weight_filtration_mono_1 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx i) (pow_mem_weight_filtration_4 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_update_eq_mul_update_one {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → Pol_101 K dep) (j : ι') (y : Pol_101 K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have h_mem_588 : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
      ∏ i ∈ Finset.univ.erase j, g i * z i :=
    fun w => Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h_mem_588, h_mem_588]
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


end witt_power_mem_filtered_product

open witt_power_mem_filtered_product in
theorem polynomial_specialization_lift : polynomial_evaluation_of_growth_and_substitution := by
  intro growth_duality_hypotheses_of_size_bounds prime_measure_data_1 d N n k a a' κ E hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _
    den num e u mon τ γ' t γ G hden hτ h_loc_5765 h_ne_zero_669 => ?_⟩
  have hc : ((d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 : ℕ) : ℝ) ≤ k' :=
    Nat.cast_le.2 hk'
  push_cast at hc
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_loc_1940 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h_loc_13491 : (0 : ℝ) ≤ E * N := by positivity
  have h_loc_25024 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
  have h_loc_17806 : (0 : ℝ) ≤ a' * κ := by positivity
  have hbound : ∀ x : ℝ, x ≤ 2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ →
      (d : ℝ) * x ≤ d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx has_matrix_derivative_at_ratio]
  have val_151 : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'
  have h_le_515 : k ≤ k' := le_trans (by omega) hk'
  have hb := prime_measure_data_1 p K α β σ μ (m + 1) d k' a E den num e u mon (Nat.succ_pos m) val_151
  have pf := fun i : Fin d => (growth_duality_hypotheses_of_size_bounds p K (m + 1)).2.2.2.1 (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))
    fun x y hxy => Sum.inl_injective (Prod.ext_iff.1 hxy).1
  choose 𝒳 h_loc_3096 h_loc_1030 h_loc_10267 h log_height_linear_family hhom h_arg_7018 using h_loc_5765
  have h_loc_22161 : ∀ i : Fin d, ∀ x ∈ associated_submodule_2 p K (m + 1) k (rel p K (m + 1) (den i) (num i)) * weight_filtration_1 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) x ∈
        associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon) * weight_filtration_1 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul] at h1
    have hdl : (weight_filtration_1 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap ≤ weight_filtration_1 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul ((hb i).2.2.2 k h_le_515 ha) (hdl hb')) h1
  have h_mem_1026 : ∀ i : Fin d, ∀ x ∈ (𝒳 i ⊔ associated_submodule_2 p K (m + 1) k (rel p K (m + 1) (den i) (num i))) * weight_filtration_1 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) x ∈
        ((𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap ⊔
          associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon)) * weight_filtration_1 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul, Submodule.map_sup] at h1
    have hdl : (weight_filtration_1 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap ≤ weight_filtration_1 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul (sup_le_sup le_rfl ((hb i).2.2.2 k h_le_515) ha) (hdl hb')) h1
  have h_loc_6417 : ∀ i : Fin d, denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i =
      disjoint_average_norm_dist_bounds p _ K (rename (fun l => ((.inl (.inl l) : parameter_index_type α β μ), i)) (map (witt_ghost_component_1 K m) (den i))) := by
    intro i
    rw [← witt_eval_rename, denominator_coordinate, Nat.add_sub_cancel]
    rfl
  have h_loc_22861 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))
      (sum_coordinate_data p K (m + 1) (β := β) (den i)) = denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i := by
    intro i
    rw [sum_coordinate_succ, (pf i).2.2.2.1, rename_rename, h_loc_6417]
    rfl
  have h_loc_7177 : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))
      (left_coordinate_data p K (m + 1) (β := β) u) = disjoint_average_norm_dist_bounds p _ K (X ((.inl (.inl u) : parameter_index_type α β μ), i)) := by
    intro i
    rw [left_coordinate_inclusion, (pf i).2.2.2.1, rename_X]
  have weighted_product_bound_congr : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))
      (disjoint_average_norm_dist_bounds p _ K (rename (fun s => Sum.inl (e s)) (h i))) = renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (h i) i := by
    intro i
    rw [(pf i).2.2.2.1, rename_rename]
    rfl
  have h_loc_10894 : ∀ l : parameter_index_type α β μ × Fin d, disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ × Fin d => m + 1) K (X l) ∈
      weight_filtration_1 p _ K 1 1 := fun l => lifted_variable_mem_weight_filtration_one m 1 l zero_le_one
  have hδ : ∀ i : Fin d, denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i ∈ weight_filtration_1 p _ K 1 N := by
    intro i
    rw [h_loc_6417]
    refine constant_depth_weight_filtration_mono_1 ?_ (mem_weight_filtration_of_total_degree m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((bivariate_total_degree_map_le _ _).trans (hden i))
  have hf : ∀ i : Fin d, renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (h i) i ∈ weight_filtration_1 p _ K 1 κ := by
    intro i
    refine constant_depth_weight_filtration_mono_1 ?_ (mem_weight_filtration_of_total_degree m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((hhom i).totalDegree_le)
  have hcong : ∀ (i : Fin d), ∀ q ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap,
      integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q ∈
        (Submodule.span K {integral_model_variable (β := β) (μ := μ) p K (m + 1) 2 i} ⊔
          associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon)) *
          weight_filtration_1 p _ K 1 (2 * E * (N + 1) + a + E + k : ℝ) := by
    intro i q hq
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨B, hB, h_loc_7348⟩ := h_loc_10267 i Q hQ
    have h_loc_7644 := h_loc_22161 i _ h_loc_7348
    rw [map_mul, map_pow, map_sub, map_mul, map_pow, h_loc_22861, h_loc_7177] at h_loc_7644
    have hq' := (pf i).1 1 k Q (h_loc_3096 i hQ)
    have hB' := (pf i).1 1 k B hB
    have hg : integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ∈ weight_filtration_1 p _ K 1 (N + 1 : ℝ) :=
      constant_depth_weight_filtration_mono_1 (by linarith) (h_loc_10894 _)
    have h_loc_19274 : integral_model_variable (β := β) (μ := μ) p K (m + 1) 0 i * denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i ∈
        weight_filtration_1 p _ K 1 (N + 1 : ℝ) := constant_depth_weight_filtration_mono_1 (le_of_eq (by ring)) (mul_mem_weight_filtration_add_2 (h_loc_10894 _) (hδ i))
    have h1 := pow_sub_pow_mem_weight_filtration (by linarith) hg h_loc_19274 (hb i).1 E
    have hU := (hb i).2.1
    have e1 : integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E *
          pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) Q =
        integral_model_variable (β := β) (μ := μ) p K (m + 1) 2 i *
            pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) B +
          ((integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
              (integral_model_variable (β := β) (μ := μ) p K (m + 1) 0 i * denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) Q +
            denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i ^ E *
                (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) Q -
                  disjoint_average_norm_dist_bounds p _ K (X ((.inl (.inl u) : parameter_index_type α β μ), i)) ^ a *
                    pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) B) *
              integral_model_variable (β := β) (μ := μ) p K (m + 1) 0 i ^ E +
            -(integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
                (integral_model_variable (β := β) (μ := μ) p K (m + 1) 0 i * denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              (disjoint_average_norm_dist_bounds p _ K (X ((.inl (.inl u) : parameter_index_type α β μ), i)) ^ a *
                pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) B) +
            -(integral_model_variable (β := β) (μ := μ) p K (m + 1) 2 i -
                disjoint_average_norm_dist_bounds p _ K (X ((.inl (.inl u) : parameter_index_type α β μ), i)) ^ a *
                  integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i)) B) := by
      ring
    rw [AlgHom.toLinearMap_apply, e1]
    refine add_mem (mem_mul_weight_filtration_mono_1 le_sup_left (by linarith)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hB')) (mem_mul_weight_filtration_mono_1 le_sup_right le_rfl ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact mem_mul_weight_filtration_mono_1 le_rfl (by linarith) (mul_mem_mul_weight_filtration h1 hq')
    · exact mem_mul_weight_filtration_mono_1 le_rfl (by linarith) (mul_mem_mul_weight_filtration h_loc_7644 (pow_mem_weight_filtration_4 (h_loc_10894 _) E))
    · exact mem_mul_weight_filtration_mono_1 le_rfl (by linarith)
        (mul_mem_mul_weight_filtration (neg_mem h1) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_loc_10894 _) a) hB'))
    · exact mem_mul_weight_filtration_mono_1 le_rfl (by linarith)
        (mul_mem_mul_weight_filtration (mem_mul_weight_filtration_2 le_rfl (neg_mem hU)) hB')
  have int_109 : ∀ q : Fin d → AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d), (∀ i, q i ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap) →
      ∏ i, integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        exp_bound_of_based_comparison p K (m + 1) k' den num e u a E mon τ γ G 1 := by
    intro q hq
    have h_ne_zero_1187 : ∀ i, q i ∈ weight_filtration_1 p _ K 1 k := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 1 k Q (h_loc_3096 i hQ)
    have h_loc_14150 : ∀ i, q i ∈ weight_filtration_1 p _ K (fun l : parameter_index_type α β μ × Fin d => τ l.1) γ' := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 _ γ' Q (h_loc_1030 i hQ)
    have h1 : ∏ i, integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈ weight_filtration_1 p _ K 1 k' := by
      have := fin_prod_mem_weight_filtration_mul Finset.univ (fun i => integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * 1 + k : ℝ)) fun i _ => mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_loc_10894 _) E) (h_ne_zero_1187 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact constant_depth_weight_filtration_mono_1 (by linarith [hbound (E * 1 + k) (by linarith)]) this
    have h2 : ∏ i, integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        weight_filtration_1 p _ K (fun l : parameter_index_type α β μ × Fin d => τ l.1) (γ 0) := by
      have := fin_prod_mem_weight_filtration_mul Finset.univ (fun i => integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * τ (.inr (.inl 1)) + γ' : ℝ)) fun i _ => mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (lifted_variable_mem_weight_filtration_one m
          (fun l : parameter_index_type α β μ × Fin d => τ l.1) ((.inr (.inl 1) : parameter_index_type α β μ), i) (hτ _).1) E) (h_loc_14150 i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine constant_depth_weight_filtration_mono_1 ?_ this
      linarith [h_ne_zero_669, show (d : ℝ) * (E * τ (.inr (.inl 1)) + γ') = d * (γ' + E * τ (.inr (.inl 1))) by ring]
    have hZ' : ∀ q' : Fin d → AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d),
        (∀ i, q' i ∈ Submodule.span K {integral_model_variable (β := β) (μ := μ) p K (m + 1) 2 i}) →
        ∏ i, (fun _ => (1 : AnalyticCoordinateData K (m + 1) (parameter_index_type α β μ × Fin d))) i * q' i ∈
          Submodule.span K {∏ i, integral_model_variable (β := β) (μ := μ) p K (m + 1) 2 i} := by
      intro q' hq'
      choose c hc' using fun i => Submodule.mem_span_singleton.1 (hq' i)
      refine Submodule.mem_span_singleton.2 ⟨∏ i, c i, ?_⟩
      simp only [one_mul, ← hc', smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    have h3 := polynomial_subspace_family_bound (fun i => Submodule.span K {integral_model_variable (β := β) (μ := μ) p K (m + 1) 2 i})
      (associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon))
      (Submodule.span K {∏ i, integral_model_variable (β := β) (μ := μ) p K (m + 1) 2 i}) (fun _ => 1)
      (fun i => integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
      (c := 2 * E * (N + 1) + a + E + k) (c₁ := E + k + 1) (c₂ := 0) (by linarith) (by linarith) le_rfl
      (fun i => (Submodule.span_singleton_le_iff_mem _ _).2 (constant_depth_weight_filtration_mono_1 (by linarith) (h_loc_10894 _)))
      (fun _ => one_mem_weight_filtration_zero_1 le_rfl) hZ' (fun i => hcong i (q i) (hq i))
      (fun i => constant_depth_weight_filtration_mono_1 (by linarith) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_loc_10894 _) E) (h_ne_zero_1187 i)))
    simp only [one_mul, Fintype.card_fin] at h3
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simp only [exists_alg_closed_valuation_extension, ite_true, pow_one]
    exact mem_mul_weight_filtration_mono_1 le_sup_left
      (by linarith [hbound (2 * E * (N + 1) + a + E + k + (E + k + 1) + 0) (by linarith)]) h3
  have h_loc_7467 := polynomial_subspace_family_bound
    (fun i => (𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i))).toLinearMap)
    (associated_submodule_2 p K (m + 1) k' (witt_coordinate_system p K (m + 1) den num e u a E mon))
    (exp_bound_of_based_comparison p K (m + 1) k' den num e u a E mon τ γ G 1)
    (fun i => integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E)
    (fun i => denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i ^ E *
      renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a')
    (c := k) (c₁ := E * N + a' * κ + k) (c₂ := E) matrix_comparison_of_local_data (by positivity) h_loc_1940
    (fun i => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact constant_depth_weight_filtration_mono_1 (by linarith) ((pf i).1 1 k Q (h_loc_3096 i hQ)))
    (fun i => constant_depth_weight_filtration_mono_1 (le_of_eq (mul_one _)) (pow_mem_weight_filtration_4 (h_loc_10894 _) E)) int_109
    (fun i => by
      have := h_mem_1026 i _ (h_arg_7018 i)
      rwa [map_mul, map_pow, map_pow, h_loc_22861, weighted_product_bound_congr] at this)
    (fun i => constant_depth_weight_filtration_mono_1 (by linarith) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hδ i) E) (pow_mem_weight_filtration_4 (hf i) a')))
  refine ⟨h, fun i => ⟨log_height_linear_family i, hhom i⟩, ?_⟩
  have heq : witt_coordinate_data (β := β) (μ := μ) p K (m + 1) den E *
      ∏ i, renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' =
      ∏ i, integral_model_variable (β := β) (μ := μ) p K (m + 1) 1 i ^ E * (denominator_coordinate (β := β) (μ := μ) p K (m + 1) den i ^ E *
        renamed_polynomial_coordinate (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a') := by
    rw [witt_coordinate_data, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [heq]
  rw [Fintype.card_fin] at h_loc_7467
  refine mem_mul_weight_filtration_mono_1 le_rfl ?_ h_loc_7467
  push_cast
  linarith [hbound (k + (E * N + a' * κ + k) + E) (by linarith)]

end w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
