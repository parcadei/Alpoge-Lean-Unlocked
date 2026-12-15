import P.FiniteIndexData_M35784
import P.IntegralPolynomialExtensionLemma_M96875
import P.MemBinaryPadicWeightFiltrationOfLe_M92991

namespace w_arith.AllDegreesForm_1.height_bound_with_error
open NumberField Module

private theorem log_discriminant_nonneg_3 (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_add_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem number_field_extension_property_4 : number_field_extension_condition_5 := by
  intro F _ _
  have hd := one_le_one_add_log_finrank F
  have hD : 1 ≤ 1 + log_discriminant F := by linarith [log_discriminant_nonneg_3 F]
  refine ⟨by simp [number_field_bound, logarithmic_field_height], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold number_field_bound
    linarith [one_le_pow₀ (n := B) hd]
  · unfold recursive_complexity_bound number_field_bound
    ring
  · unfold number_field_bound
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end w_arith.AllDegreesForm_1.height_bound_with_error

noncomputable section
namespace w_arith.Variants_1.number_field_valuation_comparison_condition_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound w_arith.AllDegreesForm_1
  w_arith.AllDegreesForm_1.height_bound_with_error w_arith.V.is_adapted_family.WittBaseChange
open w_arith.V.is_adapted_family (weighted_witt_fraction_bound)

namespace homogeneous_family_of_growth_duality

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_weight_filtration_of_weight_le {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (exc_101 : 0 ≤ t) {Q : Pol_101 K dep}
    (hQ : Q ∈ weight_filtration_1 p dep K 1 c) : Q ∈ weight_filtration_1 p dep K ω (t * c) := by
  rw [mem_iff_support_weight_le] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) exc_101)
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have h_loc_17015 : 0 ≤ exists_monic_division_degree_bound p v := by unfold exists_monic_division_degree_bound; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) h_loc_17015
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem eval_witt_eq_aeval_frobenius (m : ℕ) {ι : Type} (x : WittCoordinateLift p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, lift_variable_eq_prime_power, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (ev_variable _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem witt_eval_frobenius (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (witt_ghost_component_1 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← ghost_component_eq_coeff_zero_pow, h, eval₂_comp_left, eval_map]
  rfl

theorem homogeneous_eq_sum_monomials {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_monic_17 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_monic_17 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem witt_evaluation_universal_support (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) K (map (witt_ghost_component_1 K m) (auxiliary_relation_polynomial den num e E mon q)) ∈
      associated_submodule_2 p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ => m + 1) K)
        (auxiliary_relation_polynomial den num e E mon i)) := by
  have h := witt_relation_mem_submodule (p := p) (K := K) m k hk (auxiliary_relation_polynomial den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem mapped_relation_evaluation (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → parameter_index_type α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ => n) K)
          (auxiliary_relation_polynomial den num e E mon (.inl l)) := by
  simp only [rel, witt_vector_mv_polynomial_eval, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      witt_eval_substitution,
    map_support_polynomial, auxiliary_relation_polynomial, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end homogeneous_family_of_growth_duality

open homogeneous_family_of_growth_duality in
set_option maxHeartbeats 1000000 in
theorem polynomial_degree_condition_holds_1 : homogeneous_family_of_growth_duality := by
  intro growth_duality_hypotheses_of_size_bounds N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden h_monic_17
      hsurj h_le_4907 h_loc_24378 eval2_smul_of_is_homogeneous
    h_loc_5765 h_ne_zero_669 h_loc_14981 h_loc_22332 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, h_loc_22416, -⟩ := growth_duality_hypotheses_of_size_bounds p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have analytic_condition_12 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have h_loc_13491 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_le_4380 : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_mem_802 : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have log_height_nat_cast_le_finrank_mul : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have val_151 : 1 ≤ k' := by nlinarith
  have h_le_515 : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have h_le_1024 : a + k ≤ c₀ := by omega
  have h_le_1066 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have exc_101 : 0 ≤ t := (h_le_4907 (.inl (.inl u))).trans (h_loc_24378 (.inl u))
  have h_loc_16587 : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  push_cast at h_loc_16587
  have h_loc_1173 : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have h_loc_19063 : (k : ℝ) ≤ k' := by exact_mod_cast h_le_515
  have h_loc_23735 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast h_le_1024
  have h_loc_3804 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast h_le_1066
  have h_loc_1940 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hne_106 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_lt_1251 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold weighted_witt_fraction_bound at h_loc_5765
  obtain ⟨𝒳, h_arg_232, h_arg_711, hloc, h, log_height_linear_family, hhom, htop⟩ := h_loc_5765
  set r : WittCoordinateLift p (β ⊕ Unit ⊕ μ × μ) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : parameter_index_type α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (auxiliary_relation_polynomial den num e E mon i) with hr
  set U : ℕ → Unit → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : parameter_index_type α β μ => m + 1) := fun j _ =>
    disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (X (distinguished_sum_index (β := β) (μ := μ) u j)) ^
      capped_power a G j with hU
  set rational_matrix_point_condition := associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k' r with log_size_le
  set Z := fun j => null p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k' r τ γ U j with int_109
  have hx' : ∀ Q ∈ Z 3, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : parameter_index_type α β μ => m + 1) x Q = 0 := hx
  set variable_degree_and_coeff_sum_le := fun l : parameter_index_type α β μ => disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (X l) with h_le_7290
  set representation_bound := disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (rename (Sum.inl ∘ Sum.inl) (map (witt_ghost_component_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) m) den)) with h_loc_20842
  set finite_feature_condition := disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : parameter_index_type α β μ)) h) with h_loc_24104
  set P := pull p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (Sum.inl : α ⊕ β → parameter_index_type α β μ) with hP
  have h_loc_8069 := h_loc_22416 (Sum.inl : α ⊕ β → parameter_index_type α β μ) Sum.inl_injective
  have hR1 : variable_degree_and_coeff_sum_le (.inr (.inl 1)) - (1 + variable_degree_and_coeff_sum_le (.inr (.inl 0)) * representation_bound ^ E) ∈ rational_matrix_point_condition := by
    have h1 := witt_evaluation_universal_support den num e E mon m k' val_151 (.inr (.inl ()))
    simp only [auxiliary_relation_polynomial, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have h_loc_21996 : ∀ b j, variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, true)))) - (variable_degree_and_coeff_sum_le (.inr (.inr (.inl b))) *
      disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : parameter_index_type α β μ))
            (monomial (mon j) (1 : PrimeLocalAnalysis.padic_matrix_set_transform p))) +
      variable_degree_and_coeff_sum_le (.inr (.inl 2)) * variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, false))))) ∈ rational_matrix_point_condition := by
    intro b j
    have h1 := witt_evaluation_universal_support den num e E mon m k' val_151 (.inr (.inr (b, j)))
    simp only [auxiliary_relation_polynomial, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have h_loc_6642 : ∀ (ω : parameter_index_type α β μ → ℝ) c A,
      A ∈ weight_filtration_1 p (fun _ : α ⊕ β => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (ω ∘ Sum.inl) c →
      P A ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω c :=
          fun ω c A hA => h_loc_8069.1 ω c A hA
  have hP1 : ∀ c A, A ∈ weight_filtration_1 p (fun _ : α ⊕ β => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 c →
      P A ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 c :=
          fun c A hA => h_loc_8069.1 1 c A hA
  have h_loc_17442 : ∀ f : MvPolynomial (α ⊕ β) (PrimeLocalAnalysis.padic_matrix_set_transform p),
      P (disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) f) = disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename Sum.inl f) := h_loc_8069.2.2.2.1
  have h_loc_3838 : (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k (rel p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) den num)).map
      P.toLinearMap ≤ rational_matrix_point_condition :=
    (Submodule.map_mono (witt_associated_submodule_mono h_le_515 _)).trans
        (h_loc_8069.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [mapped_relation_evaluation den num e E mon (m + 1) l])
  have h_loc_5735 : ∀ (M : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * weight_filtration_1 p (fun _ : α ⊕ β => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 c →
        P A ∈ M.map P.toLinearMap * weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have h_loc_8727 : P (sum_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) den) = representation_bound := by
    rw [sum_coordinate_succ, h_loc_17442, rename_rename]
  have h_loc_14659 : P (left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) u) = variable_degree_and_coeff_sum_le (.inl (.inl u)) := by
    rw [left_coordinate_inclusion, h_loc_17442, rename_X]
  have h_loc_15897 : P (disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename (fun s => Sum.inl (e s)) h)) = finite_feature_condition := by
    rw [h_loc_17442, rename_rename]
    rfl
  have hX1 : ∀ l, variable_degree_and_coeff_sum_le l ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := fun l => by
    simpa using lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) m (1 : parameter_index_type α β μ → ℝ) l
        (by norm_num)
  have h_loc_1030 : ∀ l, variable_degree_and_coeff_sum_le l ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (τ l) :=
    fun l => lifted_variable_mem_weight_filtration_one m τ l (h_le_4907 l)
  have h_le_6221 : (rename (Sum.inl ∘ Sum.inl : α → parameter_index_type α β μ)
      (map (witt_ghost_component_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((bivariate_total_degree_map_le _ den).trans hden)
  have h_mem_2154 : representation_bound ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N := by
    refine constant_depth_weight_filtration_mono_1 ?_ (mem_weight_filtration_of_total_degree m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast h_le_6221
  have h_mem_1781 : representation_bound ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ (t * N) := by
    refine constant_depth_weight_filtration_mono_1 ?_ (mem_weight_filtration_of_total_degree m _ τ t exc_101 fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_le_6221) exc_101
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact h_loc_24378 _
  have h_mem_2533 : finite_feature_condition ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 κ := by
    refine constant_depth_weight_filtration_mono_1 ?_ (mem_weight_filtration_of_total_degree m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have h_loc_21835 : left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) u ∈ weight_filtration_1 p (fun _ : α ⊕ β => m + 1)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
    rw [left_coordinate_inclusion]
    simpa using lifted_variable_mem_weight_filtration_one (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have h_loc_10578 : ∀ f, U 0 f = variable_degree_and_coeff_sum_le (.inr (.inl 1)) := fun _ => pow_one _
  have dedekind_valuation : ∀ f, U 1 f = variable_degree_and_coeff_sum_le (.inl (.inl u)) ^ a := fun _ => rfl
  have double_le_scaled_pow : ∀ f, U 2 f = variable_degree_and_coeff_sum_le (.inr (.inl 2)) ^ G := fun _ => rfl
  have h_mem_1151 : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, h_arg_9547⟩ := hloc Q hQ
    have h_le_6454 : Q - left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) u ^ a * B ∈
        weight_filtration_1 p (fun _ : α ⊕ β => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (a + k) :=
      sub_mem (constant_depth_weight_filtration_mono_1 (by linarith) (h_arg_232 hQ))
        (constant_depth_weight_filtration_mono_1 (le_of_eq (by ring)) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_21835 a) hB))
    have h_loc_19448 : P (Q - left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) u ^ a * B) =
        P Q - variable_degree_and_coeff_sum_le (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, h_loc_14659]
    have h_loc_2516 : representation_bound ^ E * P (Q - left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) u ^ a * B) ∈
        rational_matrix_point_condition * weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
      have h1 := h_loc_5735 _ k _ h_arg_9547
      rw [map_mul, map_pow, h_loc_8727] at h1
      exact mul_le_mul' h_loc_3838 le_rfl h1
    have h_loc_1991 : P (Q - left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine weight_filtration_estimate_1 (j := 0) (constant_depth_weight_filtration_mono_1 (by linarith) (hP1 _ _ h_le_6454)) ?_ fun f => ?_
      · have h1 := h_loc_6642 τ _ _ (mem_weight_filtration_of_weight_le (ω := τ ∘ Sum.inl) (fun l => h_loc_24378 l) exc_101 h_le_6454)
        refine constant_depth_weight_filtration_mono_1 ?_ h1
        nlinarith
      · rw [h_loc_10578 f]
        exact mem_mul_of_le_of_le le_sup_left le_rfl
            (weight_filtration_product_bound_1 (N := rational_matrix_point_condition) le_rfl (k := 0)
          (mem_mul_weight_filtration_2 le_rfl hR1) (hX1 _) (hP1 _ _ h_le_6454) h_loc_2516 (by linarith) (by linarith)
              (by linarith))
    refine weight_filtration_estimate_1 (j := 1) (constant_depth_weight_filtration_mono_1 h_loc_19063 (hP1 _ _ (h_arg_232 hQ)))
      (constant_depth_weight_filtration_mono_1 h_loc_14981 (h_loc_6642 τ _ _ (h_arg_711 hQ))) fun f => ?_
    rw [dedekind_valuation f, show P Q = variable_degree_and_coeff_sum_le (.inl (.inl u)) ^ a * P B + P
        (Q - left_coordinate_data p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (β := β) u ^ a * B)
      by rw [h_loc_19448]; ring]
    refine add_mem ?_ (mem_mul_weight_filtration_2 (by linarith) (Submodule.mem_sup_right h_loc_1991))
    exact mem_mul_of_le_of_le (le_sup_left.trans le_sup_left) (constant_depth_weight_filtration_mono_1 h_loc_19063)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => h_mem_1151 Q hQ
  have h_mem_1482 : representation_bound ^ E * finite_feature_condition ^ a' ∈ (Z 2 ⊔ rational_matrix_point_condition) * weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    have h1 := h_loc_5735 _ k _ htop
    rw [map_mul, map_pow, map_pow, h_loc_8727, h_loc_15897, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV h_loc_3838) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have h_loc_17466 : finite_feature_condition = ∑ j, α' j • disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : parameter_index_type α β μ))
          (monomial (mon j) (1 : PrimeLocalAnalysis.padic_matrix_set_transform p))) := by
    have h1 := congrArg (fun F => disjoint_average_norm_dist_bounds p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : parameter_index_type α β μ)) F))
          (homogeneous_eq_sum_monomials mon h_monic_17 hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_loc_17797 : ∀ (b : μ) (flag : Bool), ∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, flag)))) ∈
      weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have h_loc_17468 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, representation_bound ^ E * (∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, true)))) - (variable_degree_and_coeff_sum_le (.inr (.inr (.inl b))) * finite_feature_condition +
        variable_degree_and_coeff_sum_le (.inr (.inl 2)) * ∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, false))))) ∈ rational_matrix_point_condition := by
      rw [h_loc_17466, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (h_loc_21996 b j)
    have hx2 : variable_degree_and_coeff_sum_le (.inr (.inr (.inl b))) * finite_feature_condition ∈ weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (κ + 2) :=
      constant_depth_weight_filtration_mono_1 (by linarith) (mul_mem_weight_filtration_add_2 (hX1 _) h_mem_2533)
    have hz2 : variable_degree_and_coeff_sum_le (.inr (.inl 2)) * ∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, false)))) ∈
        weight_filtration_1 p (fun _ : parameter_index_type α β μ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (κ + 2) :=
      constant_depth_weight_filtration_mono_1 (by linarith) (mul_mem_weight_filtration_add_2 (hX1 _) (h_loc_17797 b false))
    have hdiff := pow_sub_pow_mem_weight_filtration (M := rational_matrix_point_condition) (by linarith)
        (constant_depth_weight_filtration_mono_1 (by linarith) (h_loc_17797 b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine weight_filtration_estimate_1 (j := 2) ?_ ?_ fun f => ?_
    · refine constant_depth_weight_filtration_mono_1 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_2154 E) (pow_mem_weight_filtration_4 (h_loc_17797 b true) (a' + G)))
      push_cast
      nlinarith
    · refine constant_depth_weight_filtration_mono_1 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_1781 E) (pow_mem_weight_filtration_4 (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (constant_depth_weight_filtration_mono_1 (eval2_smul_of_is_homogeneous b j) (h_loc_1030 _))) (a' + G)))
      push_cast
      nlinarith
    rw [double_le_scaled_pow f, show representation_bound ^ E * (∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (variable_degree_and_coeff_sum_le
          (.inr (.inr (.inl b))) * finite_feature_condition +
        variable_degree_and_coeff_sum_le (.inr (.inl 2)) * ∑ j, α' j • variable_degree_and_coeff_sum_le
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * representation_bound ^ E +
      representation_bound ^ E * (variable_degree_and_coeff_sum_le (.inr (.inr (.inl b))) * finite_feature_condition +
        variable_degree_and_coeff_sum_le (.inr (.inl 2)) * ∑ j, α' j • variable_degree_and_coeff_sum_le (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (mem_mul_weight_filtration_mono_1 (le_sup_right.trans le_sup_left) ?_
        (mul_mem_mul_weight_filtration hdiff (pow_mem_weight_filtration_4 h_mem_2154 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have combine_arithmetic_bounds : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : parameter_index_type α β μ => m + 1),
        representation_bound ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : parameter_index_type α β μ => m + 1))) =
        (a' + G).choose i • (representation_bound ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : parameter_index_type α β μ => m + 1),
          representation_bound ^ E * ((y * finite_feature_condition) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (representation_bound ^ E * finite_feature_condition ^ a') * (y ^ (a' + j) * finite_feature_condition ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine mem_mul_weight_filtration_mono_1 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mul_mem_mul_weight_filtration h_mem_1482 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hX1 _) _) (pow_mem_weight_filtration_4 h_mem_2533 j))
            (pow_mem_weight_filtration_4 hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub combine_arithmetic_bounds]
        push_cast
        ring
      rw [hc]
      push_cast
      have h_loc_11162 : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : parameter_index_type α β μ => m + 1),
        representation_bound ^ E * (y ^ i * (variable_degree_and_coeff_sum_le (.inr (.inl 2)) * z) ^ (G + q)) =
          variable_degree_and_coeff_sum_le (.inr (.inl 2)) ^ G * (representation_bound ^ E * y ^ i * z ^ G * (variable_degree_and_coeff_sum_le (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine mem_mul_of_le_of_le (le_sup_left.trans le_sup_left) (constant_depth_weight_filtration_mono_1 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_2154 E) (pow_mem_weight_filtration_4 hx2 i)) (pow_mem_weight_filtration_4 (h_loc_17797 b false) G))
              (pow_mem_weight_filtration_4 hz2 q)))
      have h_le_91 : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have h_loc_16563 : ∀ l, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : parameter_index_type α β μ => m + 1) x (variable_degree_and_coeff_sum_le l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [h_le_7290, eval_witt_eq_aeval_frobenius, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have h_loc_14399 : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have h_loc_2247 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have dif_105 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [dif_105]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply log_height_linear_family
    rw [homogeneous_eq_sum_monomials mon h_monic_17 hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have height_bihomogeneous_le : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    have h_loc_618 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← szp_100 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_loc_15541 := RingHom.map_det (iterateFrobenius (PrimeLocalAnalysis.padic_matrix_set_transform p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_loc_15541]
      exact h_loc_618
    exact h_loc_2247 ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := height_bihomogeneous_le
  have exi_115 := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at exi_115
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) exi_115
  · rw [h_loc_20842, eval_witt_eq_aeval_frobenius, eval_rename]
    have h2 := pow_ne_zero (p ^ m) h_loc_14399
    rw [witt_eval_frobenius] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, h_loc_16563]
    exact hb

end w_arith.Variants_1.number_field_valuation_comparison_condition_1

end
