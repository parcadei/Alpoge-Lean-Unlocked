module
public import P.UnivariateSpecializationCondition_M85885
public import P.CartierImageCondition_M76262
public import P.MemWeightFiltrationOfTotalDegree_M06200

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem constant_depth_weight_filtration_mono {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) : weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y := by
  intro Q hQ
  rw [mem_iff_support_weight_le] at hQ ⊢
  exact fun a ha => (hQ a ha).trans h

theorem mul_mem_submodule_weight_filtration {M : Submodule K (Pol_101 K dep)} {x y : Pol_101 K dep} {s t : ℝ} (hy : y ∈ weight_filtration_1 p dep K 1 t)
    (hx : x ∈ M * weight_filtration_1 p dep K 1 s) : y * x ∈ M * weight_filtration_1 p dep K 1 (s + t) := by
  refine Submodule.mul_induction_on (C := fun z => y * z ∈ M * weight_filtration_1 p dep K 1 (s + t)) hx (fun u hu w hw => ?_)
    (fun u w hu hw => ?_)
  · rw [show y * (u * w) = u * (w * y) by ring]
    exact Submodule.mul_mem_mul hu (mul_mem_weight_filtration_add_2 hw hy)
  · rw [mul_add]
    exact add_mem hu hw

theorem submodule_mul_mono {M M' N N' : Submodule K (Pol_101 K dep)} (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hu _ wed_100 => Submodule.mul_mem_mul (h₁ hu) (h₂ wed_100)

theorem associated_submodule_mono {n : ℕ} {κ : Type} (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) {k k' : ℕ} (h : k ≤ k') :
    associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (constant_depth_weight_filtration_mono (by exact_mod_cast h)))

variable [CharP K p]

theorem wronskian_bound_mono_order {n : ℕ} {κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (t : ℝ) {b b' : ℕ} (h : b ≤ b') :
    wronskian_bounds_of_group_data p K n t b r ≤ wronskian_bounds_of_group_data p K n t b' r :=
  Submodule.map_mono (inf_le_inf_left _ (constant_depth_weight_filtration_mono (by exact_mod_cast h)))

theorem mem_weight_filtration_total_degree_1 {n : ℕ} (hn : 0 < n) (h : MvPolynomial ι K) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) K h ∈ weight_filtration_1 p _ K 1 h.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.mem_weight_filtration_of_total_degree (p := p) m h 1 1 zero_le_one fun _ _ => le_rfl

theorem exists_reduction_degree_le {α β : Type} (n : ℕ) (den : MvPolynomial α (WittVector p K)) :
    ∃ h : MvPolynomial α K, h.totalDegree ≤ den.totalDegree ∧
      sum_coordinate_data p K n (β := β) den = disjoint_average_norm_dist_bounds p _ K (rename Sum.inl h) := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  haveI : CharP (AnalyticCoordinateData K n (α ⊕ β)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (AnalyticCoordinateData K n (α ⊕ β)) p := ExpChar.prime (Fact.out : p.Prime)
  let f : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  refine ⟨map f den, ?_, ?_⟩
  · simp only [totalDegree]
    exact Finset.sup_mono (support_map_subset f den)
  · have key : (iterateFrobenius (AnalyticCoordinateData K n (α ⊕ β)) p (n - 1)).comp ((WittVector.constantCoeff (p := p)).comp
        (witt_vector_mv_polynomial_eval p K fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a))) =
        (disjoint_average_norm_dist_bounds p (fun _ : α ⊕ β => n) K).toRingHom.comp ((rename Sum.inl).toRingHom.comp (map f)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · simp [witt_vector_mv_polynomial_eval, f, disjoint_average_norm_dist_bounds, iterateFrobenius_def, WittVector.map_coeff, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X, iterateFrobenius_def,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X, disjoint_average_norm_dist_bounds, aeval_X]
        rfl
    have := RingHom.congr_fun key den
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    exact this

theorem pull_inl_comp {n : ℕ} {σ α β : Type} (e : σ → α) (Q : AnalyticCoordinateData K n σ) :
    pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q = pull p K n Sum.inl (pull p K n e Q) := by
  rw [model_map_eq_rename, model_map_eq_rename, model_map_eq_rename, rename_rename]
  rfl

end

theorem polynomial_degree_estimate_8 : cleared_pull_mem_filtered_product := by
  intro n k θ a p _ K _ _ α β _ _ den num σ _ e T P Q γ A j _ hT h_mem_1968 hn hθ he hden hnum _ hS hP hj hQ hγ hA hV
    E k₁ k₂ hE hk₁ hk₂ I hI
  obtain ⟨-, -, -, h_loc_22416, -⟩ := hT p K n
  obtain ⟨h_arg_13206, h_arg_13851, -, -, -⟩ := h_loc_22416 (fun s => (Sum.inl (e s) : α ⊕ β)) (Sum.inl_injective.comp he)
  obtain ⟨h_arg_7432, -, -, h_arg_10754, -⟩ := h_loc_22416 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  obtain ⟨I', h_arg_13789, hI'⟩ := h_arg_13851 I
  obtain ⟨h₀, hh₀, hd₀⟩ := exists_reduction_degree_le (p := p) (β := β) n den
  obtain ⟨m, hm⟩ : ∃ m, m = a + θ := ⟨_, rfl⟩
  rw [← hm] at ⊢
  rw [hI', map_pow]
  set d := sum_coordinate_data p K n (β := β) den with hd
  set q := pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q with hq
  set a' := pull p K n (Sum.inl : α → α ⊕ β) A with ha'
  set Y := T (P ^ m) with hY
  have hdk : d ∈ weight_filtration_1 p _ K 1 k := by
    rw [hd₀]
    exact constant_depth_weight_filtration_mono (by exact_mod_cast ((totalDegree_rename_le _ _).trans hh₀).trans hden)
      (mem_weight_filtration_total_degree_1 hn _)
  have h_ne_zero_1187 : q ∈ weight_filtration_1 p _ K 1 k := h_arg_13206 1 k Q (mem_iff_support_weight_le.2 fun b hb => (mem_weighted_polynomial_subspace_iff.1 hQ b hb).le.trans hγ)
  have h_mem_125 : a' ∈ weight_filtration_1 p _ K 1 k := h_arg_7432 1 k A hA
  have h_le_4383 : pull p K n Sum.inl (disjoint_average_norm_dist_bounds p _ K h₀) = d := by rw [h_arg_10754, hd₀]
  have h_loc_10654 : pull p K n Sum.inl (pull p K n e Q) = q := (pull_inl_comp e Q).symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = m * (k * k + 2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨eval_eq_zero_of_aeval_eq_zero_of_indep, hbc⟩ : ∃ eval_eq_zero_of_aeval_eq_zero_of_indep, eval_eq_zero_of_aeval_eq_zero_of_indep = (2 * n * k + 2) * b' := ⟨_, rfl⟩
  obtain ⟨aeval_tower_eq_eval_map, normalized_weight_parameter_eq⟩ : ∃ aeval_tower_eq_eval_map, aeval_tower_eq_eval_map = n * (b' - θ) + j * m + n * θ := ⟨_, rfl⟩
  have h_loc_1755 : θ ≤ m := by omega
  have h_le_7287 : m ≤ b' := by rw [hb']; exact Nat.le_mul_of_pos_right m (by positivity)
  have h_le_2718 : θ ≤ b' := h_loc_1755.trans h_le_7287
  have hjm : j * m * k ≤ k * k * m := by nlinarith [Nat.mul_le_mul_right (m * k) hj]
  have h_loc_914 : flag_vanishing_condition p K n den num (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at h
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, pow_mul, ← mul_pow, h, mul_pow, sub_self]
  have h_le_6842 : d ^ (j * m) * q ^ m - a' ^ m * P ^ m ∈ weight_filtration_1 p _ K 1 b' := by
    refine Submodule.sub_mem _ (constant_depth_weight_filtration_mono ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hdk _) (pow_mem_weight_filtration_4 h_ne_zero_1187 _)))
      (constant_depth_weight_filtration_mono ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_125 _) (pow_mem_weight_filtration_4 hP _)))
    · have : j * m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · have : m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
  have hT₁ : T (d ^ (j * m) * q ^ m) = d ^ (j * m) * q ^ m * d ^ (n * θ) := by
    have h := hS.pull (disjoint_average_norm_dist_bounds p _ K h₀ ^ (j * m) * pull p K n e Q ^ m) 1
    rw [mul_one, hS.one, map_mul, map_pow, map_pow, h_le_4383, h_loc_10654] at h
    exact h
  have hT₂ : T (a' ^ m * P ^ m) = a' ^ m * Y := by
    have h := hS.pull (A ^ m) (P ^ m)
    rw [map_pow] at h
    exact h
  have h_le_1422 := hS.wronskian_bounds_of_group_data b' _ h_le_2718 h_le_6842 h_loc_914
  have hsplit : d ^ (n * (b' - θ)) * T (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) =
      d ^ aeval_tower_eq_eval_map * q ^ m - (d ^ (n * (b' - θ)) * a' ^ m) * Y := by
    rw [map_sub, hT₁, hT₂, normalized_weight_parameter_eq, pow_add, pow_add]
    ring
  rw [hsplit] at h_le_1422
  have h_mem_1820 : d ^ (n * (b' - θ)) * a' ^ m ∈ weight_filtration_1 p _ K 1 eval_eq_zero_of_aeval_eq_zero_of_indep := by
    refine constant_depth_weight_filtration_mono ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hdk _) (pow_mem_weight_filtration_4 h_mem_125 _))
    have h1 : n * (b' - θ) * k + m * k ≤ eval_eq_zero_of_aeval_eq_zero_of_indep := by
      have : n * (b' - θ) ≤ n * b' := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      rw [hbc]; nlinarith
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this ⊢
    linarith
  have h_le_5931 : θ - 1 + 1 = θ := by omega
  have h_loc_15676 : wronskian_bounds_of_group_data p K n θ b' (rel p K n den num) * weight_filtration_1 p _ K 1 (b' + n * k * b' : ℕ) ≤
      wronskian_bounds_of_group_data p K n ((θ - 1 + 1 : ℕ) : ℝ) eval_eq_zero_of_aeval_eq_zero_of_indep (rel p K n den num) * weight_filtration_1 p _ K 1 eval_eq_zero_of_aeval_eq_zero_of_indep := by
    rw [h_le_5931]
    refine submodule_mul_mono (wronskian_bound_mono_order _ _ ?_) (constant_depth_weight_filtration_mono ?_)
    · rw [hbc]
      exact Nat.le_mul_of_pos_left b' (by omega)
    · have : b' + n * k * b' ≤ eval_eq_zero_of_aeval_eq_zero_of_indep := by
        rw [hbc, show (2 * n * k + 2) * b' = (b' + n * k * b') + (b' + n * k * b') by ring]
        exact Nat.le_add_right _ _
      exact_mod_cast this
  have hout := h_mem_1968 hT p K n α β den num k aeval_tower_eq_eval_map (θ - 1) eval_eq_zero_of_aeval_eq_zero_of_indep (q ^ m) (d ^ (n * (b' - θ)) * a' ^ m) Y I' hn hden hnum
    h_mem_1820 (h_loc_15676 h_le_1422) (by rw [h_arg_13789]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hI)
  rw [h_le_5931, ← hd] at hout
  have h_le_1133 : aeval_tower_eq_eval_map * θ ≤ E := by
    refine le_trans ?_ hE
    have h1 : aeval_tower_eq_eval_map = n * b' + j * m := by
      rw [normalized_weight_parameter_eq, show n * (b' - θ) + j * m + n * θ = n * (b' - θ + θ) + j * m by ring, Nat.sub_add_cancel h_le_2718]
    have h2 : j * m ≤ b' := by
      rw [hb', mul_comm j m]
      exact Nat.mul_le_mul_left m (hj.trans (by linarith only [Nat.zero_le (k * k)]))
    have h3 : (n * b' + j * m) * θ ≤ (n + 1) * b' * θ := by
      refine Nat.mul_le_mul_right θ ?_
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left h2 _
    rw [h1, degree_weight_bound_1, ← hm]
    simpa [hb'] using h3
  have h_loc_8010 := mul_mem_submodule_weight_filtration (pow_mem_weight_filtration_4 hdk (E - aeval_tower_eq_eval_map * θ)) hout
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_le_1133] at h_loc_8010
  have hcast : ((θ - 1 : ℕ) : ℝ) = (θ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine submodule_mul_mono (sup_le_sup ?_ (associated_submodule_mono _ ?_)) (constant_depth_weight_filtration_mono ?_) h_loc_8010
  · apply le_of_eq
    rw [polynomial_model_submodule, hcast, hY, hm]
  · have h1 : (k + 2) * eval_eq_zero_of_aeval_eq_zero_of_indep = polynomial_degree_bound_7 n k θ a := by rw [polynomial_degree_bound_7, ← hm, hbc, hb']; ring
    calc eval_eq_zero_of_aeval_eq_zero_of_indep ≤ (k + 2) * eval_eq_zero_of_aeval_eq_zero_of_indep := Nat.le_mul_of_pos_left eval_eq_zero_of_aeval_eq_zero_of_indep (by omega)
      _ = polynomial_degree_bound_7 n k θ a := h1
      _ ≤ polynomial_degree_bound_7 n k θ a + k * E := Nat.le_add_right    _ _
      _ ≤ k₁ := hk₁
      _ ≤ k₂ := hk₂
  · have h1 : (k + 2) * eval_eq_zero_of_aeval_eq_zero_of_indep = polynomial_degree_bound_7 n k θ a := by rw [polynomial_degree_bound_7, ← hm, hbc, hb']; ring
    have h_loc_19613 : E = aeval_tower_eq_eval_map * θ + (E - aeval_tower_eq_eval_map * θ) := (Nat.add_sub_cancel' h_le_1133).symm
    have h2 : ((k + 2) * eval_eq_zero_of_aeval_eq_zero_of_indep + k * aeval_tower_eq_eval_map * θ : ℕ) + (E - aeval_tower_eq_eval_map * θ : ℕ) * k ≤ k₁ := by
      have e : (k + 2) * eval_eq_zero_of_aeval_eq_zero_of_indep + k * aeval_tower_eq_eval_map * θ + (E - aeval_tower_eq_eval_map * θ) * k = polynomial_degree_bound_7 n k θ a + k * E := by
        rw [← h1]
        conv_rhs => rw [h_loc_19613]
        ring
      rw [e]
      exact hk₁
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    linarith

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
