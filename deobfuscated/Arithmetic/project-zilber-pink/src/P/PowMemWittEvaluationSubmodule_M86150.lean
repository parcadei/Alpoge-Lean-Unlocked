import Mathlib
import P.CompatibleValuationFamily_M90262

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.PolynomialSpan_1

open Finset

noncomputable section

variable {n : ℕ} (τ : ℂ → Fin n → ℂ) (Adj_101 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)

theorem frame_generator_lift_property {D E : ℕ} {S' : Finset (Fin n)} (β : Fin 8 → ℕ)
    (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) (a : Fin n → ℕ) (ha : ∀ k, k ∉ S' → a k = 0)
    (hE : ∀ k, a k ≤ E) : (fun u : Adj_101 => mono τ x β a (u : ℂ)) ∈ evaluation_subspace τ Adj_101 x D E S' :=
  Submodule.subset_span ⟨β, hβ, a, ha, hE, rfl⟩

theorem mem_evaluation_subspace_congr {D E D' E' : ℕ} {S' : Finset (Fin n)} {f : Adj_101 → ℂ}
    (h : f ∈ evaluation_subspace τ Adj_101 x D E S') (hD : D = D') (hE : E = E') : f ∈ evaluation_subspace τ Adj_101 x D' E' S' :=
  hD ▸ hE ▸ h

theorem mul_mem_bounded_indices (β β' : Fin 8 → ℕ) (a a' : Fin n → ℕ) (u : ℂ) :
    mono τ x β a u * mono τ x β' a' u = mono τ x (β + β') (a + a') u := by
  simp only [mono, pow_smul_mem_filtration, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem mul_mem_evaluation_subspace {D E D' E' : ℕ} {S' : Finset (Fin n)} {f g : Adj_101 → ℂ}
    (hf : f ∈ evaluation_subspace τ Adj_101 x D E S') (hg : g ∈ evaluation_subspace τ Adj_101 x D' E' S') :
    f * g ∈ evaluation_subspace τ Adj_101 x (D + D') (E + E') S' := by
  have key : evaluation_subspace τ Adj_101 x D E S' * evaluation_subspace τ Adj_101 x D' E' S' ≤ evaluation_subspace τ Adj_101 x (D + D') (E + E') S' := by
    unfold evaluation_subspace
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨f, ⟨β, hβ, a, ha, h_mem_2379, rfl⟩, g, ⟨β', hβ', a', ha', h_le_2828, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨β + β', ?_, a + a', ?_, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hβ hβ' ⊢
      simp [Finset.sum_add_distrib, hβ, hβ']
    · intro k hk
      simp [ha k hk, ha' k hk]
    · intro k
      exact Nat.add_le_add (h_mem_2379 k) (h_le_2828 k)
    · funext u
      exact mul_mem_bounded_indices τ x β β' a a' u
  exact key (Submodule.mul_mem_mul hf hg)

theorem exists_unit_scalar_local_factorization {S' : Finset (Fin n)} : (1 : Adj_101 → ℂ) ∈ evaluation_subspace τ Adj_101 x 0 0 S' := by
  have h := frame_generator_lift_property τ Adj_101 x (S' := S') (D := 0) (E := 0) (0 : Fin 8 → ℕ) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => le_refl _)
  convert h using 1
  funext u
  simp [mono, pow_smul_mem_filtration]

theorem pow_mem_witt_evaluation_submodule {S' : Finset (Fin n)} {p : Adj_101 → ℂ} (hp : p ∈ evaluation_subspace τ Adj_101 x 1 1 S') (m : ℕ) :
    p ^ m ∈ evaluation_subspace τ Adj_101 x m m S' := by
  induction m with
  | zero => simpa using exists_unit_scalar_local_factorization τ Adj_101 x
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_evaluation_subspace τ Adj_101 x ih hp

theorem coordinate_mem_linear_filtration {E : ℕ} {S' : Finset (Fin n)} (j : Fin 8) :
    (fun u : Adj_101 => ((x u j : ℤ) : ℂ)) ∈ evaluation_subspace τ Adj_101 x 1 E S' := by
  have h := frame_generator_lift_property τ Adj_101 x (S' := S') (D := 1) (E := E) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => Nat.zero_le _)
  convert h using 1
  funext u
  simp [mono, pow_smul_mem_filtration, Pi.single_apply]

theorem mul_mem_evaluation_subspace_1 {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n) (hk : k ∈ S') :
    (fun u : Adj_101 => ((x u j : ℤ) : ℂ) * τ u k) ∈ evaluation_subspace τ Adj_101 x 1 1 S' := by
  have h := frame_generator_lift_property τ Adj_101 x (S' := S') (D := 1) (E := 1) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) (Pi.single k 1)
    (fun l hl => by
      have : l ≠ k := fun h => hl (h ▸ hk)
      simp [this])
    (fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl])
  convert h using 1
  funext u
  simp [mono, pow_smul_mem_filtration, Pi.single_apply]

theorem coordinate_mul_mem_evaluation_subspace {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n)
    (hk : k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ Adj_101, τ u k = w) :
    (fun u : Adj_101 => ((x u j : ℤ) : ℂ) * τ u k) ∈ evaluation_subspace τ Adj_101 x 1 1 S' := by
  rcases hk with hk | ⟨w, hw⟩
  · exact mul_mem_evaluation_subspace_1 τ Adj_101 x j k hk
  · have h := Submodule.smul_mem _ w (coordinate_mem_linear_filtration τ Adj_101 x (E := 1) (S' := S') j)
    convert h using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw u u.2, mul_comm]

theorem mono_factor_coordinate (β : Fin 8 → ℕ) (a : Fin n → ℕ) (v : Fin n) (u : ℂ) :
    mono τ x β a u = mono τ x β (Function.update a v 0) u * τ u v ^ (a v) := by
  unfold mono
  rw [Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ a k),
    Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ Function.update a v 0 k)]
  have h : ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ Function.update a v 0 k =
      ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ a k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (by simpa using hk)]
  rw [h]
  simp only [Function.update_self, pow_zero, one_mul]
  ring

theorem adjoint_orbit_weight_relation {S' : Finset (Fin n)} (v : Fin n) {p p' p'' : Adj_101 → ℂ}
    (hp : p ∈ evaluation_subspace τ Adj_101 x 1 1 S') (hp' : p' ∈ evaluation_subspace τ Adj_101 x 1 1 S') (hp'' : p'' ∈ evaluation_subspace τ Adj_101 x 1 1 S')
    (hrel : ∀ u : Adj_101, p u * τ u v ^ 2 = p' u * τ u v + p'' u) (m : ℕ) :
    ∃ A ∈ evaluation_subspace τ Adj_101 x m m S', ∃ B ∈ evaluation_subspace τ Adj_101 x m m S',
      ∀ u : Adj_101, p u ^ m * τ u v ^ m = A u + B u * τ u v := by
  induction m with
  | zero =>
    refine ⟨1, exists_unit_scalar_local_factorization τ Adj_101 x, 0, Submodule.zero_mem _, fun u => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    refine ⟨B * p'', mul_mem_evaluation_subspace τ Adj_101 x hB hp'', A * p + B * p',
      Submodule.add_mem _ (mul_mem_evaluation_subspace τ Adj_101 x hA hp) (mul_mem_evaluation_subspace τ Adj_101 x hB hp'), fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (p u * τ u v) * hAB u + B u * hrel u

theorem finrank_le_two_mul_of_le_sup (V W : Submodule ℂ (Adj_101 → ℂ)) (c complex_differentiable_iff_antilinear_zero : Adj_101 → ℂ) (hc : ∀ u, c u ≠ 0)
    (h : V.map (LinearMap.mulLeft ℂ c) ≤ W ⊔ W.map (LinearMap.mulLeft ℂ complex_differentiable_iff_antilinear_zero)) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro f g hfg
    funext u
    have := congrFun hfg u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply] at this
    exact mul_left_cancel₀ (hc u) this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  calc Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ c))
      ≤ Module.finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ complex_differentiable_iff_antilinear_zero)) := Submodule.finrank_mono h
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ complex_differentiable_iff_antilinear_zero)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ W :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    _ = 2 * Module.finrank ℂ W := by ring

theorem finrank_le_sum_of_le_isup {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → Submodule ℂ (Adj_101 → ℂ)) :
    ∀ V : Submodule ℂ (Adj_101 → ℂ), V ≤ ⨆ i ∈ s, N i →
      Module.finrank ℂ V ≤ ∑ i ∈ s, Module.finrank ℂ (N i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, le_bot_iff] at hV
    subst hV
    simp
  | insert a s ha ih =>
    intro V hV
    rw [Finset.iSup_insert] at hV
    rw [Finset.sum_insert ha]
    calc Module.finrank ℂ V ≤ Module.finrank ℂ ↥(N a ⊔ ⨆ i ∈ s, N i) := Submodule.finrank_mono hV
      _ ≤ Module.finrank ℂ (N a) + Module.finrank ℂ ↥(⨆ i ∈ s, N i) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left (ih _ le_rfl) _

theorem evaluation_subspace_finrank_bound (D E : ℕ) (S' : Finset (Fin n)) :
    Module.finrank ℂ (evaluation_subspace τ Adj_101 x D E S') ≤
      (E + 1) ^ S'.card * Module.finrank ℂ (evaluation_subspace τ Adj_101 x D 0 ∅) := by
  classical
  let A : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun k => if k ∈ S' then Finset.range (E + 1) else {0})
  let N : (Fin n → ℕ) → Submodule ℂ (Adj_101 → ℂ) := fun a =>
    (evaluation_subspace τ Adj_101 x D 0 ∅).map (LinearMap.mulLeft ℂ (fun u : Adj_101 => ∏ k, τ u k ^ a k))
  have hle : evaluation_subspace τ Adj_101 x D E S' ≤ ⨆ a ∈ A, N a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, a, ha, h_mem_2379, rfl⟩
    have h_le_6884 : a ∈ A := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k ∈ S'
      · simp only [hk, if_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (h_mem_2379 k)
      · simp only [hk, if_false, Finset.mem_singleton]
        exact ha k hk
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem h_le_6884 ?_)
    refine ⟨fun u : Adj_101 => mono τ x β 0 (u : ℂ),
      frame_generator_lift_property τ Adj_101 x β hβ 0 (fun _ _ => rfl) (fun _ => le_refl _), ?_⟩
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    ring
  calc Module.finrank ℂ (evaluation_subspace τ Adj_101 x D E S') ≤ ∑ a ∈ A, Module.finrank ℂ (N a) :=
        finrank_le_sum_of_le_isup Adj_101 A N _ hle
    _ ≤ ∑ _a ∈ A, Module.finrank ℂ (evaluation_subspace τ Adj_101 x D 0 ∅) :=
        Finset.sum_le_sum (fun a _ => Submodule.finrank_map_le _ _)
    _ = A.card * Module.finrank ℂ (evaluation_subspace τ Adj_101 x D 0 ∅) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (E + 1) ^ S'.card * Module.finrank ℂ (evaluation_subspace τ Adj_101 x D 0 ∅) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hc : ∀ k, (if k ∈ S' then Finset.range (E + 1) else ({0} : Finset ℕ)).card =
            if k ∈ S' then E + 1 else 1 := by
          intro k
          split_ifs <;> simp
        simp only [hc]
        rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem linear_map_of_spanning_kernel (a b : ℤ) (t : ℂ) (ht : 0 < t.im) (h : (a : ℂ) * t + b = 0) : a = 0 ∧ b = 0 := by
  have has_fderiv_at_im_of_has_deriv_at : (a : ℝ) * t.im = 0 := by simpa using congrArg Complex.im h
  have ha : a = 0 := by
    rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact_mod_cast h1
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  simpa using h

end

end EllipticFunctionArithmetic.H.PolynomialSpan_1

namespace EllipticFunctionArithmetic.H

open EllipticFunctionArithmetic.H.PolynomialSpan_1

theorem finite_module_criterion : differential_polynomial_relation_2 := by
  intro n τ Adj_101 x S' v D E hq
  obtain ⟨p, p', p'', hp, hp', hp'', eva_108, hrel⟩ := hq
  refine finrank_le_two_mul_of_le_sup Adj_101 _ (evaluation_subspace τ Adj_101 x (D + E) (2 * E) S') (p ^ E) (fun u : Adj_101 => τ u v)
    (fun u => pow_ne_zero _ (eva_108 u)) ?_
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨β, hβ, a, ha, h_mem_2379, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := adjoint_orbit_weight_relation τ Adj_101 x v hp hp' hp'' hrel (a v)
  have hm : a v ≤ E := h_mem_2379 v
  set g' : Adj_101 → ℂ := fun u => mono τ x β (Function.update a v 0) (u : ℂ) with hg'
  have h_mem_417 : g' ∈ evaluation_subspace τ Adj_101 x D E S' := by
    refine frame_generator_lift_property τ Adj_101 x β hβ _ (fun k hk => ?_) (fun k => ?_)
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]
        exact ha k (by simp [hkv, hk])
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]; exact h_mem_2379 k
  have h_loc_19534 := pow_mem_witt_evaluation_submodule τ Adj_101 x hp (E - a v)
  have h1 : g' * p ^ (E - a v) * A ∈ evaluation_subspace τ Adj_101 x (D + E) (2 * E) S' :=
    mem_evaluation_subspace_congr τ Adj_101 x (mul_mem_evaluation_subspace τ Adj_101 x (mul_mem_evaluation_subspace τ Adj_101 x h_mem_417 h_loc_19534) hA) (by omega) (by omega)
  have h2 : g' * p ^ (E - a v) * B ∈ evaluation_subspace τ Adj_101 x (D + E) (2 * E) S' :=
    mem_evaluation_subspace_congr τ Adj_101 x (mul_mem_evaluation_subspace τ Adj_101 x (mul_mem_evaluation_subspace τ Adj_101 x h_mem_417 h_loc_19534) hB) (by omega) (by omega)
  have heq : (LinearMap.mulLeft ℂ (p ^ E)) (fun u : Adj_101 => mono τ x β a (u : ℂ)) =
      g' * p ^ (E - a v) * A + (LinearMap.mulLeft ℂ (fun u : Adj_101 => τ u v)) (g' * p ^ (E - a v) * B) := by
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hg']
    rw [mono_factor_coordinate τ x β a v]
    have ten_101 : p u ^ E = p u ^ (E - a v) * p u ^ a v := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [ten_101]
    linear_combination (mono τ x β (Function.update a v 0) (u : ℂ) * p u ^ (E - a v)) * hAB u
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)

theorem finite_index_selection : differential_polynomial_estimate := by
  intro n τ Adj_101 x s i k v S' wed_100 has_fderiv_at_im_of_has_deriv_at hrel aev_102 hk hi
  have exists_uniform_residue_bound : ∀ a b : Fin 2, (fun u : Adj_101 => ((binary_matrix_block s (x u) a b : ℤ) : ℂ)) ∈ evaluation_subspace τ Adj_101 x 1 1 S' :=
    fun a b => coordinate_mem_linear_filtration τ Adj_101 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩
  have h_loc_15990 : ∀ (a b : Fin 2) (w : Fin n), (w ∈ S' ∨ ∃ c : ℂ, ∀ u ∈ Adj_101, τ u w = c) →
      (fun u : Adj_101 => ((binary_matrix_block s (x u) a b : ℤ) : ℂ) * τ u w) ∈ evaluation_subspace τ Adj_101 x 1 1 S' :=
    fun a b w hw => coordinate_mul_mem_evaluation_subspace τ Adj_101 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩ w hw
  by_cases hik : i = k
  ·
    subst hik
    have h_loc_18471 : v = i := by rcases wed_100 with h | h <;> exact h
    subst h_loc_18471
    refine ⟨fun u : Adj_101 => ((binary_matrix_block s (x u) 1 0 : ℤ) : ℂ),
      fun u : Adj_101 => ((binary_matrix_block s (x u) 0 0 : ℤ) : ℂ) - ((binary_matrix_block s (x u) 1 1 : ℤ) : ℂ),
      fun u : Adj_101 => ((binary_matrix_block s (x u) 0 1 : ℤ) : ℂ), exists_uniform_residue_bound 1 0, Submodule.sub_mem _ (exists_uniform_residue_bound 0 0) (exists_uniform_residue_bound 1 1),
      exists_uniform_residue_bound 0 1, ?_, ?_⟩
    · intro u h0
      have hr := (hrel u u.2).2
      have h_loc_23187 : ((binary_matrix_block s (x u) 1 0 : ℤ) : ℂ) = 0 := h0
      have hc : binary_matrix_block s (x u) 1 0 = 0 := by exact_mod_cast h_loc_23187
      rw [h_loc_23187] at hr
      have h' : ((binary_matrix_block s (x u) 0 0 - binary_matrix_block s (x u) 1 1 : ℤ) : ℂ) * τ u v + ((binary_matrix_block s (x u) 0 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination hr
      obtain ⟨eventually_det_norm_controls_sum, hb⟩ := linear_map_of_spanning_kernel _ _ _ (has_fderiv_at_im_of_has_deriv_at u u.2).1 h'
      apply aev_102 rfl u u.2
      refine ⟨binary_matrix_block s (x u) 0 0, ?_⟩
      rw [Matrix.scalar_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc, hb]
      omega
    · intro u
      have hr := (hrel u u.2).2
      simp only
      linear_combination -hr
  · rcases wed_100 with rfl | rfl
    ·
      have h_cont_126 := hi hik rfl
      refine ⟨(fun u : Adj_101 => ((binary_matrix_block s (x u) 0 0 : ℤ) : ℂ)) - (fun u : Adj_101 => ((binary_matrix_block s (x u) 1 0 : ℤ) : ℂ) * τ u k),
        (fun u : Adj_101 => ((binary_matrix_block s (x u) 1 1 : ℤ) : ℂ) * τ u k) - (fun u : Adj_101 => ((binary_matrix_block s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.sub_mem _ (exists_uniform_residue_bound 0 0) (h_loc_15990 1 0 k h_cont_126),
        Submodule.sub_mem _ (h_loc_15990 1 1 k h_cont_126) (exists_uniform_residue_bound 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.sub_apply] at h0
        have h' : ((-binary_matrix_block s (x u) 1 0 : ℤ) : ℂ) * τ u k + ((binary_matrix_block s (x u) 0 0 : ℤ) : ℂ) = 0 := by
          push_cast
          linear_combination h0
        obtain ⟨hc, ha⟩ := linear_map_of_spanning_kernel _ _ _ (has_fderiv_at_im_of_has_deriv_at u u.2).2 h'
        have dif_105 := (hrel u u.2).1
        rw [Matrix.det_fin_two] at dif_105
        have hc' : binary_matrix_block s (x u) 1 0 = 0 := by omega
        rw [ha, hc'] at dif_105
        simp at dif_105
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.sub_apply, Pi.zero_apply, add_zero]
        linear_combination τ u v * hr
    ·
      have hic := hk hik rfl
      refine ⟨(fun u : Adj_101 => ((binary_matrix_block s (x u) 1 0 : ℤ) : ℂ) * τ u i) + (fun u : Adj_101 => ((binary_matrix_block s (x u) 1 1 : ℤ) : ℂ)),
        (fun u : Adj_101 => ((binary_matrix_block s (x u) 0 0 : ℤ) : ℂ) * τ u i) + (fun u : Adj_101 => ((binary_matrix_block s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.add_mem _ (h_loc_15990 1 0 i hic) (exists_uniform_residue_bound 1 1),
        Submodule.add_mem _ (h_loc_15990 0 0 i hic) (exists_uniform_residue_bound 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.add_apply] at h0
        obtain ⟨hc, hd⟩ := linear_map_of_spanning_kernel _ _ _ (has_fderiv_at_im_of_has_deriv_at u u.2).1 h0
        have dif_105 := (hrel u u.2).1
        rw [Matrix.det_fin_two, hc, hd] at dif_105
        simp at dif_105
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        linear_combination -(τ u v) * hr

end EllipticFunctionArithmetic.H
