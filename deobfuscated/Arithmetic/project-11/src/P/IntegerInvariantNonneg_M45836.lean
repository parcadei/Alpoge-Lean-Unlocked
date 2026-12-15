import P.IntegerInvariantNonneg_M95934

section

noncomputable section
namespace w_arith.V.is_adapted_family.NumberFieldForms_2
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module

section Integers

theorem arithmetic_product_nonneg (a : ℤ) : 0 ≤ w_arith.derivation_finset_prod a := Real.log_nonneg (le_max_left _ _)

theorem integer_height_mul_le (a b : ℤ) : w_arith.derivation_finset_prod (a * b) ≤ w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem integer_height_eq_log_abs {a : ℤ} (ha : a ≠ 0) : w_arith.derivation_finset_prod a = Real.log |(a : ℝ)| := by
  unfold w_arith.derivation_finset_prod
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem arithmetic_weight_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : w_arith.derivation_finset_prod (a * b) = w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b := by
  rw [integer_height_eq_log_abs ha, integer_height_eq_log_abs hb, integer_height_eq_log_abs (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem arithmetic_derivation_pow {a : ℤ} (ha : a ≠ 0) (m : ℕ) : w_arith.derivation_finset_prod (a ^ m) = m * w_arith.derivation_finset_prod a := by
  induction m with
  | zero => simp [w_arith.derivation_finset_prod]
  | succ m ih =>
    rw [pow_succ, arithmetic_weight_mul (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section h_arg_7067
variable (exists_bihomogeneous_coordinates : ExplicitBounds_1.height_bound_with_error.is_adapted_family.integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F]
include exists_bihomogeneous_coordinates

theorem modular_size_mul_le (x y : 𝓞 F) : translated_modular_norm.lie_hom_of_commutator (x * y) ≤ translated_modular_norm.lie_hom_of_commutator x + translated_modular_norm.lie_hom_of_commutator y := ((exists_bihomogeneous_coordinates F).2 x y).1

theorem modular_norm_bound (x y : 𝓞 F) : translated_modular_norm.lie_hom_of_commutator (x + y) ≤ max (translated_modular_norm.lie_hom_of_commutator x) (translated_modular_norm.lie_hom_of_commutator y) + 1 := ((exists_bihomogeneous_coordinates F).2 x y).2.1

theorem norm_neg_2 (x : 𝓞 F) : translated_modular_norm.lie_hom_of_commutator (-x) = translated_modular_norm.lie_hom_of_commutator x := ((exists_bihomogeneous_coordinates F).2 x x).2.2.1

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ translated_modular_norm.lie_hom_of_commutator x := ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.1

theorem log_height_le_add_log_three (x y : 𝓞 F) (hy : y ≠ 0) : translated_modular_norm.lie_hom_of_commutator x ≤ translated_modular_norm.lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * translated_modular_norm.lie_hom_of_commutator y :=
  ((exists_bihomogeneous_coordinates F).2 x y).2.2.2.2.1 hy

theorem norm_height_le_finrank_mul (x : 𝓞 F) : w_arith.derivation_finset_prod (Algebra.norm ℤ x) ≤ finrank ℚ F * translated_modular_norm.lie_hom_of_commutator x := ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.1

theorem norm_factor_sum_over_places (x : 𝓞 F) (hx : x ≠ 0) :
    w_arith.derivation_finset_prod (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.2.1 hx

theorem log_bound_iff (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : translated_modular_norm.lie_hom_of_commutator x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem log_height_int_cast (m : ℤ) : translated_modular_norm.lie_hom_of_commutator (m : 𝓞 F) = w_arith.derivation_finset_prod m := ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem translated_modular_norm_one : translated_modular_norm.lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have := log_height_int_cast exists_bihomogeneous_coordinates (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [w_arith.derivation_finset_prod]

theorem lie_hom_map_zero : translated_modular_norm.lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have := log_height_int_cast exists_bihomogeneous_coordinates (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [w_arith.derivation_finset_prod]

theorem height_pow_le_mul (x : 𝓞 F) (m : ℕ) : translated_modular_norm.lie_hom_of_commutator (x ^ m) ≤ m * translated_modular_norm.lie_hom_of_commutator x := by
  induction m with
  | zero => simp [translated_modular_norm_one exists_bihomogeneous_coordinates]
  | succ m ih =>
    rw [pow_succ]
    have := modular_size_mul_le exists_bihomogeneous_coordinates (x ^ m) x
    push_cast
    linarith

theorem lie_hom_sum {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : translated_modular_norm.lie_hom_of_commutator (∏ i ∈ s, f i) ≤ ∑ i ∈ s, translated_modular_norm.lie_hom_of_commutator (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [translated_modular_norm_one exists_bihomogeneous_coordinates]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := modular_size_mul_le exists_bihomogeneous_coordinates (f a) (∏ i ∈ s, f i)
    linarith

theorem height_sum_le_add_card {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, translated_modular_norm.lie_hom_of_commutator (f i) ≤ B) :
    translated_modular_norm.lie_hom_of_commutator (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lie_hom_map_zero exists_bihomogeneous_coordinates, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := modular_norm_bound exists_bihomogeneous_coordinates (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (translated_modular_norm.lie_hom_of_commutator (f a)) (translated_modular_norm.lie_hom_of_commutator (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem integral_matrix_estimate_1 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, translated_modular_norm.lie_hom_of_commutator (A b i) ≤ B) : translated_modular_norm.lie_hom_of_commutator A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_loc_5629 : ∀ π : Equiv.Perm μ, translated_modular_norm.lie_hom_of_commutator (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have height_bound_prod : translated_modular_norm.lie_hom_of_commutator (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (lie_hom_sum exists_bihomogeneous_coordinates _ _).trans ?_
      calc ∑ i, translated_modular_norm.lie_hom_of_commutator (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact height_bound_prod
    · rw [hs, Units.neg_smul, one_smul, norm_neg_2 exists_bihomogeneous_coordinates]; exact height_bound_prod
  have := height_sum_le_add_card exists_bihomogeneous_coordinates Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => h_loc_5629 π
  simpa [Fintype.card_perm] using this

theorem monomial_bound_of_degree {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, translated_modular_norm.lie_hom_of_commutator (f s) ≤ Y) :
    translated_modular_norm.lie_hom_of_commutator (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (lie_hom_sum exists_bihomogeneous_coordinates _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (height_pow_le_mul exists_bihomogeneous_coordinates _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem homogeneous_relation_bound_1 {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ ExplicitBounds_1.height_bound_with_error.is_adapted_family.bounded_integral_coordinates_1 κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, translated_modular_norm.lie_hom_of_commutator (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra eva_108
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp eva_108
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), lie_hom_map_zero exists_bihomogeneous_coordinates]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end h_arg_7067

section h_arg_3001
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem padic_coordinate_sum_identity (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : WittCoordinateLift p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (ExplicitBounds_1.IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den) = (ExplicitBounds_1.IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [ExplicitBounds_1.IntegralPolynomialModel.sum_variable_polynomial, map_pow]
  congr 1
  have key : ∀ W : WittVector p (ExplicitBounds_1.IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (ExplicitBounds_1.IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)))) (fun a => exists_universal_support_polynomial p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, exists_universal_support_polynomial, ev, hn]
    exact aeval_X _ _

end h_arg_3001

end w_arith.V.is_adapted_family.NumberFieldForms_2
