module
public import P.NumberFieldPolynomialHypothesis_M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

namespace NumberFieldEvaluation

theorem derivation_product_zero_1 : derivation_finset_prod 0 = 0 := by simp [derivation_finset_prod]

theorem integer_height_mul_le (x y : ℤ) : derivation_finset_prod (x * y) ≤ derivation_finset_prod x + derivation_finset_prod y := by
  unfold derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem integer_weight_mono_abs {x y : ℤ} (h : |x| ≤ |y|) : derivation_finset_prod x ≤ derivation_finset_prod y := by
  unfold derivation_finset_prod
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem derivation_product_abs (x : ℤ) : derivation_finset_prod |x| = derivation_finset_prod x := by
  unfold derivation_finset_prod
  rw [Int.cast_abs, abs_abs]

theorem integer_power_height_le (x : ℤ) (n : ℕ) : derivation_finset_prod (x ^ n) ≤ n * derivation_finset_prod x := by
  induction n with
  | zero => simp [derivation_finset_prod]
  | succ n ih =>
    rw [pow_succ]
    have := integer_height_mul_le (x ^ n) x
    push_cast
    linarith

theorem integer_weight_sign_mul (b : Prop) [Decidable b] (r : ℤ) : derivation_finset_prod ((if b then 1 else -1) * r) = derivation_finset_prod r := by
  split_ifs
  · rw [one_mul]
  · unfold derivation_finset_prod
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem one_le_primitive_element_constant (k : ℕ) : 1 ≤ primitiveElementConstant_1 k := Nat.succ_le_of_lt (by unfold primitiveElementConstant_1; positivity)

theorem primitive_element_constant_mono {d k : ℕ} (h : d ≤ k) : primitiveElementConstant_1 d ≤ primitiveElementConstant_1 k := by
  unfold primitiveElementConstant_1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem norm_form_constant_mono {d k : ℕ} (h : d ≤ k) : normFormConstant_1 d ≤ normFormConstant_1 k := by
  unfold normFormConstant_1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem packing_degree_bound_le_diagonal {d k : ℕ} (h : d ≤ k) : packing_polynomial_degree_bound_1 d k ≤ packing_polynomial_degree_bound_1 k k := by
  unfold packing_polynomial_degree_bound_1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem scaled_primitive_constant_le_block (k : ℕ) : 32 * (k + 1) ^ 2 * primitiveElementConstant_1 k ≤ blockSize_1 k := by
  unfold blockSize_1
  exact Nat.mul_le_mul_left _ (by omega)

theorem packing_add_primitive_le_block (k : ℕ) : packing_polynomial_degree_bound_1 k k + primitiveElementConstant_1 k ≤ blockSize_1 k := by
  unfold blockSize_1
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc packing_polynomial_degree_bound_1 k k + primitiveElementConstant_1 k ≤ 1 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k) := Nat.mul_le_mul_right _ h1

theorem norm_form_constant_le_block (k : ℕ) : normFormConstant_1 k ≤ blockSize_1 k := by
  unfold blockSize_1
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc normFormConstant_1 k ≤ 1 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k)    := Nat.mul_le_mul_right _ h1

theorem block_size_bounds {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * primitiveElementConstant_1 d ≤ blockSize_1 k ∧ packing_polynomial_degree_bound_1 d k + 1 ≤ blockSize_1 k ∧ normFormConstant_1 d ≤ blockSize_1 k ∧ 20 * d * primitiveElementConstant_1 d ≤ blockSize_1 k ∧
      2 * k + 2 ≤ blockSize_1 k ∧ primitiveElementConstant_1 d ≤ blockSize_1 k := by
  have b := scaled_primitive_constant_le_block k
  have c1 := primitive_element_constant_mono hdk
  have t1 := one_le_primitive_element_constant k
  have transfer_of_algebraic_independent_images : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * primitiveElementConstant_1 d ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant_1 k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (norm_form_constant_mono hdk).trans (norm_form_constant_le_block k), ?_, ?_, ?_⟩
  · have := packing_degree_bound_le_diagonal (k := k) hdk
    have := packing_add_primitive_le_block k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans transfer_of_algebraic_independent_images))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant_1 k := Nat.mul_le_mul_left _ t1
    have spe_100 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : primitiveElementConstant_1 d ≤ 20 * k ^ 2 * primitiveElementConstant_1 d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem cast_eval_eq_eval_map {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_aeval_eq_eval_comp_2 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_homogeneous_substitution_3 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (exists_homogeneous_substitution Δ e P) = Δ ^ e * eval x P := by
  unfold exists_homogeneous_substitution
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel exists_weighted_homogeneous_monic_relation]
  rw [this]
  ring

theorem norm_int_cast_ring_of_integers {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end NumberFieldEvaluation

open NumberFieldEvaluation in
theorem number_field_polynomial_estimate_31 : number_field_degree_condition_1 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk form_nonneg_of_mem hnk _ h_le_8308 h_arg_1073 h_loc_23878 h_arg_12196 h_arg_10594 h_arg_8025 hC hJ₀ blo_104 hz hρ hst hM h_loc_9014
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector⟩ := block_size_bounds hdk hk
  have hD : 1 ≤ fueter_polya_constant_1 F := one_le_fueter_polya_constant F
  have hD0 : 0 ≤ fueter_polya_constant_1 F := by linarith only [hD]
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (blockSize_1 k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (block_size_pos k)
  have h_loc_14994 : (((Q + 1) * blockSize_1 k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (blockSize_1 k : ℝ) := by push_cast; ring
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_loc_7224 : (((Q + 1) * blockSize_1 k : ℕ) : ℝ) * fueter_polya_constant_1 F ≤ J := blo_104
  have h_loc_22387 : (blockSize_1 k : ℝ) * fueter_polya_constant_1 F ≤ J := by
    have : (blockSize_1 k : ℝ) ≤ (((Q + 1) * blockSize_1 k : ℕ) : ℝ) := by
      rw [h_loc_14994]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [h_ne_zero_368])
    exact (mul_le_mul_of_nonneg_right this hD0).trans h_loc_7224
  have h_loc_16021 : 0 < J := by nlinarith only [h_loc_22387, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ blockSize_1 k → (c : ℝ) * fueter_polya_constant_1 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans h_loc_22387
  have hQ : ∀ y : ℝ, y ≤ (blockSize_1 k : ℝ) * fueter_polya_constant_1 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((blockSize_1 k : ℝ) * fueter_polya_constant_1 F) := mul_le_mul_of_nonneg_left hy h_ne_zero_368
    have h2 : 0 ≤ (blockSize_1 k : ℝ) * fueter_polya_constant_1 F := mul_nonneg (by positivity) hD0
    rw [h_loc_14994] at h_loc_7224
    linarith only [h1, h2, h_loc_7224]
  generalize h_le_8422 : (((Q + 1) * blockSize_1 k : ℕ) : ℝ) = W at h_loc_14994 h_loc_7224 h_arg_10594
  have h_loc_23334 : packing_polynomial_constant k * J = J / (20 * (k : ℝ) ^ 2) := by unfold packing_polynomial_constant; ring
  have h_le_705 : packing_polynomial_constant k ≤ 1 / 20 := by
    unfold packing_polynomial_constant
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h_loc_23798]
  have h_le_2097 : 0 ≤ packing_polynomial_constant k := by unfold packing_polynomial_constant; positivity
  have hzC : ∀ q : ι × Fin d, derivation_finset_prod (co (z q.1) q.2) ≤ (τ q.1 + packing_polynomial_constant k) * J ∧ τ q.1 + packing_polynomial_constant k ≤ 1 / 4 := by
    intro q
    have h1 := hT.coeff_le_log_house_add (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F ≤ packing_polynomial_constant k * J := by
      rw [h_loc_23334, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, h_le_705]⟩
  have h_loc_18951 : ∀ q : κ × Fin d, has_negligible_height (blockSize_1 k) Q J (ρ' q) := by
    intro q
    refine ⟨(h_arg_12196 q).trans (by omega), fun m => ?_⟩
    have h1 := h_arg_10594 q m
    have h_loc_13875 : 0 < W := by rw [h_loc_14994]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg h_loc_16021.le h_loc_13875.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J h_loc_13875.ne'
    have hne_103 : fueter_polya_constant_1 F ≤ J / W := by rw [le_div_iff₀ h_loc_13875]; linarith only [h_loc_7224]
    have c2 : (1 : ℝ) + packing_polynomial_degree_bound_1 d k ≤ blockSize_1 k := by exact_mod_cast (by omega : 1 + packing_polynomial_degree_bound_1 d k ≤ blockSize_1 k)
    have h2 : (packing_polynomial_degree_bound_1 d k : ℝ) * fueter_polya_constant_1 F ≤ packing_polynomial_degree_bound_1 d k * (J / W) :=
      mul_le_mul_of_nonneg_left hne_103 (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + packing_polynomial_degree_bound_1 d k) * (J / W) ≤ blockSize_1 k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : derivation_finset_prod ((ρ' q).coeff m) ≤ blockSize_1 k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * derivation_finset_prod ((ρ' q).coeff m) ≤ Q * (blockSize_1 k * (J / W)) := mul_le_mul_of_nonneg_left h4 h_ne_zero_368
    have h_loc_8511 : ((Q : ℝ) + 1) * blockSize_1 k * (J / W) = J := by rw [← h_loc_14994]; exact hxW
    have abv_100 : 0 ≤ (blockSize_1 k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, h_loc_8511, abv_100]
  have house_zero_2 : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (h_arg_8025 i)
    rw [eval_aeval_eq_eval_comp_2] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, eval_homogeneous_substitution_3 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, cast_eval_eq_eval_map]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [h_loc_23878, ← hT.coord x, map_mul, norm_int_cast_ring_of_integers, hT.rank]
  have h_mem_540 : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_normalized_coordinate_polynomial co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold sign_normalized_coordinate_polynomial
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have h_lt_799 : ∀ j < s, (∀ _f : Unit, has_negligible_height (blockSize_1 k) Q J (sign_normalized_coordinate_polynomial co Nf z u j) ∧ g j ≤ blockSize_1 k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_normalized_coordinate_polynomial co Nf z u j) ∧
        derivation_finset_prod (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_normalized_coordinate_polynomial co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_normalized_coordinate_polynomial co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_normalized_coordinate_polynomial co Nf z u j))) ∧
      0 ≤ γ j + packing_polynomial_constant k * k ∧
      γ j + packing_polynomial_constant k * k + 1 / (blockSize_1 k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (derivation_finset_prod (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_normalized_coordinate_polynomial co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, h_loc_8441, h_ne_zero_669, weight_difference_bound⟩ := hst j hj
    have lie_103 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, derivation_product_zero_1, zero_div, mul_zero] at weight_difference_bound
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [weight_difference_bound, h_ne_zero_669, this]
    have height_cons_one_le_sum : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) lie_103
    have hei_109 : derivation_finset_prod (Algebra.norm ℤ (z (u j))) ≤ derivation_finset_prod (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply integer_weight_mono_abs
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have height_linear_forms_le : derivation_finset_prod (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := integer_height_mul_le (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := integer_power_height_le Δ d
      have spe_100 : (d : ℝ) * derivation_finset_prod Δ ≤ d * (primitiveElementConstant_1 d * fueter_polya_constant_1 F) :=
        mul_le_mul_of_nonneg_left hT.derivation_prod_le_log_bound (Nat.cast_nonneg _)
      have finite_prime_condition_of_max_valuation_diff := hA _ lie_bracket_matrix_intertwine
      push_cast at finite_prime_condition_of_max_valuation_diff
      linarith only [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, h_loc_8441]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg h_ne_zero_669 (mul_nonneg h_le_2097 (Nat.cast_nonneg _)), ?_⟩
    · unfold sign_normalized_coordinate_polynomial
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold sign_normalized_coordinate_polynomial
      rw [coeff_C_mul, integer_weight_sign_mul]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : derivation_finset_prod ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ normFormConstant_1 d * fueter_polya_constant_1 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_arg_1073 b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), derivation_product_zero_1]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (normFormConstant_1 d : ℝ) ≤ blockSize_1 k := by exact_mod_cast map_ring_bifiltration_exp_mul_exp
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [h_mem_540]
      exact abs_pos.mpr height_cons_one_le_sum
    · rw [h_mem_540, derivation_product_abs]
      exact height_linear_forms_le
    · rw [Fintype.sum_unique, h_mem_540, derivation_product_abs]
      have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := by positivity
      have e1 : packing_polynomial_constant k * k = 1 / 20 * (1 / k) := by
        unfold packing_polynomial_constant
        field_simp
      have h_loc_4741 : (2 * k : ℝ) ≤ blockSize_1 k := by exact_mod_cast (by omega : 2 * k ≤ blockSize_1 k)
      have e2 : 1 / (blockSize_1 k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) h_loc_4741
      have spe_100 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (derivation_finset_prod (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hei_109 h_loc_16021.le) (Nat.cast_nonneg _)
      have val_151 : (0 : ℝ) < 1 / k := by positivity
      linarith only [weight_difference_bound, e1, e2, spe_100, hmono, val_151]
  have h_le_66 : derivation_finset_prod (M * Δ) ≤ (blockSize_1 k : ℝ) * J := by
    have e1 := integer_height_mul_le M Δ
    have e2 := hT.derivation_prod_le_log_bound
    have spe_100 := hA _ bracket_map_of_fixed_vector
    have finite_prime_condition_of_max_valuation_diff : ((k : ℝ) + 1) * J ≤ blockSize_1 k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ blockSize_1 k)) h_loc_16021.le
    linarith only [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, h_loc_9014]
  obtain ⟨p, hp, h_loc_18412, hpk, wed_100⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => sign_normalized_coordinate_polynomial co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + packing_polynomial_constant k) (fun j => γ j + packing_polynomial_constant k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨h_loc_18951 q, house_zero_2 q⟩) h_lt_799 (mul_ne_zero hM hT.ne) h_le_66
  exact ⟨p, hp, h_loc_18412, hpk, fun G hG => wed_100 G hG⟩

end w_arith
