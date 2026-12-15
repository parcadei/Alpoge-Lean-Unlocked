import P.ExistsHomogeneousExtension_M82765

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

private theorem derivation_product_zero_1 : w_arith.derivation_finset_prod 0 = 0 := by simp [w_arith.derivation_finset_prod]

private theorem integer_height_mul_le (x y : ℤ) : w_arith.derivation_finset_prod (x * y) ≤ w_arith.derivation_finset_prod x + w_arith.derivation_finset_prod y := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem integer_weight_mono_abs {x y : ℤ} (h : |x| ≤ |y|) : w_arith.derivation_finset_prod x ≤ w_arith.derivation_finset_prod y := by
  unfold w_arith.derivation_finset_prod
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem integer_power_height_le (x : ℤ) (n : ℕ) : w_arith.derivation_finset_prod (x ^ n) ≤ n * w_arith.derivation_finset_prod x := by
  induction n with
  | zero => simp [w_arith.derivation_finset_prod]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [integer_height_mul_le (x ^ n) x]

private theorem derivation_product_abs (x : ℤ) : w_arith.derivation_finset_prod |x| = w_arith.derivation_finset_prod x := by simp [w_arith.derivation_finset_prod]

private theorem integer_weight_sign_mul (b : Prop) [Decidable b] (x : ℤ) :
    w_arith.derivation_finset_prod ((if b then 1 else -1) * x) = w_arith.derivation_finset_prod x := by
  split_ifs <;> simp [w_arith.derivation_finset_prod]

private theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold w_arith.translated_modular_norm.number_field_log_bound
  linarith [Real.log_nonneg h]

private theorem pairing_degree_bounds_1 {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * pairing_degree_bound d ≤ scaled_sum_of_pairing_degree_bounds k ∧
      homogeneous_extension_degree_bound d k + 1 ≤ scaled_sum_of_pairing_degree_bounds k ∧
      fueter_polya_degree_bound_2 d ≤ scaled_sum_of_pairing_degree_bounds k ∧
      20 * d * pairing_degree_bound d ≤ scaled_sum_of_pairing_degree_bounds k ∧
      2 * k + 2 ≤ scaled_sum_of_pairing_degree_bounds k ∧
      pairing_degree_bound d ≤ scaled_sum_of_pairing_degree_bounds k := by
  have hP : pairing_degree_bound d ≤ pairing_degree_bound k := by
    unfold pairing_degree_bound; gcongr
  have hN : fueter_polya_degree_bound_2 d ≤ fueter_polya_degree_bound_2 k := by unfold fueter_polya_degree_bound_2; gcongr
  have hB : homogeneous_extension_degree_bound d k ≤ homogeneous_extension_degree_bound k k := by
    unfold homogeneous_extension_degree_bound; gcongr
  have h1 : 0 < pairing_degree_bound k := by unfold pairing_degree_bound; positivity
  have hS : homogeneous_extension_degree_bound k k + fueter_polya_degree_bound_2 k + pairing_degree_bound k ≤
      scaled_sum_of_pairing_degree_bounds k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * pairing_degree_bound d ≤ scaled_sum_of_pairing_degree_bounds k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * pairing_degree_bound d ≤ 20 * k ^ 2 * pairing_degree_bound d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ scaled_sum_of_pairing_degree_bounds k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem cast_eval_eq_eval_map {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem aeval_ternary_specialization {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem homogeneous_extension_evaluation {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (exists_homogeneous_extension Δ e P) = Δ ^ e * eval x P := by
  unfold exists_homogeneous_extension
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel exists_weighted_homogeneous_monic_relation]
  rw [this]
  ring

private theorem norm_int_cast_eq_pow {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem integral_coordinate_estimate_1 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : NumberFieldPresentation F d θ f Δ co) (hdk : d ≤ k) (form_nonneg_of_mem : 0 < n) (hnk : n ≤ k)
    (h_le_8308 : Nf.totalDegree ≤ d) (h_arg_6918 : ∀ a, w_arith.derivation_finset_prod (Nf.coeff a) ≤ fueter_polya_degree_bound_2 d *
        w_arith.translated_modular_norm.number_field_log_bound F)
    (h_loc_23878 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (h_arg_12196 : ∀ q, (ρ' q).totalDegree ≤ k)
    (h_arg_3879 : ∀ q a, w_arith.derivation_finset_prod ((ρ' q).coeff a) ≤
      J / (((Q + 1) * scaled_sum_of_pairing_degree_bounds k : ℕ) : ℝ) + homogeneous_extension_degree_bound d k *
          w_arith.translated_modular_norm.number_field_log_bound F)
    (h_arg_7575 : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (exists_homogeneous_extension (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : w_arith.DifferentialHypotheses (ι × Fin d) (κ × Fin d) Unit n s (scaled_sum_of_pairing_degree_bounds k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (blo_104 : (((Q + 1) * scaled_sum_of_pairing_degree_bounds k : ℕ) : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * scaled_sum_of_pairing_degree_bounds k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ w_arith.derivation_finset_prod (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (w_arith.derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (h_loc_9014 : w_arith.derivation_finset_prod M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ scaled_sum_of_pairing_degree_bounds k < p ∧
      bounded_polynomial_substitution_data p n s (scaled_sum_of_pairing_degree_bounds k) ρ' (fun q => τ q.1 + packing_polynomial_constant k)
        (fun j => γ j + packing_polynomial_constant k * k) (norm_coordinate_polynomial co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨h_arg_13985, hrel, exists_bounded_lattice_generators_1, h_ne_zero_993, h_loc_4741, hpe⟩ := pairing_degree_bounds_1 hdk
  set B := scaled_sum_of_pairing_degree_bounds k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := one_le_number_field_log_bound_1 F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have hne_103 : w_arith.translated_modular_norm.number_field_log_bound F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have h_ne_zero_570 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have h_loc_3063 : (Q : ℝ) * (B * x) ≤ J := by linarith
  have h_loc_11024 : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg h_ne_zero_570]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) hne_103 (by linarith) (by positivity)
  have h_loc_16021 : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans h_loc_3063
  have hws : packing_polynomial_constant k * (20 * k ^ 2) = 1 := by unfold packing_polynomial_constant; field_simp
  have h_le_1086 : 0 ≤ packing_polynomial_constant k := by unfold packing_polynomial_constant; positivity
  have h_le_7386 : packing_polynomial_constant k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have h_le_8461 : w_arith.derivation_finset_prod (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have h_loc_22556 : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) h_loc_16021
    linarith [integer_height_mul_le M Δ, hT.bound_trans]
  have h_loc_5752 : ∀ j, eval z' (norm_coordinate_polynomial co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have h_loc_16832 : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [h_loc_23878, ← hT.mul_eq_sum_support_product, map_mul, norm_int_cast_eq_pow, hT.finrank_eq]
    rw [norm_coordinate_polynomial, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [h_loc_16832]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => norm_coordinate_polynomial co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + packing_polynomial_constant k) (fun j => γ j + packing_polynomial_constant k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) h_le_8461
  ·
    intro q
    have h1 : (pairing_degree_bound d : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ packing_polynomial_constant k * J := by
      have := hc _ h_arg_13985
      push_cast at this
      have e : (pairing_degree_bound d : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F =
          packing_polynomial_constant k * (20 * k ^ 2 * pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F) := by
        linear_combination (-(pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans h_loc_11024) h_le_1086
    exact ⟨by linarith [hT.integral_power_basis_relation (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(h_arg_12196 q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (homogeneous_extension_degree_bound d k : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ homogeneous_extension_degree_bound d k *
        x := by
        gcongr
      have h2 : ((homogeneous_extension_degree_bound d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [h_arg_3879 q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (h_arg_7575 i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.mul_eq_sum_support_product, mul_comm]
      rw [aeval_ternary_specialization, hl, homogeneous_extension_evaluation _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, cast_eval_eq_eval_map, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, h_loc_8441, h_ne_zero_669, weight_difference_bound⟩ := hu j hj
    have lie_103 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, derivation_product_zero_1, zero_div, mul_zero] at weight_difference_bound
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have hei_109 : w_arith.derivation_finset_prod (Algebra.norm ℤ (z (u j))) ≤ w_arith.derivation_finset_prod (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply integer_weight_mono_abs
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have height_linear_forms_le : w_arith.derivation_finset_prod (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * w_arith.derivation_finset_prod Δ ≤ d * (pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F) := by
        gcongr; exact hT.bound_trans
      have e2 := hc _ h_ne_zero_993
      push_cast at e2
      linarith [integer_height_mul_le (Δ ^ d) (Algebra.norm ℤ (z (u j))), integer_power_height_le Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold norm_coordinate_polynomial
      rw [coeff_C_mul, integer_weight_sign_mul]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : w_arith.derivation_finset_prod ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ fueter_polya_degree_bound_2 d * w_arith.translated_modular_norm.number_field_log_bound F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_arg_6918 b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, derivation_product_zero_1]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ exists_bounded_lattice_generators_1)
    · rw [h_loc_5752]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) lie_103)
    · rw [h_loc_5752, derivation_product_abs]
      exact height_linear_forms_le
    · rw [Fintype.sum_unique, h_loc_5752, derivation_product_abs]
      have e1 : packing_polynomial_constant k * k = 1 / 20 * (1 / k) := by unfold packing_polynomial_constant; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have spe_100 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (w_arith.derivation_finset_prod (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (w_arith.derivation_finset_prod (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end ExplicitBounds_1.ArithmeticCoefficients
