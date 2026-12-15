module
public import P.PolynomialBoundOfParts_M94020

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open w_arith.V (eval_nested_mv_polynomial)

namespace NumberFieldIntegers

theorem derivation_product_zero_1 : derivation_finset_prod 0 = 0 := by
  simp [derivation_finset_prod]

theorem integer_height_eq_log_abs {x : ℤ} (hx : x ≠ 0) : derivation_finset_prod x = Real.log |(x : ℝ)| := by
  unfold derivation_finset_prod
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hx

theorem arithmetic_weight_mul {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : derivation_finset_prod (x * y) = derivation_finset_prod x + derivation_finset_prod y := by
  rw [integer_height_eq_log_abs (mul_ne_zero hx hy), integer_height_eq_log_abs hx, integer_height_eq_log_abs hy, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hx)) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hy))]

theorem arithmetic_derivation_pow {x : ℤ} (hx : x ≠ 0) (m : ℕ) : derivation_finset_prod (x ^ m) = m * derivation_finset_prod x := by
  rw [integer_height_eq_log_abs (pow_ne_zero m hx), integer_height_eq_log_abs hx, Int.cast_pow, abs_pow, Real.log_pow]

theorem log_int_cast_nat {w : ℕ} (hw : 0 < w) : derivation_finset_prod (w : ℤ) = Real.log w := by
  rw [integer_height_eq_log_abs (by exact_mod_cast hw.ne'), Int.cast_natCast, Nat.abs_cast]

theorem norm_nat_cast_ring_of_integers (F : Type) [Field F] [NumberField F] (w : ℕ) :
    Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (w : ℤ)
  rw [RingOfIntegers.rank] at h
  simpa using h

theorem exists_enumeration_fixed_degree_monomials (σ : Type) [Fintype σ] (κ : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (mon : μ → σ →₀ ℕ), Function.Injective mon ∧ (∀ b, Finsupp.degree (mon b) = κ) ∧
      ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon := by
  classical
  have hmem : ∀ b : σ →₀ ℕ, b ∈ (Finset.univ.finsuppAntidiag κ : Finset (σ →₀ ℕ)) ↔ Finsupp.degree b = κ := by
    intro b
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨_, inferInstance, inferInstance, Subtype.val, Subtype.val_injective, fun b => (hmem _).1 b.2,
    fun b hb => ⟨⟨b, (hmem b).2 hb⟩, rfl⟩⟩

theorem exists_bounded_normalizing_exponents (A B D q : ℝ) (hq : 0 < q) : ∃ G : ℕ → ℕ, ∀ j : ℕ,
    A + (j + 1) * B + (∑ i ∈ Finset.range j, (G i : ℝ)) * D + 1 ≤ G j * q := by
  let g : ℕ → ℕ → ℕ := fun j S => ⌈(A + (j + 1) * B + (S : ℝ) * D + 1) / q⌉₊
  let S : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g i s) j
  have hS : ∀ j, (∑ i ∈ Finset.range j, ((g i (S i) : ℕ) : ℝ)) = ((S j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      show ((S j : ℕ) : ℝ) + ((g j (S j) : ℕ) : ℝ) = ((S j + g j (S j) : ℕ) : ℝ)
      push_cast
      ring
  refine ⟨fun j => g j (S j), fun j => ?_⟩
  rw [hS]
  have h := Nat.le_ceil ((A + (j + 1) * B + (S j : ℝ) * D + 1) / q)
  rwa [div_le_iff₀ hq] at h

theorem auxiliary_real_inequality {a d E K : ℕ} (hK : 2 ≤ K) {γ' J h_arg_13991 matrix_height_and_paired_bounds H C D : ℝ} (blo_104 : 0 < J)
    (hu : (d * γ' + 1) * J ≤ a * h_arg_13991) (hx : d * H ≤ matrix_height_and_paired_bounds + C * D) (hD : E * C * D ≤ J / 2) :
    d * (γ' + E * (H / J)) + 1 / K ≤ (a * h_arg_13991 + E * matrix_height_and_paired_bounds) / J := by
  rw [le_div_iff₀ blo_104]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h_loc_11169 : 1 / (K : ℝ) * J ≤ J / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have e : (d * (γ' + E * (H / J)) + 1 / K) * J = d * γ' * J + E * (d * H) + 1 / (K : ℝ) * J := by
    field_simp
  rw [e]
  have hE := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) E)
  nlinarith

theorem growth_sum_bound {c₀ a' d K : ℕ} (hK : 1 ≤ K) {G : ℕ → ℕ} {t r T W : ℝ} (hr : 0 < r) (h_le_8599 : W ≤ T)
    (hG : ∀ j : ℕ, c₀ * t + (j + 1) * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) + 1 ≤ G j * (r / 4))
    (j : ℕ) : c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * (W - r / 4) + G i * (d - 1) * W) + 1 / K ≤
      G j * (d * W) := by
  have h_loc_5629 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W =
      a' * (W - r / 4) + G i * (d * W) - G i * (r / 4) := fun i => by ring
  have ha' : (a' : ℝ) * (W - r / 4) ≤ a' * T := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_le_4369 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W ≤ a' * T + G i * (d * T) := by
    intro i
    rw [h_loc_5629]
    have h1 : (G i : ℝ) * (d * W) ≤ G i * (d * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_8599 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G i : ℝ) * (r / 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i ∈ Finset.range j, (((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W) ≤
      j * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ((a' : ℝ) * T + G i * (d * T)) := Finset.sum_le_sum fun i _ => h_le_4369 i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  have hK1 : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hK
  rw [Finset.sum_range_succ, h_loc_5629]
  have := hG j
  nlinarith

end NumberFieldIntegers

open NumberFieldIntegers in
theorem number_field_polynomial_parts : model_lifting_of_polynomial_bounds := by
  intro exists_bihomogeneous_coordinates wide local_pair_bound bound point form h_arg_14176 hcoeff h_arg_1878 γ α β σ _ _ _ _ den num e u n k d a a' κ E hn
    r hr
  obtain ⟨μ, _, _, mon, h_arg_2732, h_arg_6090, h_arg_1230⟩ := exists_enumeration_fixed_degree_monomials σ κ
  obtain ⟨N, h_le_8308, -⟩ := bound γ α den
  obtain ⟨c₀, hc₀⟩ := local_pair_bound d N n k a a' κ E hn
  obtain ⟨C, analytic_geometry, h_loc_7363⟩ := point γ α β σ den num e u k d a E μ mon r hr
  have exc_101 : 0 ≤ C + k := by positivity
  obtain ⟨G, hG⟩ := exists_bounded_normalizing_exponents (c₀ * (C + k)) (a' * (r + C)) (d * (r + C)) (r / 4) (by linarith)
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  obtain ⟨K, h_arg_5800, h_le_2489, hK2, hKC, h_arg_2750, hKG⟩ : ∃ K : ℕ, k₀ ≤ K ∧ k ≤ K ∧ 2 ≤ K ∧ C ≤ K ∧ (k : ℝ) + d * C ≤ K ∧
      ∀ j < d, G j ≤ K := by
    refine ⟨max k₀ (max k (max 2 (max ⌈C⌉₊ (max ⌈(k : ℝ) + d * C⌉₊ (∑ i ∈ Finset.range d, G i))))),
      by simp, by simp, by simp, (Nat.le_ceil C).trans (by exact_mod_cast (by simp)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by simp)), fun j hj => ?_⟩
    have : G j ≤ ∑ i ∈ Finset.range d, G i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    exact this.trans (by simp)
  obtain ⟨h_cont_107, h_loc_19504, h_le_1680⟩ := wide d (parameter_index_type α β μ) (β ⊕ Bool ⊕ μ × μ) n (d + 1) K hn (by omega)
  have integral_finset : 0 < C + 1 := by linarith
  have h_loc_9028 : 0 < 2 * (E : ℝ) * C + 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) analytic_geometry
    nlinarith
  obtain ⟨ρ, h_lt_505, h_le_5827, h_cont_22, hρr, h_loc_12641⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (C + 1) * ρ ≤ h_cont_107 ∧ 4 * (C + 1) * ρ ≤ r ∧
      (2 * E * C + 2) * ρ ≤ 1 := by
    refine ⟨min 1 (min (h_cont_107 / (C + 1)) (min (r / (4 * (C + 1))) (1 / (2 * E * C + 2)))), ?_, min_le_left _ _, ?_,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos h_loc_19504 integral_finset) (lt_min (div_pos hr (by linarith)) (div_pos one_pos h_loc_9028)))
    · rw [mul_comm, ← le_div_iff₀ integral_finset]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by linarith)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm, ← le_div_iff₀ h_loc_9028]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, h_lt_505, ?_⟩
  intro F _ _ hd J γ' c z τ M hIP hγ' hzu h_loc_5765
  by_contra complex_function_pairing
  obtain ⟨h_le_8600, h_loc_23921⟩ := exists_bihomogeneous_coordinates F
  have h_le_323 : number_field_log_bound F ≤ ρ * J := hIP.discr
  have blo_104 : 0 < J := by
    by_contra h
    push Not at h
    nlinarith
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have h_loc_1131 : ∀ y : 𝓞 F, 0 ≤ lie_hom_of_commutator y := fun y => (h_loc_23921 y 0).2.2.2.1
  have h_le_1259 : C * number_field_log_bound F ≤ r * J / 4 := by
    have h4 : C * ρ ≤ r / 4 := by nlinarith
    calc C * number_field_log_bound F ≤ C * (ρ * J) := mul_le_mul_of_nonneg_left h_le_323 analytic_geometry
      _ = (C * ρ) * J := by ring
      _ ≤ r / 4 * J := mul_le_mul_of_nonneg_right h4 blo_104.le
      _ = r * J / 4 := by ring
  have h_le_3063 : E * C * number_field_log_bound F ≤ J / 2 := by
    have h_loc_1940 : 0 ≤ (E : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) analytic_geometry
    have h2 : (E : ℝ) * C * ρ ≤ 1 / 2 := by nlinarith
    calc (E : ℝ) * C * number_field_log_bound F ≤ E * C * (ρ * J) := mul_le_mul_of_nonneg_left h_le_323 h_loc_1940
      _ = (E * C * ρ) * J := by ring
      _ ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right h2 blo_104.le
      _ = J / 2 := by ring
  have h_loc_23171 : ∀ b : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (b i) ≤ r * J) →
      ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0 := by
    intro b hb hsum
    by_contra analytic_polynomial_condition_of_special_linear
    exact complex_function_pairing (form σ μ κ mon h_arg_2732 h_arg_6090 F (fun j => z (.inl (e j))) (r * J) b (mul_pos hr blo_104).le hb analytic_polynomial_condition_of_special_linear hsum)
  obtain ⟨x, w, hxz, hrel, hx1, hx2, hx3, hw, hx0, dif_105, hxC, h_le_5323, hm, h_arg_1886, hP, exists_weighted_homogeneous_monic_relation⟩ :=
    h_loc_7363 F hd ρ J c z τ M h_lt_505 h_le_5827 hIP h_loc_23171
  have hden : eval_nested_mv_polynomial c (z ∘ .inl) den ≠ 0 := hIP.det_den_ne_zero
  have h_ne_zero_500 : x (.inr (.inl 1)) ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero hx0 hden
  have h_ne_zero_265 : x (.inr (.inl 3)) ≠ 0 := by
    rw [hx3]
    exact Nat.cast_ne_zero.mpr hw.ne'
  set P := x (.inr (.inl 1)) * eval_nested_mv_polynomial c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det with h_loc_20177
  have h_loc_86 : Algebra.norm ℤ P ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h_ne_zero_500 hden) h_ne_zero_265) dif_105)
  have first_period_eq := hIP.modulus.1
  have h_ne_zero_233 : M * Algebra.norm ℤ P ≠ 0 := mul_ne_zero first_period_eq h_loc_86
  have h_le_8443 : derivation_finset_prod (M * Algebra.norm ℤ P) ≤ K * J := by
    rw [arithmetic_weight_mul first_period_eq h_loc_86]
    have h1 := hIP.modulus.2
    have h2 : derivation_finset_prod (Algebra.norm ℤ P) ≤ d * lie_hom_of_commutator P := by
      rw [← hd]
      exact (h_loc_23921 P 0).2.2.2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right h_arg_2750 blo_104.le
    nlinarith
  have h_loc_11359 : Algebra.norm ℤ (eval_nested_mv_polynomial c (z ∘ .inl) den) ∣ M * Algebra.norm ℤ P := by
    refine Dvd.dvd.mul_left ?_ M
    rw [h_loc_20177, map_mul, map_mul, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨τ', h_loc_11623, h_arg_8262⟩ : ∃ τ' : parameter_index_type α β μ → ℝ, (∀ l, τ' (.inl l) = τ l) ∧
      ∀ l, τ' (.inr l) = lie_hom_of_commutator (x (.inr l)) / J :=
    ⟨Sum.elim τ fun l => lie_hom_of_commutator (x (.inr l)) / J, fun _ => rfl, fun _ => rfl⟩
  have h_loc_12443 : τ' ∘ Sum.inl = τ := funext h_loc_11623
  have hsize : ∀ l, lie_hom_of_commutator (x l) ≤ τ' l * J ∧ τ' l ≤ K ∧ 0 ≤ τ' l ∧ τ' l ≤ C + k := by
    rintro (l | l)
    · rw [h_loc_11623, hxz]
      obtain ⟨h1, h2⟩ := hIP.size l
      have h0 : 0 ≤ τ l := le_of_mul_le_mul_right (by rw [zero_mul]; exact (h_loc_1131 _).trans h1) blo_104
      exact ⟨h1, h2.trans (by exact_mod_cast h_le_2489), h0, by linarith⟩
    · rw [h_arg_8262]
      have h1 : lie_hom_of_commutator (x (.inr l)) / J ≤ C := by
        rw [div_le_iff₀ blo_104]
        exact hxC _
      exact ⟨(div_mul_cancel₀ _ blo_104.ne').ge, h1.trans hKC, div_nonneg (h_loc_1131 _) blo_104.le, by linarith⟩
  have h_le_5472 : C * ρ * J ≤ h_cont_107 * J := mul_le_mul_of_nonneg_right (by nlinarith) blo_104.le
  have h_loc_4896 : ∀ q, (auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree ≤ K ∧
      (∀ m, lie_hom_of_commutator ((auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ h_cont_107 * J) ∧
      eval x (auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0 :=
    fun q => ⟨by exact_mod_cast (exists_weighted_homogeneous_monic_relation q).1.trans hKC, fun m => ((exists_weighted_homogeneous_monic_relation q).2 m).trans h_le_5472, hrel q⟩
  have hdisc : number_field_log_bound F ≤ h_cont_107 * J := h_le_323.trans (mul_le_mul_of_nonneg_right (by nlinarith) blo_104.le)
  have hN1 : Algebra.norm ℤ (x (.inr (.inl 1))) ≠ 0 := Algebra.norm_ne_zero_iff.mpr h_ne_zero_500
  have h_ne_zero_131 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
    intro h0
    rw [h0, derivation_product_zero_1, mul_zero] at hzu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ']
  have h_mem_1973 : 0 ≤ d * (γ' + E * τ' (.inr (.inl 1))) ∧ d * (γ' + E * τ' (.inr (.inl 1))) + 1 / (K : ℝ) ≤
      ((1 : ℕ) : ℝ) * (derivation_finset_prod (Algebra.norm ℤ (x (.inr (.inl 2)))) / J) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (add_nonneg hγ' (mul_nonneg (Nat.cast_nonneg _)
      (hsize (.inr (.inl 1))).2.2.1)), ?_⟩
    rw [Nat.cast_one, one_mul, h_arg_8262, hx2, map_mul, map_pow, map_pow,
      arithmetic_weight_mul (pow_ne_zero _ h_ne_zero_131) (pow_ne_zero _ hN1), arithmetic_derivation_pow h_ne_zero_131, arithmetic_derivation_pow hN1]
    exact auxiliary_real_inequality hK2 blo_104 hzu h_arg_1886 h_le_3063
  have key : ∀ (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
      (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) →
      ¬ (p : ℤ) ∣ M * Algebra.norm ℤ P → K < p → ∀ i, weighted_witt_fraction_bound p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (specialize (ϕ i ∘ c) den)
        (fun l => specialize (ϕ i ∘ c) (num l)) e u (τ' ∘ .inl) γ' a a' κ E k := by
    intro p _ ϕ hnorm h_loc_18412 h_loc_8746 i
    rw [h_loc_12443]
    refine h_loc_5765 p (by omega) (fun h => h_loc_18412 (h.trans (dvd_mul_right _ _))) (ϕ i) ?_
    refine h_arg_14176 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n α β _ (ϕ i ∘ (z ∘ .inl)) hn ?_
    rw [h_arg_1878 γ α _ _ (ϕ i) c (z ∘ .inl) den]
    exact hcoeff F d p ϕ _ hnorm (fun h => h_loc_18412 (h.trans h_loc_11359)) i
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨b₀⟩⟩
  · obtain ⟨p, hp, ϕ, h_loc_18412, h_loc_8746, hnorm, -⟩ := h_le_1680 F hd J x
      (auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon) (fun _ => .inr (.inl 2))
      (fun _ => 1) τ' (fun _ => d * (γ' + E * τ' (.inr (.inl 1)))) (M * Algebra.norm ℤ P) hdisc
      (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_loc_4896 (fun _ _ => ⟨by show 1 ≤ K; omega, h_mem_1973⟩) h_ne_zero_233 h_le_8443
    obtain ⟨-, -, -, -, h, eva_108, hhom, -⟩ := key p ϕ hnorm h_loc_18412 h_loc_8746 ⟨0, exists_normalized_moment_derivative⟩
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp eva_108
    obtain ⟨b, -⟩ := h_arg_1230 m (by_contra fun h' => hm (hhom.coeff_eq_zero h'))
    exact hμ.elim b
  have h_le_7901 : r * J / 4 ≤ Real.log w := by
    have h1 := hm b₀ b₀
    have h2 := h_loc_1131 (x (.inr (.inr (.inr (b₀, b₀, true)))))
    linarith
  have h_loc_6227 : lie_hom_of_commutator (x (.inr (.inl 3))) = Real.log w := by
    rw [hx3, ← Int.cast_natCast, (h_loc_23921 0 0).2.2.2.2.2.2.2.2.2, log_int_cast_nat hw]
  have h_le_1960 : derivation_finset_prod (Algebra.norm ℤ (x (.inr (.inl 3)))) = d * Real.log w := by
    rw [hx3, norm_nat_cast_ring_of_integers, hd, arithmetic_derivation_pow (by exact_mod_cast hw.ne'), log_int_cast_nat hw]
  have h_loc_9253 : τ' (.inr (.inl 3)) = Real.log w / J := by rw [h_arg_8262, h_loc_6227]
  have hs0 : 0 ≤ Real.log w / J - r / 4 := by
    rw [sub_nonneg, le_div_iff₀ blo_104]
    linarith
  have h_le_8599 : Real.log w / J ≤ r + C := by
    rw [div_le_iff₀ blo_104]
    exact h_le_5323
  have h_mem_2368 : ∀ b i, τ' (.inr (.inr (.inr (b, i, true)))) ≤ Real.log w / J - r / 4 := by
    intro b i
    rw [h_arg_8262, div_le_iff₀ blo_104, sub_mul, div_mul_cancel₀ _ blo_104.ne']
    have := hm b i
    linarith
  have h_loc_21462 : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
    linarith
  obtain ⟨h_loc_3605, h_arg_9768, h_arg_12394⟩ : ∃ h_loc_3605 : ℕ → ℝ, h_loc_3605 0 = d * (γ' + E * τ' (.inr (.inl 1))) ∧ ∀ j, h_loc_3605 (j + 1) =
      c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))) :=
    ⟨fun j => match j with
      | 0 => d * (γ' + E * τ' (.inr (.inl 1)))
      | j + 1 => c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))), rfl, fun _ => rfl⟩
  have h_le_3538 : ∀ j < d + 1, (if j = 0 then 1 else G (j - 1)) ≤ K ∧ 0 ≤ h_loc_3605 j ∧ h_loc_3605 j + 1 / (K : ℝ) ≤
      ((if j = 0 then 1 else G (j - 1) : ℕ) : ℝ) *
        (derivation_finset_prod (Algebra.norm ℤ (x (.inr (.inl (if j = 0 then 2 else 3))))) / J) := by
    intro j hj
    rcases j with _ | j
    · rw [← h_arg_9768] at h_mem_1973
      exact ⟨by show 1 ≤ K; omega, h_mem_1973⟩
    · show G j ≤ K ∧ 0 ≤ h_loc_3605 (j + 1) ∧
        h_loc_3605 (j + 1) + 1 / (K : ℝ) ≤ (G j : ℝ) * (derivation_finset_prod (Algebra.norm ℤ (x (.inr (.inl 3)))) / J)
      refine ⟨hKG j (by omega), ?_, ?_⟩
      · rw [h_arg_12394]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) exc_101) (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg (by positivity) hs0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_loc_21462)
            (hsize _).2.2.1))
      · rw [h_arg_12394, h_loc_9253, h_le_1960, mul_div_assoc]
        exact growth_sum_bound (by omega) hr h_le_8599 hG j
  obtain ⟨p, hp, ϕ, h_loc_18412, h_loc_8746, hnorm, h_mem_816⟩ := h_le_1680 F hd J x
    (auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon)
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else G (j - 1)) τ' h_loc_3605
    (M * Algebra.norm ℤ P) hdisc (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_loc_4896 h_le_3538 h_ne_zero_233 h_le_8443
  have hdvd := hk₀ K h_arg_5800 γ α β σ μ den num e u mon τ' γ' (C + k) (Real.log w / J - r / 4) h_loc_3605 F c x p ϕ hnorm
    (fun i => h_le_8308 _ _) h_arg_2732 h_arg_1230 (fun l => ⟨(hsize l).2.2.1, (hsize l).2.2.2⟩) h_mem_2368
    (key p ϕ hnorm h_loc_18412 h_loc_8746) h_arg_9768.ge (fun j _ => (h_arg_12394 j).ge) h_mem_816
  have hx' : (fun l => x (.inl (.inl l))) = z ∘ .inl := funext fun l => hxz (.inl l)
  rw [hx'] at hdvd
  exact h_loc_18412 (dvd_mul_of_dvd_right hdvd M)

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
