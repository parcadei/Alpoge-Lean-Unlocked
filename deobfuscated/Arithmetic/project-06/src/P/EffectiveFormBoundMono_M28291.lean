import P.IterateUpperBound_M49271

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V
open w_arith.V.EffectiveForm_1 (Num_100 Lift Bounded_1 Exceptional_1 Tangent_1 coordinate_minor quot_of_size_height_bound)
open Fintype (card)

private def mvp_100 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem absolute_size_eq_sum_of_support_subset_1 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvp_100 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvp_100 (P + Q) ≤ mvp_100 P + mvp_100 Q := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 (support_add (p := P) (q := Q)),
    absolute_size_eq_sum_of_support_subset_1 (Finset.subset_union_left (s₂ := Q.support)),
    absolute_size_eq_sum_of_support_subset_1 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    simp only [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem sum_nat_abs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) : mvp_100 (-P) = mvp_100 P := by
  simp [mvp_100, support_neg, Int.natAbs_neg]

private theorem coeff_norm_mul_variable {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) : mvp_100 (P * X i) = mvp_100 P := by
  unfold mvp_100
  rw [support_mul_X, Finset.sum_map]
  simp only [addRightEmbedding_apply, coeff_mul_X]

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : mvp_100 (rename f P) = mvp_100 P := by
    unfold mvp_100
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  exact (le_of_eq h).trans hP.2

private theorem bounded_mul_var_sub {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (i : σ) (hP : Bounded_1 g P)
    (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (Nat.le_succ g))), ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · calc mvp_100 (Q * X i - P) ≤ mvp_100 (Q * X i) + mvp_100 (-P) := by
          rw [sub_eq_add_neg]; exact coe_107 _ _
      _ = mvp_100 Q + mvp_100 P := by rw [coeff_norm_mul_variable, sum_nat_abs_coeff_neg]
      _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hQ.2 hP.2
      _ = 2 ^ (g + 1) := by ring

private theorem add_two_le_majorant_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  ((Nat.pow_one (b + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

private theorem scaled_error_le_of_pow_le {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private theorem iterate_le_size_add_mul {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (by have := add_two_le_majorant_1 hG b; omega) h

private theorem auxiliary_index_card_le {G : ℕ → ℕ} (hG : Num_100 G) {g N : ℕ} (h : g ≤ N) :
    (g + 1) * (1 + g * G g) + N ≤ G (G N) := by
  have h_le_8841 : G g ≤ G N := hG.1 h
  have hNM : N + 2 ≤ G N := add_two_le_majorant_1 hG N
  have h3 : (G N + 2) ^ 3 ≤ G (G N) :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G N + 2)).trans (hG.2 (G N))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (G N + 2) ^ 3 = (G N + 1) * (1 + G N * G N) + G N + (5 * G N * G N + 10 * G N + 7) := by ring
  have hm : (g + 1) * (1 + g * G g) ≤ (G N + 1) * (1 + G N * G N) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul (by omega) h_le_8841) 1)
  omega

private theorem twice_growth_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * G ((g + 1) * (1 + g * G g)) ≤ G' g := by
  have h1 : G ((g + 1) * (1 + g * G g)) ≤ G^[3] g := hL.1.1 (by have := auxiliary_index_card_le hL.1 (le_refl g); omega)
  have h2 : 2 * G^[3] g ≤ G^[4] g := scaled_error_le_of_pow_le hL.1 _ |>.trans_eq (Function.iterate_succ_apply' _ _ _).symm
  have h3 := iterate_le_size_add_mul hL.1 (by norm_num : 4 ≤ 99) g
  have h4 := hL.2 g
  omega

private theorem recursive_complexity_comparison (hT : dedekind_factorial_bound_context_condition) {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ)
    (F : Type) [Field F] [NumberField F] :
    1 + recursive_complexity_bound (G ((g + 1) * (1 + g * G g))) F ≤ recursive_complexity_bound (G' g) F := by
  obtain ⟨-, hmono, has_independent_restrictions, -, hmul⟩ := hT F
  set B := G ((g + 1) * (1 + g * G g))
  have hB : 1 ≤ B := by have := add_two_le_majorant_1 hL.1 ((g + 1) * (1 + g * G g)); omega
  have h1 : (1 : ℝ) ≤ recursive_complexity_bound B F := (by exact_mod_cast hB : (1 : ℝ) ≤ B).trans (has_independent_restrictions B)
  have h2 : ((2 : ℕ) : ℝ) * recursive_complexity_bound B F ≤ recursive_complexity_bound (2 * B) F := hmul B 2
  have h3 : recursive_complexity_bound (2 * B) F ≤ recursive_complexity_bound (G' g) F := hmono _ _ (twice_growth_le_lift hL g)
  push_cast at h2
  linarith

section h_arg_1768
variable {σ ν κ : Type}

private def include_left_summands (σ ν κ : Type) : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem include_left_summands_injective : Function.Injective (include_left_summands σ ν κ) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩

private theorem sum_split_last_summand [Fintype σ] [Fintype ν] [Fintype κ] {R : Type} [AddCommMonoid R] (f : σ ⊕ (ν ⊕ κ) → R) :
    ∑ l, f l = ∑ l, f (include_left_summands σ ν κ l) + ∑ k, f (.inr (.inr k)) := by
  simp [Fintype.sum_sum_type, include_left_summands, add_assoc]

private def extend_polynomial_system (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename (include_left_summands σ ν κ) (ρ i))
    fun k => rename (include_left_summands σ ν κ) (q k) * X (.inr (.inr k)) - rename (include_left_summands σ ν κ) (p k)

private theorem derivative_rename_fresh_variable (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (include_left_summands σ ν κ) P) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm => ?_
  obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ hm
  cases i <;> simp [include_left_summands] at hi

private theorem polynomial_system_specialization_2 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {F : Type} [Field F] {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F}
    (hT : Tangent_1 ρ x v) (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (wed_100 : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    Tangent_1 (extend_polynomial_system ρ p q) (Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u))
      (fun s => Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) := by
  set y : σ ⊕ (ν ⊕ κ) → F := Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)
  have hyx : y ∘ include_left_summands σ ν κ = x := by
    funext l; cases l <;> rfl
  have h_loc_99 : ∀ k, y (.inr (.inr k)) = u k := fun k => rfl
  have heval : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, aeval y (rename (include_left_summands σ ν κ) P) = aeval x P := fun P => by
    rw [aeval_rename, hyx]
  have valuation_transfer_of_weights : ∀ l (P : MvPolynomial (σ ⊕ ν) ℤ),
      pderiv (include_left_summands σ ν κ l) (rename (include_left_summands σ ν κ) P) = rename (include_left_summands σ ν κ) (pderiv l P) :=
    fun l P => pderiv_rename include_left_summands_injective l P
  have h_loc_4971 : ∀ (l : σ ⊕ ν) (k : κ),
      pderiv (include_left_summands σ ν κ l) (X (.inr (.inr k)) : MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ) = 0 := fun l k =>
    pderiv_X_of_ne (by cases l <;> simp [include_left_summands])
  have hnew : ∀ k k', aeval y (pderiv (.inr (.inr k)) (extend_polynomial_system ρ p q (.inr k'))) =
      if k' = k then aeval x (q k) else 0 := fun k k' => by
    by_cases h : k' = k
    · subst h; simp [extend_polynomial_system, derivative_rename_fresh_variable, heval]
    · simp [extend_polynomial_system, derivative_rename_fresh_variable, h, pderiv_X_of_ne (fun e => h (Sum.inr_injective (Sum.inr_injective e)))]
  refine ⟨fun i => ?_, ?_, fun s t => hT.2.2.1 s t, fun s i => ?_⟩
  · cases i with
    | inl i => simp [extend_polynomial_system, heval, hT.1 i]
    | inr k => simp [extend_polynomial_system, heval, h_loc_99, (hu k).2]
  · let C : Matrix κ ν F := Matrix.of fun k j => aeval y (pderiv (.inr (.inl j)) (extend_polynomial_system ρ p q (.inr k)))
    have blo_104 : (Matrix.of fun i j => aeval y (pderiv (.inr j) (extend_polynomial_system ρ p q i))) =
        Matrix.fromBlocks (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) 0 C
          (Matrix.diagonal fun k => aeval x (q k)) := by
      ext i j
      rcases i with i | k <;> rcases j with j | j
      · exact (congrArg (aeval y) (valuation_transfer_of_weights (.inr j) (ρ i))).trans (heval _)
      · simp [extend_polynomial_system, derivative_rename_fresh_variable]
      · rfl
      · rw [Matrix.of_apply, hnew, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h]
    rw [blo_104, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.mpr fun k _ => (hu k).1)
  · rw [sum_split_last_summand]
    cases i with
    | inl i =>
      have h := hT.2.2.2 s i
      simp only [extend_polynomial_system, Sum.elim_inl, derivative_rename_fresh_variable, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, valuation_transfer_of_weights, heval]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases l <;> rfl
    | inr k =>
      have hk := wed_100 s k
      have hsum : ∑ k', (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (.inr (.inr k')) *
          aeval y (pderiv (.inr (.inr k')) (extend_polynomial_system ρ p q (.inr k))) = v' s k * aeval x (q k) := by
        simp only [hnew]
        simp
      rw [hsum]
      have hold' : ∀ l, aeval y (pderiv (include_left_summands σ ν κ l) (extend_polynomial_system ρ p q (.inr k))) =
          aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k)) := fun l => by
        simp [extend_polynomial_system, valuation_transfer_of_weights, heval, h_loc_4971, h_loc_99]
        ring
      simp only [hold']
      have polynomial_span_condition_holds : ∀ l, (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (include_left_summands σ ν κ l) = v s l := by
        intro l; cases l <;> rfl
      simp only [polynomial_span_condition_holds]
      have : ∑ l, v s l * (aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k))) =
          -∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hk]
      ring

end h_arg_1768

theorem polynomial_height_condition_of_coset_bounds : polynomial_condition_of_lift_and_coset_bounds := by
  intro adj_101 G G' hL hQ hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu wed_100
  classical
  have h_le_3205 : card κ ≤ g := by omega
  have hgg' : g + 1 ≤ (g + 1) * (1 + g * G g) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : card (σ ⊕ (ν ⊕ κ)) ≤ (g + 1) * (1 + g * G g) := by
    simp only [Fintype.card_sum] at hcard ⊢; omega
  have hb : ∀ i, Bounded_1 ((g + 1) * (1 + g * G g)) (extend_polynomial_system ρ p q i) := by
    rintro (i | k)
    · exact effective_form_bound_mono (by omega) (bounded_rename_of_le include_left_summands_injective (hρ i))
    · exact effective_form_bound_mono hgg' (bounded_mul_var_sub _ (bounded_rename_of_le include_left_summands_injective (hpq k).1)
        (bounded_rename_of_le include_left_summands_injective (hpq k).2))
  rcases hF _ σ (ν ⊕ κ) (extend_polynomial_system ρ p q) hc hb F _ _ (polynomial_system_specialization_2 hT hu wed_100) with hE | hF'
  · exact Or.inl (exceptional_mono_1 ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (twice_growth_le_lift hL g)) hE)
  refine Or.inr fun a b ha hb' => (hF' (fun w t => .inr (.inr (a w t))) (fun w t => .inr (.inr (b w t))) ha hb').trans ?_
  set d := finrank ℚ F with hd
  set S := ∑ l, logHeight₁ (x l) with hS
  have h_loc_9470 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hu1 : ∀ k, logHeight₁ (u k) ≤ G g * (d + S) := fun k => by
    have h := hQ g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [AbcStatement_1.ht, ← Finset.sum_div] at h
    rw [← hd, ← hS] at h
    have h2 : logHeight₁ (u k) / d * d ≤ G g * (1 + S / d) * d := mul_le_mul_of_nonneg_right h h_loc_9470.le
    rw [div_mul_cancel₀ _ h_loc_9470.ne'] at h2
    calc logHeight₁ (u k) ≤ G g * (1 + S / d) * d := h2
      _ = G g * (d + S) := by field_simp
  have hU : ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      S + card κ * (G g * (d + S)) := by
    rw [sum_split_last_summand]
    refine add_le_add (le_of_eq ?_) ?_
    · exact Finset.sum_congr rfl fun l _ => by cases l <;> rfl
    · calc ∑ k, logHeight₁ (u k) ≤ ∑ _k : κ, (G g * (d + S) : ℝ) := Finset.sum_le_sum fun k _ => hu1 k
        _ = card κ * (G g * (d + S)) := by simp
  have hm1 : ((1 + card κ * G g : ℕ) : ℝ) * (g + 1) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : (1 + card κ * G g) * (g + 1) ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) h_le_3205
      nlinarith
    exact_mod_cast this
  have par_101 : ((card κ * G g : ℕ) : ℝ) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : card κ * G g ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) h_le_3205
      nlinarith
    exact_mod_cast this
  have hθ := mul_le_mul_of_nonneg_left (recursive_complexity_comparison adj_101 hL g F) h_loc_9470.le
  set g' := (g + 1) * (1 + g * G g)
  have hpos : (0 : ℝ) < g' + 1 := by positivity
  have h_loc_15793 : 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      1 / ((g : ℝ) + 1) * S + d := by
    push_cast at hm1 par_101
    have h1 : (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
    have h2 : ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      exact par_101
    calc 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l)
        ≤ 1 / ((g' : ℝ) + 1) * ((1 + (card κ : ℝ) * G g) * S + (card κ : ℝ) * G g * d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) * S + ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) * d := by
          ring
      _ ≤ 1 / ((g : ℝ) + 1) * S + 1 * d :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hS0) (mul_le_mul_of_nonneg_right h2 h_loc_9470.le)
      _ = 1 / ((g : ℝ) + 1) * S + d := by ring
  linarith

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
