import P.MapEvalNestedMvPolynomial_M91749

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open w_arith MvPolynomial NumberField Ari_102.Pri_101.PolynomialElimination_2 w_arith.V
    NumberFieldPolynomials_7.FiltrationBreakpoints
  w_arith.V.EffectiveForm_1

theorem arithmetic_tuple_bound_mono {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → ℚ} (H : tuple_height_bound_1 e h t)
    (he : e ≤ e') (hh : h ≤ h') :
    tuple_height_bound_1 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

theorem is_etale_polynomial_presentation.laurent_option_evaluation {Φ : Type} {v : Φ → ℚ} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : ℚ × ℚ × ℤ × ℤ}
    (h : is_etale_polynomial_presentation v b μ y) (u : Bool × Bool → ℚˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (eval_laurent_term_1 v u) =
        exists_factor_cyclic_quotient u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [exists_factor_cyclic_quotient, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

theorem AnalyticLocalSection.coordinate_factor_nonzero {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : AnalyticLocalSection σ s s' r}
    {z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' ℚ} (h : κ.Regular_1 z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.eval2_pderiv_sum_smul_map z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
    (h.2.2 _).ne_zero, one_ne_zero, mul_ne_zero (by split_ifs <;> positivity) (h.2.2 _).ne_zero]

theorem exists_bounded_auxiliary_indices {r K k l y : ℕ} (hr : 0 < r) (hK : r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) :
    ∃ l', l' + (r - 1) * (l + 10 * K + 10 + 1) = r * (l - y - 4) ∧ l' ≤ l + 10 * K + 10 ∧
      2 * k * (K * (l + 10 * K + 10 - l') + 4 * (K + 1) ^ 2) ≤ l' ∧ 10 * K + 10 ≤ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (y + K + 1) := ⟨_, rfl⟩
  have h₁ : r * (y + 10 * K + 15) + (y + 10 * K + 15) ≤ 15 * T :=
    (Nat.succ_mul _ _).ge.trans ((Nat.mul_le_mul (by omega : _ ≤ K + 1)
        (by omega : _ ≤ 15 * (y + K + 1))).trans_eq
      (by rw [hT]; ring))
  have h₂ : 100 * (k * ((K + 1) * T)) ≤ l := le_of_eq_of_le (by rw [hT]; ring) hl
  have h₃ : T ≤ k * ((K + 1) * T) := (Nat.le_mul_of_pos_left _ K.succ_pos).trans
      (Nat.le_mul_of_pos_left _ hk)
  have h₄ : (K + 1) ^ 2 ≤ (K + 1) * T := by
    rw [sq, hT]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * (y + 10 * K + 15) + (y + 4) ≤ l)
  refine ⟨t, ?_, by omega, ?_, by omega⟩
  · rw [show r * (y + 10 * K + 15) + (y + 4) + t - y - 4 =
        r * (y + 10 * K + 15) + t by omega, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring
  · have h₅ : K * (r * (y + 10 * K + 15) + (y + 4) + t + 10 * K + 10 - t) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul K.le_succ (by omega)
    refine (Nat.mul_le_mul_left _ (by linarith : _ ≤ 19 * ((K + 1) * T))).trans ?_
    linarith

theorem uniform_height_condition_holds : etale_solution_uniform_height_condition := by
  classical
  rintro exists_bihomogeneous_coordinates h_le_3895 h_loc_3106 a G G' ⟨power_growth_bound, up⟩ hM hF σ _ _ r 𝓛 K k δ l y g Q x V A J Λ hr hs hk hK hδ hy
      hl ha hg h_loc_14065
    ⟨γ', _, c', r', ν, h_loc_7326, hc', hr', hq, hN⟩ blo_104 hH h_loc_4271
  obtain ⟨mono, exists_uniform_valuation_bound_of_is_algebraic, add, -⟩ := (exists_bihomogeneous_coordinates a).2.2 G power_growth_bound
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := exists_bounded_auxiliary_indices hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => h_loc_3106 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have h_le_4989 : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h_le_8770 : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec h_le_4989 h_le_8770
  generalize l + 10 * K + 10 = D at sec h_le_4989 e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => exists_uniform_valuation_bound_of_is_algebraic 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have singleton_height_bound_iff : W ≤ G^[1] g := h_le_8770.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 singleton_height_bound_iff).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W singleton_height_bound_iff singleton_height_bound_iff).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have h_le_2987 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have h_le_2583 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have h_le_8423 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have h_le_758 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono exists_uniform_valuation_bound_of_is_algebraic add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have h_loc_11639 : 0 ≤ Λ := by
    obtain ⟨-, -, m₀, m₁, -, -, h, -⟩ := hN
    exact le_trans (by exact_mod_cast Real.log_natCast_nonneg (m₀ * m₁)) h
  have H1 : 1 + Λ ≤ 𝓛.height_1 + Λ := add_le_add (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have exi_138 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (𝓛.height_1 + Λ) ≤ J := fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) blo_104
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have has_maximal_galois_displacement : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : 𝓛.height_1 + Λ ≤ J := by simpa using exi_138 1 (Nat.mul_pos (by omega) (by omega))
  have complex_block_matrix : 0 ≤ J := by linarith
  obtain ⟨u, infinite_place_bounds_1, κ₁, u₁, finite_index_system_data, u₃, u₄, u₅⟩ :=
      h_le_3895 σ r r' _ K k D W l' 𝓛 (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂ h_le_4989 e₃
    h_loc_14065 hN ((mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg _)).trans
      (exi_138 _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH h_loc_4271
  rcases hM σ γ' _ r r' δ g D W l' 𝓛 (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ h_le_4989 h_le_8770 hg h_loc_7326 hc' hδ h_loc_14065 hN hq
    with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, lie_representation_subquotient, pt, wed_100, hz, all⟩
  · refine arithmetic_tuple_bound_mono h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := exi_138 ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (finite_index_system_data _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (finite_index_system_data _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := lie_representation_subquotient ℚ c _ ϑ v sat pt
  rw [hz] at rep
  have exists_uniform_residue_bound := fun f i => ((rep f).2.2 i).laurent_option_evaluation u (AnalyticLocalSection.coordinate_factor_nonzero (rep f).1 h_loc_14065.ne_zero i)
  have local_exponent_sum_sub_correction := fun f => (rep f).2.1.laurent_option_evaluation u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have norm_sq_mul_pow_le_sum_of_squares : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, Bounded_1 (G g) P → Bounded_1 g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => 2 ^ l + 1}, P ∈ weight_filtration_1 p _ _ 1 (20 * K * W : ℕ) →
          P ∈ weight_filtration_1 p _ _ 1 g₂ := fun h =>
    mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, h_loc_2331, h_arg_4896, h_arg_13626, h_arg_12628⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine arithmetic_tuple_bound_mono (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
    ⟨v₁, v₂, v₃.trans le, norm_sq_mul_pow_le_sum_of_squares h_loc_2331, ⟨h_arg_4896.1.trans le, fun i => norm_sq_mul_pow_le_sum_of_squares (h_arg_4896.2 i)⟩, fun f =>
    ⟨(h_arg_13626 f).1.trans le, fun i => norm_sq_mul_pow_le_sum_of_squares ((h_arg_13626 f).2 i)⟩, fun b => norm_sq_mul_pow_le_sum_of_squares (h_arg_12628 b)⟩ ⟨size.1.trans le, fun f i =>
        ⟨(size.2 f i).1.trans le, fun b μ h => ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) ℚ
        (by rw [Module.finrank_self]; omega) J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (wed_100 f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ complex_block_matrix))
    (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I lie_representation_subquotient p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := exi_138 ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [h_le_2987, discr_rat, Int.cast_one, abs_one, Real.log_one]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := exi_138 ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [h_le_2987]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₁ : ∑ l, AbcStatement_1.ht (x l) ≤ K * J := by simpa [AbcStatement_1.ht] using hH
    have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ h₁) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ complex_block_matrix]
  · exact_mod_cast (by omega : 4 * K + 1 ≤ g₂)
  · exact (congrArg w (exists_uniform_residue_bound _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (exists_uniform_residue_bound _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.local_exponent_sum_sub_correction v u f = _ := local_exponent_sum_sub_correction
    have h : J ≤ ExplicitBounds_1.place_selection_height (𝒩.classes.local_exponent_sum_sub_correction v u) f₀ f₁ := by
      simpa only [ExplicitBounds_1.place_selection_height, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left (complex_block_matrix.trans h) (Nat.one_le_cast.2 (by omega)))

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
