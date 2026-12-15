import P.HomogeneousTangentRelation_M17773
import P.LogHeightProductLeSum_M14374
import P.ExistsBoundedLocalIdealExpansion_M64586
import P.ExistsUniformTraceBound_M57288

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K MvPolynomial Height Module plane_point_data

def polynomial_level_bound (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def genus_level_degree_bound (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ polynomial_level_bound g N * ((g + 2) ^ polynomial_level_bound g N + polynomial_level_bound g N)) +
    polynomial_level_bound g N

theorem computable_genus_degree_bound : Computable₂ genus_level_degree_bound := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := ind_102.val_166.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => polynomial_level_bound x.1 x.2 :=
    ind_102.val_166.mul hg (ind_102.val_166.pow (ind_102.val_166.mul hg (ind_102.val_166.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ polynomial_level_bound x.1 x.2 := ind_102.val_166.pow (ind_102.val_166.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := ind_102.val_166.pow .snd .fst
  exact ind_102.val_166.add (ind_102.val_166.mul (ind_102.val_166.mul hN hN) (ind_102.val_166.mul hn (ind_102.val_166.add hn hd))) hd

namespace plane_point_data

theorem height_bound_of_dense_specializations {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, is_etale_polynomial_presentation i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (wed_100 : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := exists_fourier_family d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at wed_100 ha ⊢
  obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := exists_separator_over_field i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (log_height_product_le_sum fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (wed_100 _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using le_mul_pow_succ_of_div_le⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem coordinate_condition_of_period_support (h : Adj_101 Ω) (hN : Even N) (f : κ → FiniteRelationWitnesses (Fin g) N) : complex_coordinate_condition_1 fun a => exi_109 N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (Wei_100.product_ne_zero h Finset.univ
    (fun t _ => weighted_frame_of_homogeneous h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem exists_auxiliary_of_orbit_approximation (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → FiniteRelationWitnesses (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (polynomial_level_bound g N) ∧ ∀ a, eval (exi_109 N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine exists_vanishing_of_eval_dependent _ hP hi fun hi => ?_
  have e := Wei_100.elliptic_relation_descent h hN N₀ (by positivity) (fun u => weighted_frame_of_homogeneous h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem normalized_point_product_formula [Fintype κ] (dense : simultaneous_nonvanishing_at_generic_points) (h : Adj_101 Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → FiniteRelationWitnesses (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, exi_109 N Ω (torsion_card_le_degree_pow M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, exi_109 N Ω a (f (m j)) = 0 := by
  by_contra ha
  obtain ⟨l, hl⟩ := dense g N M d 1 Ω {∑ m, C (ρ m) * ∏ j, X (0, f (m j))} h hN M₀ hM
    (by
      rw [Finset.sum_singleton]
      refine (IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul ?_ _).totalDegree_le
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((0 : Fin 1), f (m j)))
    fun H hH => by
      rw [Finset.mem_singleton.1 hH]
      exact ⟨⟨∑ _j : Fin d, Pi.single 0 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
        (IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X ℂ _ _).C_mul _⟩,
        fun _ => a, by simpa using ha⟩
  exact hl _ (Finset.mem_singleton_self _) (by simpa using hρ (l 0))

theorem eval_pderiv_rename_option {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := sum_mul_pderiv_rename (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem level_bound_of_free_family (exists_bounded_rational_representation : etale_presentation_with_log_height_bound) (dense : simultaneous_nonvanishing_at_generic_points) {L : Type} [Field L] [NumberField L]
    (z : AlgebraicPeriodData g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (polynomial_level_bound g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → FiniteRelationWitnesses (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((exi_109 N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (polynomial_level_bound g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (exi_109 N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (exi_109 N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ polynomial_level_bound g N * ((g + 2) ^ polynomial_level_bound g N +
        polynomial_level_bound g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using exists_bounded_rational_representation g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, entry_condition, hQ, wed_100⟩ := exists_auxiliary_of_orbit_approximation z.exi_130 hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := homogeneous_polynomial_vanishing (coordinate_condition_of_period_support z.exi_130 hN e) none free _ Q entry_condition hQ wed_100
  obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := height_bound_of_dense_specializations z.i (q := fun a => exi_109 N z.Ω a ∘ e) (t := torsion_card_le_degree_pow M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (normalized_point_product_formula dense z.exi_130 hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ polynomial_level_bound g N = n
  generalize polynomial_level_bound g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end plane_point_data

theorem arithmetic_system_of_density (kernel : arithmetic_polynomial_condition_8) (exists_bounded_rational_representation : etale_presentation_with_log_height_bound) (dense : simultaneous_nonvanishing_at_generic_points) :
    arithmetic_system_condition genus_level_degree_bound := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : polynomial_level_bound g N ≤ genus_level_degree_bound g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := homogeneous_tangent_relation (p := exi_109 N z.Ω) (valuation_comparison_of_linear_forms N z.Ω) (coordinate_condition_of_period_support z.exi_130 hN id)
    (fun n Q => kernel g N n z.Ω Q z.exi_130) fun a => Function.ne_iff.1 (hI _ z.exi_130 a)
  choose ρ h_loc_7310 rho_eq_of_mem_level_two h_loc_2488 h_loc_8961 using fun b : FiniteRelationWitnesses (Fin g) N => level_bound_of_free_family exists_bounded_rational_representation dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((log_height_prod_le_sum ρ h_loc_2488).trans (Finset.sum_le_sum fun b _ => h_loc_8961 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, eval_pderiv_rename_option hb]
    exact ⟨h_loc_7310 b, rho_eq_of_mem_level_two b⟩

end NumberFieldEmbeddings_1
