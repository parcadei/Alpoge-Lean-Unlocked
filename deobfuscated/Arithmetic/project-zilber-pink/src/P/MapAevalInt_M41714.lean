module
public import P.ProjectiveDifferentialForm_M39175

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private lemma map_aeval_int {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (p : MvPolynomial σ ℤ) : φ (aeval f p) = aeval (φ ∘ f) p := by
  simp only [aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

private lemma aeval_weighted_smul_2 {A σ : Type*} [CommRing A] (w : σ → ℕ) (f : σ → A) (t : A)
    {m : ℕ} (p : MvPolynomial σ ℤ) (hp : p.IsWeightedHomogeneous w m) :
    aeval (fun v => t ^ w v * f v) p = t ^ m * aeval f p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hp (mem_support_iff.mp hd)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul, mul_comm (w _)]
  ring

private lemma scaled_power_relation {A ι κ : Type*} [CommRing A] {n G : ℕ}
    (d : Fin n → MvPolynomial (ι ⊕ κ) ℤ)
    (hd : ∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) ((j + 1) * G))
    (u : ι → A) (v : κ → A) (t V : A) :
    (V * t ^ G) ^ n + ∑ j : Fin n, aeval (Sum.elim u fun c => v c * t) (d j) *
        (V * t ^ G) ^ (n - 1 - (j : ℕ)) =
      t ^ (G * n) * (V ^ n + ∑ j : Fin n, aeval (Sum.elim u v) (d j) * V ^ (n - 1 - (j : ℕ))) := by
  have hsub : (Sum.elim u fun c => v c * t) = fun s =>
      t ^ (Sum.elim (fun _ => 0) (fun _ => 1) s : ℕ) * Sum.elim u v s := by
    funext s
    cases s <;> simp [mul_comm]
  rw [hsub, mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← pow_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_weighted_smul_2 _ _ _ _ (hd j), mul_pow, ← pow_mul]
    have hj : (j + 1 : ℕ) + (n - 1 - j) = n := by omega
    have : G * n = (j + 1) * G + G * (n - 1 - j) := by
      conv_lhs => rw [← hj]
      ring
    rw [this, pow_add]
    ring

private lemma is_integral_of_monic_power_relation_1 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (c : Fin n → R) (w : A)
    (h : w ^ n + ∑ j : Fin n, algebraMap R A (c j) * w ^ (n - 1 - (j : ℕ)) = 0) :
    IsIntegral R w := by
  classical
  refine ⟨Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (n - 1 - (j : ℕ)),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rcases n with _ | n
    · simp
    · refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast (by omega : n + 1 - 1 - (j : ℕ) < n + 1)
  · simpa [Polynomial.eval₂_finsetSum] using h

theorem degree_bound_of_arithmetic_polynomial_bound : arithmetic_specialization_bound := by
  intro hq parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_17868 hbase hinj h_loc_9456 hrw hχ g M hM N₁ h4 hU τ hτ L _ _ i y κ hκ _ F _ _ ρ hρ m₀
    h_loc_23040 L' _ _ _ K' _ _ _ _ _ _ b a β hyb hx0 complex_function_pairing hdu
  classical
  have hθ : ∀ c, theta_value_at_level M τ c = κ * i (y c) := fun c => by
    simpa using congrFun hκ c
  have h_loc_8506 : κ ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT, eva_108⟩ := hχ g M hM h4 τ hτ
    obtain ⟨c, h_loc_6340, -⟩ := hT.2.surjOn (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    apply eva_108
    simp only [rank_condition_polynomial_1, map_prod, eval_X, period_coordinate_value]
    exact Finset.prod_eq_zero (Finset.mem_coe.mp h_loc_6340) (by simp [hθ])
  have analytic_polynomial_condition_of_special_linear : theta_value_at_level M τ b ≠ 0 := by
    rw [hθ]
    exact mul_ne_zero h_loc_8506 ((map_ne_zero i).mpr hyb)
  have key : ∀ e : Fin (g + 1) → Der_100 g M, ∃ V : evaluation_field hM ρ,
      projective_differential_form L (fun j => evaluation_coordinate hM ρ (e j)) =
        (V * algebraMap L (evaluation_field hM ρ) (y b ^ 2)) • m₀.base_change_volume_form L _ ∧
      ∃ (n : ℕ) (d : Fin n → MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℤ),
        (∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1))
          ((j + 1) * (g + 1))) ∧
        ((N₁ : evaluation_field hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (evaluation_field hM ρ) (y c / y b))
            (evaluation_coordinate hM ρ)) (d j) * ((N₁ : evaluation_field hM ρ) * V) ^ (n - 1 - (j : ℕ))
          = 0 := by
    intro e
    obtain ⟨c, hc⟩ := h_loc_17868 g L (evaluation_field hM ρ) m₀
      (projective_differential_form L fun j => evaluation_coordinate hM ρ (e j))
    have hA : algebraMap L (evaluation_field hM ρ) (y b ^ 2) ≠ 0 :=
      (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
    obtain ⟨V, h_mem_256⟩ : ∃ V, V * algebraMap L (evaluation_field hM ρ) (y b ^ 2) = c :=
      ⟨c / algebraMap L (evaluation_field hM ρ) (y b ^ 2), div_mul_cancel₀ c hA⟩
    refine ⟨V, by rw [h_mem_256]; exact hc, ?_⟩
    obtain ⟨n, d, hd, local_valuation_transfer_of_variable_family⟩ := hU (fun s => Option.elim s (e 0) fun j => e j.succ) b
    refine ⟨n, d, hd, ?_⟩
    have h_loc_17422 := hrw g M hM τ hτ L i y κ hκ h_loc_8506 F ρ hρ m₀ h_loc_23040 b e V hyb
      (by rw [smul_smul, h_mem_256]; exact hc)
    let subst : Der_100 g M ⊕ Der_100 g M →
        MvPolynomial (Option (Der_100 g M)) L :=
      Sum.elim (fun c => MvPolynomial.C (y c / y b)) (fun c => X (some c))
    let P : MvPolynomial (Option (Der_100 g M)) L :=
      ((N₁ : MvPolynomial (Option (Der_100 g M)) L) * X none) ^ n + ∑ j : Fin n,
        aeval subst (d j) * ((N₁ : MvPolynomial (Option (Der_100 g M)) L) * X none) ^
          (n - 1 - (j : ℕ))
    let k : Option (Der_100 g M) → evaluation_field hM ρ :=
      fun o => Option.elim o V (evaluation_coordinate hM ρ)
    have h_loc_10290 : (⇑(aeval k : MvPolynomial _ L →ₐ[L] evaluation_field hM ρ).toRingHom ∘ subst) =
        Sum.elim (fun c => algebraMap L (evaluation_field hM ρ) (y c / y b))
          (evaluation_coordinate hM ρ) := by
      funext s
      cases s <;> simp [subst, k]
    have ultrafilter_prime_weight : aeval k P = ((N₁ : evaluation_field hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (evaluation_field hM ρ) (y c / y b))
            (evaluation_coordinate hM ρ)) (d j) *
            ((N₁ : evaluation_field hM ρ) * V) ^ (n - 1 - (j : ℕ)) := by
      simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, aeval_X]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [← h_loc_10290, ← map_aeval_int]
      rfl
    rw [← ultrafilter_prime_weight]
    apply hinj g M hM L i τ F ρ hτ hρ
    obtain ⟨hr, exi_115⟩ := h_loc_9456 g M hM L i τ F ρ hτ hρ
    filter_upwards [exi_115 _ P k, MeasureTheory.ae_all_iff.2 hr, h_loc_17422] with z hz h_ne_zero_640 h_le_440
    rw [hz]
    set t := (the_102 M τ z (standard_derivation_conditions hM))⁻¹
    set derivation_bound_of_polynomial_system := fun o => twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
      ((k o : evaluation_field hM ρ) : F) z
    have hs : (⇑(eval₂Hom i derivation_bound_of_polynomial_system) ∘ subst) = Sum.elim
        (fun c => theta_value_at_level M τ c / theta_value_at_level M τ b)
        (fun c => the_102 M τ z c * t) := by
      funext s
      cases s with
      | inl c => simp [subst, hθ, map_div₀, mul_div_mul_left _ _ h_loc_8506]
      | inr c => simp [subst, derivation_bound_of_polynomial_system, k, h_ne_zero_640 c, div_eq_mul_inv, t]
    have h_loc_21870 : derivation_bound_of_polynomial_system none =
        theta_derivative_coordinate M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b *
          t ^ (g + 1) := by
      simp [derivation_bound_of_polynomial_system, k, h_le_440, div_eq_mul_inv, inv_pow, t]
    show eval₂Hom i derivation_bound_of_polynomial_system P = 0
    have h_loc_5629 : ∀ j, eval₂Hom i derivation_bound_of_polynomial_system (aeval subst (d j)) = aeval (Sum.elim
        (fun c => theta_value_at_level M τ c / theta_value_at_level M τ b)
        (fun c => the_102 M τ z c * t)) (d j) := fun j => by
      rw [← hs]
      exact map_aeval_int _ _ _
    simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, eval₂Hom_X', h_loc_5629, h_loc_21870]
    rw [show ∀ w : ℂ, (N₁ : ℂ) * (w * t ^ (g + 1)) = N₁ * w * t ^ (g + 1) from fun w => by ring,
      scaled_power_relation d hd (fun c => theta_value_at_level M τ c / theta_value_at_level M τ b)
        (fun c => the_102 M τ z c) t, local_valuation_transfer_of_variable_family τ hτ analytic_polynomial_condition_of_special_linear z, mul_zero]

  choose V hVW h_loc_21031 using key
  set x0 : K' := specialized_rank_value hM ρ (a 0)
  have hW : projective_differential_form L' (fun j => (specialized_rank_value hM ρ (a j) : K')) =
      ∑ e : Fin (g + 1) → Der_100 g M, (∏ j, algebraMap L' K' (a j (e j))) •
        ((algebraMap (evaluation_field hM ρ) K' (V e) * algebraMap L K' (y b ^ 2)) •
          m₀.base_change_volume_form L' K') := by
    rw [show (fun j => (specialized_rank_value hM ρ (a j) : K')) = fun j => ∑ c, algebraMap L' K' (a j c) *
        algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) from rfl, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hb := hbase g L (evaluation_field hM ρ) m₀ L' K' (fun j => evaluation_coordinate hM ρ (e j)) _
      (hVW e)
    rw [map_mul, ← IsScalarTower.algebraMap_apply] at hb
    exact congrArg _ hb
  have h_loc_10788 : x0 ^ (g + 1) • exteriorPower.ιMulti K' g (fun j : Fin g =>
      KaehlerDifferential.D L' K' ((specialized_rank_value hM ρ (a j.succ) : K') / x0)) =
      projective_differential_form L' (fun j => (specialized_rank_value hM ρ (a j) : K')) :=
    hq g L' K' (fun j => (specialized_rank_value hM ρ (a j) : K')) hx0
  have eva_108 : algebraMap L K' (y b ^ 2) • m₀.base_change_volume_form L' K' ≠ 0 :=
    smul_ne_zero ((map_ne_zero _).2 (pow_ne_zero 2 hyb)) complex_function_pairing
  have hβ : x0 ^ (g + 1) * β = ∑ e : Fin (g + 1) → Der_100 g M,
      (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (evaluation_field hM ρ) K' (V e) := by
    apply smul_left_injective K' eva_108
    simp only
    rw [← smul_smul, ← hdu, h_loc_10788, hW, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_smul]
  have hY : ∀ c, algebraMap L K' (y c / y b) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun eval_complexity_bound : Fin (g + 1) × Der_100 g M => algebraMap L' K' (a eval_complexity_bound.1 eval_complexity_bound.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
  have hR : ∀ c, algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) / x0 ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun eval_complexity_bound : Fin (g + 1) × Der_100 g M => algebraMap L' K' (a eval_complexity_bound.1 eval_complexity_bound.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hA : ∀ j c, algebraMap L' K' (a j c) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun eval_complexity_bound : Fin (g + 1) × Der_100 g M => algebraMap L' K' (a eval_complexity_bound.1 eval_complexity_bound.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) / x0)) :=
    fun j c => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(j, c), rfl⟩)))
  have hint : ∀ e, IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun eval_complexity_bound : Fin (g + 1) × Der_100 g M => algebraMap L' K' (a eval_complexity_bound.1 eval_complexity_bound.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) / x0)))
      ((N₁ : K') * algebraMap (evaluation_field hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    intro e
    obtain ⟨n, d, hd, hE⟩ := h_loc_21031 e
    refine is_integral_of_monic_power_relation_1
      (fun j => aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) _ ?_
    have h_loc_9932 : ∀ j, algebraMap (Algebra.adjoin ℤ
        (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
          Set.range (fun eval_complexity_bound : Fin (g + 1) × Der_100 g M => algebraMap L' K' (a eval_complexity_bound.1 eval_complexity_bound.2)) ∪
          Set.range (fun c => algebraMap L K' (y c / y b)) ∪
          Set.range (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) / x0)))
        K' (aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) =
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) * x0⁻¹)) (d j) := by
      intro j
      rw [← RingHom.coe_coe (algebraMap _ K'), map_aeval_int]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [div_eq_mul_inv]
    simp only [h_loc_9932]
    rw [scaled_power_relation d hd (fun c => algebraMap L K' (y c / y b))
      (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c)) x0⁻¹]
    have hle_121 : ((N₁ : K') * algebraMap (evaluation_field hM ρ) K' (V e)) ^ n + ∑ j : Fin n,
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c))) (d j) *
        ((N₁ : K') * algebraMap (evaluation_field hM ρ) K' (V e)) ^ (n - 1 - (j : ℕ)) = 0 := by
      have h := congrArg (algebraMap (evaluation_field hM ρ) K') hE
      rw [map_zero] at h
      rw [← h]
      simp only [map_add, map_pow, map_mul, map_natCast, map_sum]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg₂ _ ?_ rfl
      rw [map_aeval_int]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [← IsScalarTower.algebraMap_apply]
    rw [hle_121, mul_zero]
  have h_loc_5238 : (N₁ : K') * β = ∑ e : Fin (g + 1) → Der_100 g M,
      (∏ j, algebraMap L' K' (a j (e j))) *
        ((N₁ : K') * algebraMap (evaluation_field hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    have hx : x0 ^ (g + 1) ≠ 0 := pow_ne_zero _ hx0
    have hβ' : β = (∑ e : Fin (g + 1) → Der_100 g M,
        (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (evaluation_field hM ρ) K' (V e)) *
          x0⁻¹ ^ (g + 1) := by
      rw [← hβ, inv_pow]
      field_simp
    rw [hβ', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h_loc_5238]
  refine IsIntegral.sum _ fun e _ => IsIntegral.mul (IsIntegral.prod _ fun j _ => ?_) (hint e)
  exact isIntegral_algebraMap (x := (⟨_, hA j (e j)⟩ : Algebra.adjoin ℤ _))

end w_arith.AbelianHeights_1
