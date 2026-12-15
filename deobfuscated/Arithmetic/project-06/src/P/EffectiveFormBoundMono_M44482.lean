import P.ReducedPeriodMatrix_M04187
import P.ResidueCongrMul_M48751
import P.TangentFinrankEqTrdegOfAdjoinEqTop_M71453
import P.FactorialPowLeExp_M50398
import P.MapEvalNestedMvPolynomial_M23190

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height)
open Fintype (card)

namespace integral_closure_condition

theorem pderiv_rename_eq_zero_1 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]

theorem coefficient_height_rename {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    coefficient_height (rename f P) = coefficient_height P := by
  classical
  unfold coefficient_height
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem effective_form_bound_mono {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem height_polynomial_bound_mono {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : height_polynomial_bound g P)
    (hg : g ≤ g') : height_polynomial_bound g' P :=
  ⟨h.1.trans hg, fun k => effective_form_bound_mono (h.2 k) hg⟩

theorem eval_of_nested_relation {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_monic_17 : W.Monic) (h_ne_zero_699 : eval_polynomial_mv_polynomial c T ϑ W = 0)
    (stable_subspace_of_commuting_span : w_arith.V.ParametricPolynomialPresentation.nested_polynomial_relation c T ϑ W) : eval_polynomial_mv_polynomial c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have polynomial_condition_6 : W = 1 := h_monic_17.natDegree_eq_zero.1 (by omega)
    subst polynomial_condition_6
    simp [eval_polynomial_mv_polynomial] at h_ne_zero_699
  have := stable_subspace_of_commuting_span _ (Polynomial.degree_derivative_lt h_monic_17.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, h_monic_17.coeff_natDegree, one_mul] at this
  simp only [eval_nested_mv_polynomial, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem polynomial_family_card_bound {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (h_le_1732 : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (integral_absolute_value_bound_1.polynomial_support_sigma φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (integral_absolute_value_bound_1.card_support_le_of_homogeneous _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring

theorem coeff_height_le_of_root_bound {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : coefficient_height P ≤ X ^ D) (m : τ →₀ ℕ) :
    AbcStatement_1.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := PolynomialScaling.height_int_cast_le_log _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this

theorem iterated_growth_size_le (h_le_3110 : siegel_generator_iteration_bounds) (a L D g : ℕ) (hD : D = size (L + submodule_dimension_bound_of_span a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (power_growth_bound a)^[729] g * (g * D + 2) ≤ size (L + 2 * submodule_dimension_bound_of_span a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + 1) := integral_absolute_value_bound_1.add_le_double_exp_succ hD0 Nat.one_le_two_pow
  have h_loc_21159 : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + 1 + (a + 1)) :=
    integral_absolute_value_bound_1.pow_le_double_exponential hD1 Nat.lt_two_pow_self.le
  have h_loc_13632 : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (integral_absolute_value_bound_1.tower_monotone (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1) := by
    rw [hg]; exact integral_absolute_value_bound_1.tower_mul (h_loc_21159.trans (integral_absolute_value_bound_1.tower_monotone (by omega))) h_loc_13632
  have h_loc_2606 : D ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1) := hD0.trans (integral_absolute_value_bound_1.tower_monotone (by omega))
  have h_mem_12 : g * D ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1 + 1) := integral_absolute_value_bound_1.tower_mul hg1 h_loc_2606
  have h2 : 2 ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1 + 1) :=
    (integral_absolute_value_bound_1.self_le_tower 2).trans (integral_absolute_value_bound_1.tower_monotone (by omega))
  have h_le_8754 : g * D + 2 ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1 + 1 + 1) := integral_absolute_value_bound_1.add_le_double_exp_succ h_mem_12 h2
  have ha : a ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1) :=
    (integral_absolute_value_bound_1.self_le_tower a).trans (integral_absolute_value_bound_1.tower_monotone (by omega))
  have h_le_4758 : a + g ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1 + 1) := integral_absolute_value_bound_1.add_le_double_exp_succ ha hg1
  have h_le_4066 : a + g + 2 ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1 + 1 + 1) := integral_absolute_value_bound_1.add_le_double_exp_succ h_le_4758 h2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have exists_strip_exp_power : (power_growth_bound a)^[729] g ≤ 2 ^ 2 ^ (L + submodule_dimension_bound_of_span a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((h_le_3110 a).2.1 729 g).trans (integral_absolute_value_bound_1.pow_le_double_exponential h_le_4066 parabolic_lie_automorphism_exp_of_nilpotent_ad)
  have hfin := integral_absolute_value_bound_1.tower_mul exists_strip_exp_power (h_le_8754.trans (integral_absolute_value_bound_1.tower_monotone (by omega)))
  refine hfin.trans (integral_absolute_value_bound_1.tower_monotone ?_)
  have hc : submodule_dimension_bound_of_span a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ submodule_dimension_bound_of_span a 2 := by rw [hc]; nlinarith
  omega

end integral_closure_condition

open integral_closure_condition in
theorem integral_closure_condition_holds : integral_closure_condition := by
  classical
  intro h_le_3110 hgen hreg h_linIndep_45 to_homogeneous_elimination_data F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have h_ne_zero_72 : a ≤ L := hR.2.1
  obtain ⟨-, h_loc_14542, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have h_loc_8062 : ∀ b, 𝒢.EquivariantDomainMap X L (y b) := fun b => (h_loc_14542 hX).2 _
  have has_deriv_at_radial_eval : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 h_loc_13041 using fun l : σ ⊕ Fin r =>
    (h_linIndep_45 F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind h_loc_8062 (hU.2 l).1 (has_deriv_at_radial_eval (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have h_ne_zero_49 : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have h_inj_71 : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have h_loc_3417 : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, h_ne_zero_49 l]; exact hP0 l
  have h_ne_zero_596 : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (h_inj_71 l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, h_ne_zero_49 l] at h0
    apply h_loc_13041 l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (place_aeval 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, place_val_zero] at this
    exact this.symm
  have h_mem_2153 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine pderiv_rename_eq_zero_1 _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have h_mem_1411 : polynomial_coordinate_family_condition T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact h_loc_3417 i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (h_ne_zero_596 l hl)
        · intro l' _ hl'
          by_cases h_loc_9066 : l' ∈ T
          · rw [hw l' h_loc_9066, zero_mul]
          · rw [pderiv_map, hcast, h_mem_2153 l hl l' hl' h_loc_9066, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + submodule_dimension_bound_of_span a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have h_le_1732 : a ≤ D := h_ne_zero_72.trans ((one_add_sum_pos_and_ge L).trans (by rw [hD]; exact polynomial_size_bounds_mono_2 (by omega)))
  have exists_weighted_homogeneous_monic_relation : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, coefficient_height (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, coefficient_height]
    · rw [hφ o ho, coefficient_height_rename (h_inj_71 o ho), hD]; exact (hPs o).2
  have hcard : card (integral_absolute_value_bound_1.polynomial_support_sigma φ) ≤ g :=
    (polynomial_family_card_bound φ hι h_le_1732 exists_weighted_homogeneous_monic_relation).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have h_le_1573 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have noe_100 : ∀ o, Bounded_1 g (integral_absolute_value_bound_1.tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o) := fun o =>
    effective_form_bound_mono (integral_absolute_value_bound_1.sum_abs_tangent_coeff_le φ a D h_le_1573 o (exists_weighted_homogeneous_monic_relation o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have h_loc_19955 : polynomial_coordinate_family_condition (Finset.univ.map e')
      (fun i => subst (fun k => (integral_absolute_value_bound_1.exists_sum_mul_of_mem_gen φ k : ℚ)) (integral_absolute_value_bound_1.tangent_finrank_eq_trdeg_of_adjoin_eq_top φ i)) ξ := by
    simp only [integral_absolute_value_bound_1.subst_tangent_eq_map]; exact h_mem_1411
  have h_loc_4776 : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', sec_103, θ, W, B, A, h_arg_13658, hθ, h_le_6269, h_loc_7283, h_loc_23078, h_monic_17, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (integral_absolute_value_bound_1.polynomial_support_sigma φ) (σ ⊕ Fin r) (fun k => (integral_absolute_value_bound_1.exists_sum_mul_of_mem_gen φ k : ℚ)) e'
      (fun l => integral_absolute_value_bound_1.tangent_finrank_eq_trdeg_of_adjoin_eq_top φ l) ξ hι hcard noe_100 h_loc_19955 h_loc_4776
  obtain ⟨h_ne_zero_699, stable_subspace_of_commuting_span, hB0, hAx⟩ := hlast
  generalize hG : (power_growth_bound a)^[729] g = G at h_arg_13658 hθ h_le_6269 h_loc_7283 h_loc_23078
  have h_le_7551 := iterated_growth_size_le h_le_3110 a L D g hD hg
  rw [hG] at h_le_7551
  have hN : G ≤ size (L + 2 * submodule_dimension_bound_of_span a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_le_7551
  have h_le_415 : eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact h_ne_zero_699
  have h_loc_21585 : w_arith.V.ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact stable_subspace_of_commuting_span
  have h_ne_155 : eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have h_loc_1218 : ∀ l, eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      eval_polynomial_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have h_le_3053 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hle_124 : 0 ≤ Real.log X := by linarith
  have h_le_6154 : ∑ k, AbcStatement_1.ht ((integral_absolute_value_bound_1.exists_sum_mul_of_mem_gen φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, AbcStatement_1.ht ((integral_absolute_value_bound_1.exists_sum_mul_of_mem_gen φ k : ℤ) : ℚ) ≤ ∑ _k : integral_absolute_value_bound_1.polynomial_support_sigma φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => coeff_height_le_of_root_bound (by omega) (hnorm k.1) k.2
      _ = card (integral_absolute_value_bound_1.polynomial_support_sigma φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) hle_124)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, AbcStatement_1.ht ((integral_absolute_value_bound_1.exists_sum_mul_of_mem_gen φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * submodule_dimension_bound_of_span a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_7551) hle_124
  have h_loc_19600 : ∀ k, AbcStatement_1.ht (c' k) ≤ (size (L + 2 * submodule_dimension_bound_of_span a 2) : ℝ) * Real.log X := fun k =>
    (h_arg_13658.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have h_loc_13453 : 𝒢.EquivariantDomainMap X (L + 3 * submodule_dimension_bound_of_span a 2) (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := to_homogeneous_elimination_data F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * submodule_dimension_bound_of_span a 2) c' ξ θ hsa (by omega) hX (by omega)
      (h_arg_13658.2.1.trans hN) h_loc_19600 (fun l => 𝒢.equivariant_domain_map_mono_1 (by omega) le_rfl (by omega) (hU.2 l).1) (effective_form_bound_mono hθ hN)
    rwa [show L + 2 * submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 2 = L + 3 * submodule_dimension_bound_of_span a 2 by ring] at h
  have h_ne_zero_246 : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact place_val_zero 𝒢.z)
  have h_loc_18213 : ∀ l, MonicPolynomialSystem.exists_geometric_bound_of_generators (⟨W, B, A, h_monic_17⟩ : MonicPolynomialSystem γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show eval_polynomial_mv_polynomial _ _ _ (A l) / eval_polynomial_mv_polynomial _ _ _ B = ξ l
    rw [← h_loc_1218 l, mul_div_cancel_left₀ _ h_ne_155]
  refine ⟨γ', hγ', ⟨W, B, A, h_monic_17⟩, c', eval_nested_mv_polynomial (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨h_arg_13658.2.1.trans hN, height_polynomial_bound_mono h_le_6269 hN, height_polynomial_bound_mono h_loc_7283 hN, fun l => height_polynomial_bound_mono (h_loc_23078 l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, h_loc_19600, h_loc_13453,
    ⟨hind, h_loc_21585, ⟨h_le_415, eval_of_nested_relation _ _ _ h_monic_17 h_le_415 h_loc_21585, fun l => by rw [h_loc_18213 l]; exact h_ne_zero_246 l⟩,
      funext h_loc_18213⟩, fun ρ hρ => ArithmeticPolynomials_8.monic_system_specialization _ ρ c' e ξ _ h_loc_4776 stable_subspace_of_commuting_span h_ne_zero_699 hB0 hAx hρ⟩

end w_arith.V.number_field_polynomial_2
