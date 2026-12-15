module

public import P.SiegelScaleBounds_M04396
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.SumCharacterEqJointCondition_M70864
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SumCharacterSplit_M03621
public import P.BoxConeOfObservable_M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
  [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {q : σ → ℕ} [∀ α, NeZero (q α)]


private theorem fst_equiv_coefficient_condition {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    padic_coefficient_condition fun a => (E a).1 := by
  intro c
  have h1 : Nat.card {a // (E a).1 = c} = Nat.card {b : Δ × Φ // b.1 = c} :=
    Nat.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b : Δ × Φ // b.1 = c} = Fintype.card Φ := by
    rw [Nat.card_congr (⟨fun b => b.1.2, fun f => ⟨(c, f), rfl⟩, fun b => by
      obtain ⟨⟨evr_100, blm_100⟩, hb⟩ := b
      simp only at hb
      subst hb
      rfl, fun _ => rfl⟩ : {b : Δ × Φ // b.1 = c} ≃ Φ)]
    exact Nat.card_eq_fintype_card
  rw [h1, h2, Fintype.card_congr E, Fintype.card_prod, mul_comm]

private theorem coefficient_condition_snd {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    padic_coefficient_condition fun a => (E a).2 :=
  fst_equiv_coefficient_condition (E.trans (Equiv.prodComm Δ Φ))

private theorem combine_residue_coordinates_bijective {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => combine_residue_families_1 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [combine_residue_families_1] using this
  · funext i
    simp [combine_residue_families_1]

private theorem uniform_family_sum_split {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
    [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (e : σ ≃ σ₁ ⊕ σ₀) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (A : characteristic_locus → ∀ α, Γ α) (hA : siegel_uniformization_1 A) (u : σ → w.A.M.F)
    (hu : ∀ α, bou_100 (fun o => A o α) (u α) ∧ (u α).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    prime_power_fiber_scaling_finset_sum Finset.univ u =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := w.A.toNormalizedMeasureAction)
    ((joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨mem_polar_cone_of_action_eq_zero (hu α).2, (hu α).1⟩)
  rw [h_loc_5357.sum_character_equiv e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact sum_character_split h_loc_5357 (u := u ∘ e.symm) (fun s => hmem _)

private theorem invariant_pair_modulus_congr {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : τ → ℕ → ℝ → ℝ≥0} {q₁ : τ → ℕ} [∀ i, NeZero (q₁ i)] {Q Q' : τ → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q' i)]
    (hQ : Q' = Q) (J' : ∀ i, w.InvariantPairApproximation sc (Q' i) (a i)) (J : ∀ i, w.InvariantPairApproximation sc (Q i) (a i))
    (blo_104 : ∀ i, HEq (J' i) (J i)) (y : Inv_100 w (∀ i, ZMod (q₁ i))) {ε : ℝ}
    (h : Le combine_residue_families_1 (Inv_100.wei_100 fun i => (J' i).toEquivariantApproximation.toInv_100) y ε) :
    Le combine_residue_families_1 (Inv_100.wei_100 fun i => (J i).toEquivariantApproximation.toInv_100) y ε := by
  subst hQ
  have h_le_2654 : J' = J := funext fun i => eq_of_heq (blo_104 i)
  subst h_le_2654
  exact h

private theorem uniformization_error_le {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    (ha : ∀ m μ, a m μ = 0) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) : isi_100 (J.Y X) ≤ sc.e := by
  obtain ⟨P, h_loc_14536, hP⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (J.names X hX) sc.ultrascale_error_lt_one
  obtain ⟨E, hE⟩ := J.invariant_pair_prime_approximation w hX P h_loc_14536
  have hd := hP E (modular_event_bound.mono hE (by linarith [sc.tau_pos]))
  have h7 := sc.ω.seven_le_mem P h_loc_14536
  have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P h_loc_14536).1
  have hc : isi_100 (w.con_100 P sc.n a E) ^ 2 = profile_comparison sc.n a a := by
    rw [← pairing_self_eq_norm_sq, w.cone_pairing_eq P h7 J.concatenate_intervals J.concatenate_intervals (modular_event_bound.eventually_norm_sub_fderiv_le_second_variable hE), inner_product_eq_profile_comparison w.exists_int_of_linear_tests hlo J.supp J.supp]
  have h0 : profile_comparison sc.n a a = 0 := by
    have : a = fun _ _ => 0 := funext fun m => funext fun μ => ha m μ
    subst this
    simp [profile_comparison]
  have hc0 : isi_100 (w.con_100 P sc.n a E) = 0 := by
    rw [h0] at hc
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
  have hxc : |isi_100 (J.Y X) - isi_100 (w.con_100 P sc.n a E)| ≤ sc.e := by
    rw [← Ari_102.DenseRationalPlaceSystem.integrality_test_map_residue P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  rw [hc0, sub_zero] at hxc
  exact (le_abs_self _).trans hxc

private theorem dist_character_sum_le {τ : Type} [Fintype τ] [DecidableEq τ] {Γ : τ → Type} [∀ j, Fintype (Γ j)]
    (A : characteristic_locus → ∀ j, Γ j) (hA : siegel_uniformization_1 A) (u : τ → w.A.M.F)
    (hu : ∀ j, bou_100 (fun o => A o j) (u j) ∧ (u j).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ u) 0 = √(∑ j, isi_100 (u j) ^ 2) := by
  have hI := ((joint_iff_marginals_and_independence (E := fun j o => A o j)).1 hA).2
  have h0 : ∀ j, (0 : w.A.M.F) ∈ parameter_fiber_set w.A (fun o => A o j) := fun j => (box_cone_of_observable w.A _).1
  have hd := (dist_character_sum_le_1 w.A hI (x := u) (x' := fun _ => 0) (fun j => ⟨(hu j).1, (hu j).2⟩) h0).1
  rw [finset_sum_character_eq_zero (fun _ _ => rfl)] at hd
  have hn : ∀ k, dist (u k) 0 = isi_100 (u k) := fun k => rfl
  simp only [hn] at hd
  rw [← hd, Real.sqrt_sq dist_nonneg]

def split_residue_equiv (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) :
    (∀ α, ZMod (q α)) ≃ (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j)))) :=
  (Equiv.piCongrLeft (fun α => ZMod (q α)) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi fun s => ZMod (q (e.symm s)))

theorem split_residue_fst_condition (e : σ ≃ σ₁ ⊕ σ₀) :
    padic_coefficient_condition fun X : (∀ α, ZMod (q α)) => (split_residue_equiv e q X).1 :=
  fst_equiv_coefficient_condition (split_residue_equiv e q)

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem split_residue_fst (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (i : σ₁) :
    (split_residue_equiv e q X).1 i = X (e.symm (Sum.inl i)) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem split_residue_snd (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (j : σ₀) :
    (split_residue_equiv e q X).2 j = X (e.symm (Sum.inr j)) := rfl

def invariant_siegel_family_reindex (e : σ ≃ σ₁ ⊕ σ₀) (y : Inv_100 w (∀ i, ZMod (q (e.symm (Sum.inl i))))) : Inv_100 w (∀ α, ZMod (q α)) :=
  exi_108 (fun X => (split_residue_equiv e q X).1) (split_residue_fst_condition e) y

def restrict_left_family (e : σ ≃ σ₁ ⊕ σ₀) (y : Inv_100 w (∀ α, ZMod (q α))) :
    Inv_100 w (∀ i, ZMod (q (e.symm (Sum.inl i)))) :=
  push (exi_108 (split_residue_equiv e q).symm (PrimeLocalAnalysis.uniform_fibers_of_equiv _) y)

variable {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem scale_bounds_extend_left (e : σ ≃ σ₁ ⊕ σ₀) (y : Inv_100 w (∀ i, ZMod (q (e.symm (Sum.inl i)))))
    (hp0 : ∀ j m μ, p (e.symm (Sum.inr j)) m μ = 0)
    (hδ : 0 ≤ δ) (h : siegel_scale_bounds sc (fun i => p (e.symm (Sum.inl i))) y lo U δ) :
    siegel_scale_bounds sc p (invariant_siegel_family_reindex e y) lo U (δ + 300 * sc.e) := by
  intro Q _ hQ hQl J
  have h1 := h (fun i => Q (e.symm (Sum.inl i))) (fun i => hQ _) (fun i => hQl _)
    (fun i => J (e.symm (Sum.inl i)))
  refine ⟨fun d => combine_residue_coordinates_bijective d, fun A X h_le_5470 => ?_⟩
  let E : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
    { toFun := fun pr => (combine_residue_families_1 pr.1 pr.2, pr.2)
      invFun := fun pr => (fun α => pr.1 α - ((pr.2 α).val : ZMod (Q α)), pr.2)
      left_inv := fun pr => by ext <;> simp [combine_residue_families_1]
      right_inv := fun pr => by ext <;> simp [combine_residue_families_1] }
  let A' : characteristic_locus → ∀ α, ZMod (Q α) := fun o => combine_residue_families_1 (A o) (X o)
  have hA : siegel_uniformization_1 A := siegel_uniformization_1.comp h_le_5470 (fst_equiv_coefficient_condition (Equiv.refl _))
  have hA' : siegel_uniformization_1 A' := siegel_uniformization_1.comp h_le_5470 (fst_equiv_coefficient_condition E)
  have dedekind_valuation : siegel_uniformization_1 fun o => ((split_residue_equiv e Q (A o)).1, (split_residue_equiv e q (X o)).1) :=
    siegel_uniformization_1.comp h_le_5470 (fst_equiv_coefficient_condition
      (((split_residue_equiv e Q).prodCongr (split_residue_equiv e q)).trans (Equiv.prodProdProdComm _ _ _ _)))
  have exists_normalized_moment_derivative := h1.2 (fun o => (split_residue_equiv e Q (A o)).1) (fun o => (split_residue_equiv e q (X o)).1) dedekind_valuation
  have h_loc_13737 := ((joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA).1
  have h_loc_3748 := ((joint_iff_marginals_and_independence (E := fun α o => A' o α)).1 hA').1
  have hsA := uniform_family_sum_split e A hA (fun α => (J α).Y (fun o => A o α))
    (fun α => ⟨(J α).fix _ (h_loc_13737 α), (J α).mean _ (h_loc_13737 α)⟩)
  have h_loc_22752 := uniform_family_sum_split e A' hA' (fun α => (J α).Y (fun o => A' o α))
    (fun α => ⟨(J α).fix _ (h_loc_3748 α), (J α).mean _ (h_loc_3748 α)⟩)
  have house_zero_2 : ∀ B : characteristic_locus → ∀ α, ZMod (Q α), siegel_uniformization_1 B →
      dist (prime_power_fiber_scaling_finset_sum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) 0 ≤
        sc.e * √(Fintype.card σ₀) := by
    intro B hB
    have hB0 : siegel_uniformization_1 fun o => (split_residue_equiv e Q (B o)).2 := siegel_uniformization_1.comp hB (coefficient_condition_snd (split_residue_equiv e Q))
    have h_loc_20679 := ((joint_iff_marginals_and_independence (E := fun j o => (split_residue_equiv e Q (B o)).2 j)).1 hB0).1
    rw [dist_character_sum_le (fun o => (split_residue_equiv e Q (B o)).2) hB0
      (fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j))))
      (fun j => ⟨(J _).fix _ (h_loc_20679 j), (J _).mean _ (h_loc_20679 j)⟩)]
    have hle : ∑ j, isi_100 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2 ≤
        (sc.e * √(Fintype.card σ₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j, isi_100 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2
          ≤ ∑ _j : σ₀, sc.e ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (matrix_norm_nonneg _) (uniformization_error_le (J _) (hp0 j) (h_loc_20679 j)) 2
        _ = sc.e ^ 2 * Fintype.card σ₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (mul_nonneg sc.ramification_index_pos.le (Real.sqrt_nonneg _))).le
  have hz := house_zero_2 A hA
  have hz' := house_zero_2 A' hA'
  show dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y (fun o => A o α)) ⊞₂ y.Y _)
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y (fun o => A' o α)) ⊞₂ y.Y _) ≤ _
  rw [hsA, h_loc_22752]
  set Y := y.Y fun o => (split_residue_equiv e q (X o)).1
  set P₁ := prime_power_fiber_scaling_finset_sum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A o (e.symm (Sum.inl i)))
  set P₁' := prime_power_fiber_scaling_finset_sum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A' o (e.symm (Sum.inl i)))
  set P₀ := prime_power_fiber_scaling_finset_sum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A o (e.symm (Sum.inr j)))
  set h_loc_5920 := prime_power_fiber_scaling_finset_sum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A' o (e.symm (Sum.inr j)))
  have h_loc_21462 : dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) ≤ δ * √(Fintype.card σ₁) := exists_normalized_moment_derivative
  have exists_square_parameter_configuration : ∀ a b : w.A.M.F, dist ((a ⊞₂ b) ⊞₂ Y) (a ⊞₂ Y) ≤ dist b 0 := fun a b => by
    refine (ModularMeasures.dist_add_right_le _ _ _).trans ?_
    calc dist (a ⊞₂ b) a = dist (a ⊞₂ b) (a ⊞₂ 0) := by rw [box_zero_eq_top]
      _ ≤ dist b 0 := ModularMeasure_3.dist_add_right_le _ _ _
  have h_loc_16003 : dist ((P₁ ⊞₂ P₀) ⊞₂ Y) ((P₁' ⊞₂ h_loc_5920) ⊞₂ Y) ≤
      sc.e * √(Fintype.card σ₀) + δ * √(Fintype.card σ₁) + sc.e * √(Fintype.card σ₀) := by
    calc _ ≤ dist ((P₁ ⊞₂ P₀) ⊞₂ Y) (P₁ ⊞₂ Y) + dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) + dist (P₁' ⊞₂ Y) ((P₁' ⊞₂ h_loc_5920) ⊞₂ Y) :=
          dist_triangle4 _ _ _ _
      _ ≤ _ := by
        gcongr
        · exact (exists_square_parameter_configuration _ _).trans hz
        · rw [dist_comm]; exact (exists_square_parameter_configuration _ _).trans hz'
  refine h_loc_16003.trans ?_
  have hcard : Fintype.card σ = Fintype.card σ₁ + Fintype.card σ₀ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have h0 : √(Fintype.card σ₀ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0 : ℝ) ≤ _)])
  have h_loc_21736 : √(Fintype.card σ₁ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₀) : (0 : ℝ) ≤ _)])
  have he := sc.ramification_index_pos
  have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h_loc_21736 hδ, mul_le_mul_of_nonneg_left h0 he.le]

theorem modulus_family_log_bounds (e : σ ≃ σ₁ ⊕ σ₀) (y : Inv_100 w (∀ α, ZMod (q α))) {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)]
    (h_monic_37 : ∀ j, (q (e.symm (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_loc_16388 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U)
    (h_arg_11797 : ∀ j, w.InvariantPairApproximation sc (Q₀ j) (p (e.symm (Sum.inr j)))) (h : siegel_scale_bounds sc p y lo U δ) :
    siegel_scale_bounds sc (fun i => p (e.symm (Sum.inl i))) (restrict_left_family e y) lo U
      (δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁)) := by
  intro Q₁ _ hQ₁ h_arg_12326 J₁
  by_cases hc : Fintype.card σ₁ = 0
  · have : IsEmpty σ₁ := Fintype.card_eq_zero_iff.1 hc
    refine ⟨fun d => combine_residue_coordinates_bijective d, fun A X _ => ?_⟩
    have h_le_5470 : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => funext fun i => isEmptyElim i
    rw [h_le_5470, dist_self, hc]
    simp
  have hc0 : (0 : ℝ) < Fintype.card σ₁ := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hS : ∀ s, NeZero (Sum.elim Q₁ Q₀ s) := fun s => by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Q : σ → ℕ := fun α => Sum.elim Q₁ Q₀ (e α)
  have h_loc_2106 : ∀ α, NeZero (Q α) := fun α => hS (e α)
  let K : ∀ s, w.InvariantPairApproximation sc (Sum.elim Q₁ Q₀ s) (p (e.symm s)) := fun s =>
    Sum.rec (motive := fun s => w.InvariantPairApproximation sc (Sum.elim Q₁ Q₀ s) (p (e.symm s))) (fun i => J₁ i) (fun j => h_arg_11797 j) s
  let J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α) := fun α =>
    cast (congrArg (fun b => w.InvariantPairApproximation sc (Q α) b) (congrArg p (e.symm_apply_apply α))) (K (e α))
  have hJK : ∀ α, HEq (J α) (K (e α)) := fun α => cast_heq _ _
  have h_le_313 : ∀ s, (q (e.symm s) : ℝ) * sc.T ^ 10 ≤ ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) := by
    intro s; cases s with
    | inl i => exact hQ₁ i
    | inr j => exact h_monic_37 j
  have hsL : ∀ s, lo ≤ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ∧ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ≤ U := by
    intro s; cases s with
    | inl i => exact h_arg_12326 i
    | inr j => exact h_loc_16388 j
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have := h_le_313 (e α); rwa [e.symm_apply_apply] at this
  have hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := fun α => hsL (e α)
  have h_loc_16413 := h Q hQ hQl J
  have h2 := action_le_reindex h_loc_16413 (PrimeLocalAnalysis.uniform_fibers_of_equiv (split_residue_equiv e q).symm)
  have h3 := family_le_reindex h2 (split_residue_equiv e Q).symm
  have hfst : ∀ (pr : (∀ i, ZMod (Q (e.symm (Sum.inl i)))) × (∀ j, ZMod (Q (e.symm (Sum.inr j)))))
      (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))),
      ((split_residue_equiv e Q).symm.symm (combine_residue_families_1 ((split_residue_equiv e Q).symm pr) ((split_residue_equiv e q).symm d))).1 =
        combine_residue_families_1 pr.1 d.1 := by
    intro pr d
    funext i
    have h1 : (split_residue_equiv e Q).symm pr (e.symm (Sum.inl i)) = pr.1 i :=
      congrArg (fun z => z.1 i) ((split_residue_equiv e Q).apply_symm_apply pr)
    have h2 : (split_residue_equiv e q).symm d (e.symm (Sum.inl i)) = d.1 i :=
      congrArg (fun z => z.1 i) ((split_residue_equiv e q).apply_symm_apply d)
    show (split_residue_equiv e Q).symm pr (e.symm (Sum.inl i)) +
      (((split_residue_equiv e q).symm d (e.symm (Sum.inl i))).val : ZMod (Q (e.symm (Sum.inl i)))) = _
    rw [h1, h2]
    rfl
  have h4 := invariant_product_action (h_loc_16278 := fun (a : ∀ i, ZMod (Q (e.symm (Sum.inl i))))
    (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))) => combine_residue_families_1 a d.1)
    (fun d => combine_residue_coordinates_bijective d.1) hfst h3
  have h5 := le_push_of_le (h_loc_16278 := combine_residue_families_1) (fun _ _ => rfl) h4
  have hn : SquareCornerBounds (push (exi_108 (split_residue_equiv e Q).symm (FiniteIndexData.uniform_fibers_of_equiv (split_residue_equiv e Q).symm)
      (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
      (Inv_100.wei_100 fun i => (J (e.symm (Sum.inl i))).toEquivariantApproximation.toInv_100) 0 := by
    intro X₁ hX₁
    obtain ⟨V, hV, h_ne_5⟩ := exists_independent_subset_rank_bound (∀ j, ZMod (Q (e.symm (Sum.inr j)))) hX₁.1
    have hp : siegel_uniformization_1 (exi_114 X₁ V) :=
      siegel_uniformization_1.comp (uniform_pair_iff.2 ⟨hV, hX₁, h_ne_5⟩) (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.prodComm _ _))
    rw [push_family_apply_1 _ X₁ V hp]
    let A : characteristic_locus → ∀ α, ZMod (Q α) := fun o => (split_residue_equiv e Q).symm (X₁ o, V o)
    have hA : siegel_uniformization_1 A := siegel_uniformization_1.comp hp (PrimeLocalAnalysis.uniform_fibers_of_equiv (split_residue_equiv e Q).symm)
    have h_loc_13737 := ((joint_iff_marginals_and_independence (E := fun α o => A o α)).1 hA).1
    have hsplit := uniform_family_sum_split e A hA (fun α => (J α).Y (fun o => A o α))
      (fun α => ⟨(J α).fix _ (h_loc_13737 α), (J α).mean _ (h_loc_13737 α)⟩)
    have hA1 : ∀ i, (fun o => A o (e.symm (Sum.inl i))) = fun o => X₁ o i := fun i => funext fun o =>
      congrArg (fun z => z.1 i) ((split_residue_equiv e Q).apply_symm_apply (X₁ o, V o))
    have h_ne_zero_861 : ∀ j, (fun o => A o (e.symm (Sum.inr j))) = fun o => V o j := fun j => funext fun o =>
      congrArg (fun z => z.2 j) ((split_residue_equiv e Q).apply_symm_apply (X₁ o, V o))
    simp only [hA1, h_ne_zero_861] at hsplit
    have hY : (exi_108 (split_residue_equiv e Q).symm (FiniteIndexData.uniform_fibers_of_equiv (split_residue_equiv e Q).symm)
        (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (exi_114 X₁ V) =
        prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (J α).Y (fun o => A o α)) := rfl
    rw [hY, hsplit]
    set P₁ := prime_power_fiber_scaling_finset_sum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y fun o => X₁ o i with hP₁
    set P₀ := prime_power_fiber_scaling_finset_sum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y fun o => V o j with hP₀
    have h_loc_7798 : P₁ = (Inv_100.wei_100 fun i => (J (e.symm (Sum.inl i))).toEquivariantApproximation.toInv_100).Y X₁ := rfl
    have h_loc_6242 : P₀ = (Inv_100.wei_100 fun j => (J (e.symm (Sum.inr j))).toEquivariantApproximation.toInv_100).Y V := rfl
    have h_loc_10762 : bou_100 X₁ P₁ := h_loc_7798 ▸ (Inv_100.wei_100 fun i => (J (e.symm (Sum.inl i))).toEquivariantApproximation.toInv_100).fix X₁ hX₁
    have h_loc_11077 : bou_100 V P₀ := h_loc_6242 ▸ (Inv_100.wei_100 fun j => (J (e.symm (Sum.inr j))).toEquivariantApproximation.toInv_100).fix V hV
    have h_loc_11323 : P₀.mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_6242 ▸ (Inv_100.wei_100 fun j => (J (e.symm (Sum.inr j))).toEquivariantApproximation.toInv_100).mean V hV
    rw [binary_sum_comm, filtration_add_independent h_ne_5 (FiniteMeasureModels.random_variable_relation_refl X₁) (mem_polar_cone_of_action_eq_zero h_loc_11323) h_loc_11077 h_loc_10762,
      ModularMeasure_3.bounded_map_eq h_loc_10762, ← h_loc_7798, dist_self]
  have abv_100 := family_le_mono (action_bound_of_square_error h5 hn) (le_of_eq (by ring : δ * √(Fintype.card σ) + 2 * 0 = δ * √(Fintype.card σ)))
  have hfin : δ * √(Fintype.card σ) = δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁) * √(Fintype.card σ₁) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le), div_mul_cancel₀ _ hc0.ne']
  rw [← hfin]
  have hQe : (fun i => Q (e.symm (Sum.inl i))) = Q₁ := funext fun i => by
    show Sum.elim Q₁ Q₀ (e (e.symm (Sum.inl i))) = Q₁ i
    rw [e.apply_symm_apply]; rfl
  refine invariant_pair_modulus_congr (q₁ := fun i => q (e.symm (Sum.inl i))) hQe (fun i => J (e.symm (Sum.inl i))) J₁
    (fun i => ?_) (restrict_left_family e y) abv_100
  refine (hJK _).trans ?_
  exact congr_arg_heq K (e.apply_symm_apply (Sum.inl i))

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
