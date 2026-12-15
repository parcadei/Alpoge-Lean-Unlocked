module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
import P.SiegelUniformizationFstOfProd_M67785
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.DistLeOfObservableFamilyClose_M80661
import P.PairingSingletonEqIntegral_M94734
import P.MatrixBoundsOfEntrywiseApprox_M59184
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsColumnChoiceForDetProduct_M70893
import P.FinsetSumMem_M44888

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

section Lemmas

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ']
  [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_uniform_box_extension {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : characteristic_locus → Box fun a : σ' => q (d (Sum.inl a))} (hX : siegel_uniformization_1 X) :
    ∃ U : characteristic_locus → Box (fun b : σ'' => q (d (Sum.inr b))), siegel_uniformization_1 (exi_114 X U) := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  obtain ⟨U, hU, hind⟩ := exists_independent_subset_rank_bound (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  exact ⟨U, uniform_pair_iff.2 ⟨hX, hU, hind.symm⟩⟩

private theorem square_corner_bounds_reindex_1 {q : σ → ℕ} [∀ α, NeZero (q α)] {y y' : Inv_100 w (Box q)} {e : ℝ}
    (h : SquareCornerBounds y y' e) : SquareCornerBounds (reindexed_siegel_family d y) (reindexed_siegel_family d y') e := by
  intro X hX
  obtain ⟨U, hU⟩ := exists_uniform_box_extension d hX
  have hV : siegel_uniformization_1 fun o => box_of_sum_equiv d (exi_114 X U o) := uniformization_comp_1 (padic_condition_box_sum d) _ hU
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  show dist ((push _).Y X) ((push _).Y X) ≤ e
  rw [push_family_apply_1 _ X U hU, push_family_apply_1 _ X U hU]
  exact (SiegelGeneratorStep.dist_filtration_map_le_2 _ _ _).trans (h _ hV)

private theorem weighted_product_sum_inl_apply {q : σ → ℕ} [∀ α, NeZero (q α)] (F : ∀ α, Inv_100 w (ZMod (q α)))
    (X : characteristic_locus → Box fun a : σ' => q (d (Sum.inl a))) (hX : siegel_uniformization_1 X) :
    (reindexed_siegel_family d (Inv_100.wei_100 F)).Y X = (Inv_100.wei_100 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU⟩ := exists_uniform_box_extension d hX
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have h_le_5808 := uniform_pair_iff.1 hU
  set V : characteristic_locus → Box q := fun o => box_of_sum_equiv d (exi_114 X U o) with h_arg_13208
  have hV : siegel_uniformization_1 V := uniformization_comp_1 (padic_condition_box_sum d) _ hU
  obtain ⟨int_109, h_loc_10636⟩ := joint_iff_marginals_and_independence.1 (show siegel_uniformization_1 fun ω α => V ω α from hV)
  have h_le_8713 : ∀ a, (fun o => V o (d (Sum.inl a))) = fun o => X o a := by
    intro a; funext o; simp [h_arg_13208, box_of_sum_equiv, exi_114]
  have h_ne_zero_817 : ∀ b, (fun o => V o (d (Sum.inr b))) = fun o => U o b := by
    intro b; funext o; simp [h_arg_13208, box_of_sum_equiv, exi_114]
  set x : σ → w.A.M.F := fun α => (F α).Y fun o => V o α with h_arg_1444
  have h_loc_6434 : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (fun o => V o α) (x α) := fun α =>
    ⟨mem_polar_cone_of_eq_zero w.A.prod ((F α).mean _ (int_109 α)), (F α).fix _ (int_109 α)⟩
  obtain ⟨K, hK, hxK, hKN⟩ := exists_pairing_cone_subset_polar h_loc_10636 h_loc_6434
  let eK : σ' ↪ σ := ⟨fun a => d (Sum.inl a), fun a b h => Sum.inl_injective (d.injective h)⟩
  let lie_derivation_defects : σ'' ↪ σ := ⟨fun b => d (Sum.inr b), fun a b h => Sum.inr_injective (d.injective h)⟩
  have huniv : (Finset.univ : Finset σ) = Finset.univ.map eK ∪ Finset.univ.map lie_derivation_defects := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Finset.univ.map eK) (Finset.univ.map lie_derivation_defects) := by
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact Sum.inr_ne_inl (d.injective hb)
  have hsplit : prime_power_fiber_scaling_finset_sum Finset.univ x =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun a => x (d (Sum.inl a))) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun b => x (d (Sum.inr b))) := by
    rw [huniv, finset_sum_character_union hK hdisj (fun i _ => hxK i), finset_sum_character_map hK eK _ (fun i _ => hxK i),
      finset_sum_character_map hK lie_derivation_defects _ (fun i _ => hxK i)]
    rfl
  have hA : ∀ a, x (d (Sum.inl a)) = (F (d (Sum.inl a))).Y fun o => X o a := by
    intro a; simp only [h_arg_1444]; rw [h_le_8713 a]
  have hB : ∀ b, x (d (Sum.inr b)) = (F (d (Sum.inr b))).Y fun o => U o b := by
    intro b; simp only [h_arg_1444]; rw [h_ne_zero_817 b]
  have h_loc_6994 : bou_100 X (prime_power_fiber_scaling_finset_sum Finset.univ fun a => x (d (Sum.inl a))) := by
    refine (box_cone_and_is_closed_of_bounded_parameters X).1.prime_power_fiber_scaling_finset_sum fun a _ => ?_
    have hu : siegel_uniformization_1 fun o => X o a := by have := int_109 (d (Sum.inl a)); rwa [h_le_8713 a] at this
    rw [hA a]
    exact bou_100.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have h_loc_15325 : bou_100 U (prime_power_fiber_scaling_finset_sum Finset.univ fun b => x (d (Sum.inr b))) := by
    refine (box_cone_and_is_closed_of_bounded_parameters U).1.prime_power_fiber_scaling_finset_sum fun b _ => ?_
    have hu : siegel_uniformization_1 fun o => U o b := by have := int_109 (d (Sum.inr b)); rwa [h_ne_zero_817 b] at this
    rw [hB b]
    exact bou_100.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hNB : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum Finset.univ fun b => x (d (Sum.inr b))) :=
    hKN _ (finset_sum_mem hK _ fun b _ => hxK _)
  have h_loc_12400 : (reindexed_siegel_family d (Inv_100.wei_100 F)).Y X = filtration_level_condition_bounded_filtration_map X (prime_power_fiber_scaling_finset_sum Finset.univ x) := by
    show (push _).Y X = _
    rw [push_family_apply_1 _ X U hU]
    rfl
  rw [h_loc_12400, hsplit, binary_sum_comm, filtration_add_independent h_le_5808.2.2.symm (fun ω ω' he => he) hNB h_loc_15325 h_loc_6994,
    ModularMeasure_3.bounded_map_eq h_loc_6994]
  show _ = prime_power_fiber_scaling_finset_sum Finset.univ _
  exact finset_sum_character_congr_1 fun a _ => hA a

private theorem weighted_product_sum_reindex {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] (F : ∀ α, Inv_100 w (ZMod (Q α)))
    {y : Inv_100 w (Box q)} {δ : ℝ} (h : Le combine_residue_families_1 (Inv_100.wei_100 F) y δ) :
    Le combine_residue_families_1 (Inv_100.wei_100 fun a => F (d (Sum.inl a))) (reindexed_siegel_family d y) δ := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have : Nonempty (Box fun b : σ'' => Q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  let complex_auxiliary_function_1 : (Box fun a : σ' => Q (d (Sum.inl a))) × (Box fun b : σ'' => Q (d (Sum.inr b))) ≃ Box Q :=
    { toFun := box_of_sum_equiv d
      invFun := fun V => (fun a => V (d (Sum.inl a)), fun b => V (d (Sum.inr b)))
      left_inv := fun p => by
        ext a
        · simp [box_of_sum_equiv]
        · simp [box_of_sum_equiv]
      right_inv := fun V => by
        funext α
        obtain ⟨i, rfl⟩ := d.surjective α
        rcases i with a | b <;> simp [box_of_sum_equiv] }
  have h1 := action_le_reindex h (padic_condition_box_sum d (q := q))
  have h2 := family_le_reindex h1 complex_auxiliary_function_1
  have hb : ∀ r : Box fun a : σ' => q (d (Sum.inl a)),
      Function.Bijective fun a : Box (fun a : σ' => Q (d (Sum.inl a))) => combine_residue_families_1 a r := by
    intro r
    refine ⟨fun a b hab => ?_, fun c => ⟨fun α => c α - ((r α).val : ZMod _), ?_⟩⟩
    · funext α
      have := congrFun hab α
      simpa [combine_residue_families_1] using this
    · funext α
      simp [combine_residue_families_1]
  have h3 := uniform_action_fst (h_loc_16278 := combine_residue_families_1) hb (fun p r => by
    funext a
    simp [complex_auxiliary_function_1, box_of_sum_equiv, combine_residue_families_1]) h2
  have hn : SquareCornerBounds (push (exi_108 complex_auxiliary_function_1 (FiniteIndexData.uniform_fibers_of_equiv complex_auxiliary_function_1) (Inv_100.wei_100 F))) (Inv_100.wei_100 fun a => F (d (Sum.inl a))) 0 := by
    intro X hX
    rw [show (push (exi_108 complex_auxiliary_function_1 (FiniteIndexData.uniform_fibers_of_equiv complex_auxiliary_function_1) (Inv_100.wei_100 F))).Y X = (reindexed_siegel_family d (Inv_100.wei_100 F)).Y X from rfl,
      weighted_product_sum_inl_apply d F X hX, dist_self]
  have h4 := action_bound_of_square_error h3 hn
  rw [mul_zero, add_zero] at h4
  exact h4

private theorem pair_approximation_sum {sc : RationalUltrascale} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {y : Inv_100 w (Box q)} {δ : ℝ} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    (h_loc_12285 : ∀ b, Nonempty (w.InvariantPairApproximation sc (Q (d (Sum.inr b))) (p (d (Sum.inr b)))))
    (hA : ∀ J : ∀ α, w.InvariantPairApproximation sc (Q α) (p α), Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) y δ)
    (differential_regularity : σ' → ℕ) [∀ a, NeZero (differential_regularity a)] (hQ : ∀ a, Q (d (Sum.inl a)) = differential_regularity a)
    (J' : ∀ a, w.InvariantPairApproximation sc (differential_regularity a) (p (d (Sum.inl a)))) :
    Le combine_residue_families_1 (Inv_100.wei_100 fun a => (J' a).toEquivariantApproximation.toInv_100) (reindexed_siegel_family d y) δ := by
  obtain rfl : (fun a => Q (d (Sum.inl a))) = differential_regularity := funext hQ
  let G : ∀ i : σ' ⊕ σ'', w.InvariantPairApproximation sc (Q (d i)) (p (d i)) := fun i => match i with
    | Sum.inl a => J' a
    | Sum.inr b => Classical.choice (h_loc_12285 b)
  let J := Equiv.piCongrLeft (fun α => w.InvariantPairApproximation sc (Q α) (p α)) d G
  have blo_104 : ∀ a, J (d (Sum.inl a)) = J' a := fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h := weighted_product_sum_reindex d (fun α => (J α).toEquivariantApproximation.toInv_100) (hA J)
  simp only [blo_104] at h
  exact h

private theorem exists_log_scale {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : ℕ} (hq : 0 < q) {lo U : ℝ}
    (h_mem_2319 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le adj_101]
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by norm_num : (3 : ℝ) ≤ 10) (h3.trans hT))
  have hlq : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have haq : (q : ℝ) * T ^ 10 = Real.exp (Real.log q + 10 * Real.log T) := by
    rw [Real.exp_add, Real.exp_log tan_101, show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log adj_101]
  have intertwine_transformed_operator : (2 : ℝ) ≤ Real.exp (20 * Real.log T) := by
    have := Real.add_one_le_exp (20 * Real.log T)
    linarith
  have h_loc_21604 : (2 : ℝ) ≤ Real.exp (30 * Real.log T) := by
    have := Real.add_one_le_exp (30 * Real.log T)
    linarith
  set M : ℝ := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have first_period_eq : 0 < M := lt_of_lt_of_le (Real.exp_pos lo) (le_max_right _ _)
  have harnack_imaginary_part : (q : ℝ) * T ^ 10 + 1 ≤ Real.exp U := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * T ^ 10 := by
      have : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num) (by norm_num)).trans hT))
      nlinarith
    have h2 : (q : ℝ) * T ^ 10 * Real.exp (20 * Real.log T) ≤ Real.exp U := by
      rw [haq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hb1 : Real.exp lo + 1 ≤ Real.exp U := by
    have h1 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (U - 30 * Real.log T) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (U - 30 * Real.log T) * Real.exp (30 * Real.log T) = Real.exp U := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hM1 : M + 1 ≤ Real.exp U := by
    rcases max_cases ((q : ℝ) * T ^ 10) (Real.exp lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hM, h] <;> assumption
  refine ⟨⌈M⌉₊, Nat.ceil_pos.2 first_period_eq, (le_max_left _ _).trans (Nat.le_ceil M), ?_, ?_⟩
  · have hc : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil M)
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos lo) hc)]
    exact hc
  · have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.2 first_period_eq
    rw [Real.log_le_iff_le_exp hc0]
    exact (Nat.ceil_lt_add_one first_period_eq.le).le.trans hM1

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
private theorem modular_scale_estimate_1 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)] {lo U : ℝ}
    (h_mem_2319 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) (differential_regularity : σ' → ℕ)
    (h_ne_zero_718 : ∀ a, 0 < differential_regularity a)
    (h_ne_zero_467 : ∀ a, (q (d (Sum.inl a)) : ℝ) * T ^ 10 ≤ differential_regularity a ∧ lo ≤ Real.log (differential_regularity a) ∧ Real.log (differential_regularity a) ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, 0 < Q α) ∧ (∀ a, Q (d (Sum.inl a)) = differential_regularity a) ∧
      ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := by
  choose indexed_series_transform h_loc_7783 using fun b : σ'' =>
    exists_log_scale hT (Nat.pos_of_neZero (q (d (Sum.inr b)))) (h_mem_2319 (d (Sum.inr b))) hlo
  refine ⟨fun α => Sum.elim differential_regularity indexed_series_transform (d.symm α), fun α => ?_, fun a => by simp, fun α => ?_⟩
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using h_ne_zero_718 a
    · simpa using (h_loc_7783 b).1
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using h_ne_zero_467 a
    · simpa using (h_loc_7783 b).2

private theorem mul_sqrt_le_rescaled {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (x : ℝ) :
    x * Real.sqrt a ≤ (x * Real.sqrt (a / b) + e) * Real.sqrt b := by
  have qua_113 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div' a hb.le, div_mul_cancel₀ _ qua_113.ne']
  have : (x * Real.sqrt (a / b) + e) * Real.sqrt b = x * Real.sqrt a + e * Real.sqrt b := by
    rw [add_mul, mul_assoc, h]
  rw [this]
  have : 0 ≤ e * Real.sqrt b := mul_nonneg he qua_113.le
  linarith

end Lemmas

theorem box_reindex_scale_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ hle_112 : ℝ}
    {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 < Fintype.card σ' →
    ∀ s : RationalBoxApproximation w sc h η P q D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (fun a => P (d (Sum.inl a))) (fun a => q (d (Sum.inl a))) (D + S₁ ^ 6 * Real.log S)
          (R + hle_112) (o + 2 * hle_112) (ε * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc),
        s'.y = reindexed_siegel_family d s.y ∧ ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η fun a => P (d (Sum.inl a))) s'.y lo (U - 10 * Real.log sc.T)
            (δ * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ hle_112 σ' σ'' _ _ _ _ d hT _ hSup h_loc_852 _ _ _ _ hr hR _
    hD h_mem_2319 prime_lower_bound _ _ hσ' s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by simpa using prime_lower_bound
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 0 ≤ Real.log sc.T :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have ho : 0 ≤ o₁ sc := Real.rpow_nonneg adj_101.le _
  have h_loc_20929 : (0 : ℝ) < Fintype.card σ' := by exact_mod_cast hσ'
  have h_loc_23419 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hr.power_lower_bound
  have hS : (0 : ℝ) ≤ S := le_trans (by norm_num) hr.bound_refl
  refine ⟨⟨fun a => s.ζ (d (Sum.inl a)), fun a => s.good (d (Sum.inl a)), reindexed_siegel_family d s.y, ?_, ?_⟩, rfl, ?_⟩
  · have hR' : R ≤ S₁ := by linarith
    have hD' : D ≤ S / 10 ^ 9 :=
      hD.trans (div_le_div_of_nonneg_left hS (by norm_num) (by norm_num))
    exact cartier_image_push hr hR' hD' (cartier_image_reindex _ s.rat)
  · intro X hX
    have h1 := square_corner_bounds_reindex_1 d s.mab_100 X hX
    rw [weighted_product_sum_inl_apply d (fun α => (s.ζ α).toInv_100) X hX] at h1
    exact h1.trans (mul_sqrt_le_rescaled h_loc_23419 h_loc_20929 ho ε)
  · intro δ hA Q' _ hQ' exh_100 J'
    obtain ⟨Q, h_ne_zero_368, h_ne_zero_467, hQ⟩ := modular_scale_estimate_1 d hT.1 h_mem_2319 hlo Q' (fun a => Nat.pos_of_neZero (Q' a))
      (fun a => ⟨hQ' a, (exh_100 a).1, (exh_100 a).2.trans (by linarith)⟩)
    have : ∀ α, NeZero (Q α) := fun α => ⟨(h_ne_zero_368 α).ne'⟩
    have h_loc_12285 : ∀ b, Nonempty (w.InvariantPairApproximation sc (Q (d (Sum.inr b))) (root_window_weight h η P (d (Sum.inr b)))) := fun b =>
      (hSup _ (h_loc_852 (d (Sum.inr b)))).1 _ (hQ _).2.1 ((hQ _).2.2.trans (by linarith))
    have hA' : ∀ J : ∀ α, w.InvariantPairApproximation sc (Q α) (root_window_weight h η P α),
        Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) s.y (δ * Real.sqrt (Fintype.card σ)) :=
      fun J => hA Q (fun α => (hQ α).1) (fun α => (hQ α).2) J
    exact family_le_mono (pair_approximation_sum d Q h_loc_12285 hA' Q' h_ne_zero_467 J') (mul_sqrt_le_rescaled h_loc_23419 h_loc_20929 ho δ)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
