module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.CombineResidueCoordinatesBijective_M84438
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

section Flat

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : Set X}

theorem foldr_add_mem (hK : AdditivePairingCone K) {l : List X} (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons a l ih =>
    exact hK.box _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldr_add_eq_of_perm (hK : AdditivePairingCone K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    simp only [List.foldr_cons]
    have hf : l.foldr (· ⊞₂ ·) 0 ∈ K := foldr_add_mem hK fun x hx => hl x (by simp [hx])
    rw [← hK.indep_pair_reassoc (hl b (by simp)) (hl a (by simp)) hf, ← hK.indep_pair_reassoc (hl a (by simp)) (hl b (by simp)) hf,
      binary_sum_comm a b]
  | trans e₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

theorem foldr_add_append (hK : AdditivePairingCone K) {l l' : List X} (hl : ∀ x ∈ l, x ∈ K)
    (hl' : ∀ x ∈ l', x ∈ K) :
    (l ++ l').foldr (· ⊞₂ ·) 0 = l.foldr (· ⊞₂ ·) 0 ⊞₂ l'.foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx]), hK.indep_pair_reassoc (hl a (by simp))
      (foldr_add_mem hK fun x hx => hl x (by simp [hx])) (foldr_add_mem hK hl')]

theorem finset_sum_sum_type {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] (hK : AdditivePairingCone K)
    (d : σ' ⊕ σ'' ≃ σ) {u : σ → X} (hu : ∀ α, u α ∈ K) :
    prime_power_fiber_scaling_finset_sum Finset.univ u =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun a => u (d (Sum.inl a))) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun b => u (d (Sum.inr b))) := by
  unfold prime_power_fiber_scaling_finset_sum
  have e₁ : (Finset.univ : Finset σ').toList.map (fun a => u (d (Sum.inl a))) =
      ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).map u := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (Finset.univ : Finset σ'').toList.map (fun b => u (d (Sum.inr b))) =
      ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).map u := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂, ← foldr_add_append hK (by simp [hu]) (by simp [hu]), ← List.map_append]
  refine foldr_add_eq_of_perm hK (List.Perm.map u ?_) (by simp [hu])
  have hn₁ : ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inl_injective)
  have hn₂ : ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inr_injective)
  have hn : (((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))) ++
      (Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup := by
    refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn]
  intro α
  simp only [Finset.mem_toList, Finset.mem_univ, true_iff, List.mem_append, List.mem_map]
  rcases hα : d.symm α with a | b
  · exact Or.inl ⟨a, by simp, by rw [← hα]; simp⟩
  · exact Or.inr ⟨b, by simp, by rw [← hα]; simp⟩

end Flat

variable {w : com_125.FlatUltrafilterModel}

theorem bounded_filtration_map_eq_self {Γ : Type} {Z : characteristic_locus → Γ} {u : w.A.M.F} (hu : PrimeLocalAnalysis.bou_100 Z u) : filtration_level_condition_bounded_filtration_map Z u = u := by
  unfold filtration_level_condition_bounded_filtration_map
  exact Had_100.pro_108 (BoxCone.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2) hu

section Drop

variable {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ'']
  [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem box_of_sum_equiv_inl (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (a : σ') : box_of_sum_equiv d V (d (Sum.inl a)) = V.1 a := by
  simp [box_of_sum_equiv]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem box_of_sum_equiv_inr (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (b : σ'') : box_of_sum_equiv d V (d (Sum.inr b)) = V.2 b := by
  simp [box_of_sum_equiv]

theorem weighted_product_sum_inl_apply (F : ∀ α, Inv_100 w (ZMod (q α))) (X : characteristic_locus → Box fun a : σ' => q (d (Sum.inl a)))
    (hX : siegel_uniformization_1 X) : (reindexed_siegel_family d (Inv_100.wei_100 F)).Y X = (Inv_100.wei_100 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU, hUX⟩ := exists_independent_subset_rank_bound (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  have hV : siegel_uniformization_1 fun o => box_of_sum_equiv d (exi_114 X U o) := uniformization_comp_1 (padic_condition_box_sum d) _ h_le_5808
  have int_109 := joint_iff_marginals_and_independence (E := fun α o => box_of_sum_equiv d (exi_114 X U o) α) |>.1 hV
  have h_loc_6434 : ∀ α, mem_polar_cone_1 ((F α).Y fun o => box_of_sum_equiv d (exi_114 X U o) α) ∧
      PrimeLocalAnalysis.bou_100 (fun o => box_of_sum_equiv d (exi_114 X U o) α) ((F α).Y fun o => box_of_sum_equiv d (exi_114 X U o) α) :=
    fun α => ⟨mem_polar_cone_of_action_eq_zero ((F α).mean _ (int_109.1 α)), (F α).fix _ (int_109.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_pairing_cone_subset_polar int_109.2 h_loc_6434
  have h_le_267 : (fun a => (F (d (Sum.inl a))).Y fun o => box_of_sum_equiv d (exi_114 X U o) (d (Sum.inl a))) =
      fun a => (F (d (Sum.inl a))).Y fun o => X o a := by
    funext a
    congr 1
    funext o
    exact box_of_sum_equiv_inl d _ a
  have h_loc_14014 : (fun b => (F (d (Sum.inr b))).Y fun o => box_of_sum_equiv d (exi_114 X U o) (d (Sum.inr b))) =
      fun b => (F (d (Sum.inr b))).Y fun o => U o b := by
    funext b
    congr 1
    funext o
    exact box_of_sum_equiv_inr d _ b
  have hfix : PrimeLocalAnalysis.bou_100 X ((Inv_100.wei_100 fun a => F (d (Sum.inl a))).Y X) :=
    (Inv_100.wei_100 fun a => F (d (Sum.inl a))).fix X hX
  have h_loc_4656 : PrimeLocalAnalysis.bou_100 U ((Inv_100.wei_100 fun b => F (d (Sum.inr b))).Y U) :=
    (Inv_100.wei_100 fun b => F (d (Sum.inr b))).fix U hU
  have h_loc_17169 : mem_polar_cone_1 ((Inv_100.wei_100 fun b => F (d (Sum.inr b))).Y U) :=
    mem_polar_cone_of_action_eq_zero ((Inv_100.wei_100 fun b => F (d (Sum.inr b))).mean U hU)
  rw [reindexed_siegel_family, push_family_apply_1 _ X U h_le_5808]
  change filtration_level_condition_bounded_filtration_map X (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => box_of_sum_equiv d (exi_114 X U o) α) = _
  rw [finset_sum_sum_type hK d hxK, h_le_267, h_loc_14014, binary_sum_comm]
  change filtration_level_condition_bounded_filtration_map X ((Inv_100.wei_100 fun b => F (d (Sum.inr b))).Y U ⊞₂ (Inv_100.wei_100 fun a => F (d (Sum.inl a))).Y X) = _
  rw [filtration_add_independent hUX (fun _ _ e => e) h_loc_17169 h_loc_4656 hfix, bounded_filtration_map_eq_self hfix]

theorem matrix_map_congr {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f g : Γ' → Γ} (hfg : f = g)
    (hf : PrimeLocalAnalysis.padic_coefficient_condition f) (hg : PrimeLocalAnalysis.padic_coefficient_condition g) (y : Inv_100 w Γ) : exi_108 f hf y = exi_108 g hg y := by
  subst hfg
  rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem box_of_sum_equiv_apply : (box_of_sum_equiv d (q := q)) = fun V => (prime_power_residue_family_condition.split_residue_equiv d.symm q).symm V := by
  funext V α
  obtain ⟨s, rfl⟩ := d.surjective α
  rcases s with a | b
  · rw [box_of_sum_equiv_inl]
    show V.1 a = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inl a))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [box_of_sum_equiv_inr]
    show V.2 b = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inr b))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

theorem reindex_eq_inverse_action (y : Inv_100 w (Box q)) : reindexed_siegel_family d y = prime_power_residue_family_condition.restrict_left_family d.symm y := by
  unfold reindexed_siegel_family prime_power_residue_family_condition.restrict_left_family
  congr 1
  exact matrix_map_congr (box_of_sum_equiv_apply d) _ _ _

end Drop

theorem scale_bounds_weaken {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {y : Inv_100 w (∀ α, ZMod (q α))} {lo U U' δ δ' : ℝ} (hy : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U δ)
    (hU : U' ≤ U) (hδ : δ ≤ δ') : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U' δ' := by
  intro Q _ hQ hQl J
  obtain ⟨hb, hd⟩ := hy Q hQ (fun α => ⟨(hQl α).1, (hQl α).2.trans hU⟩) J
  exact ⟨hb, fun A X h_le_5470 => (hd A X h_le_5470).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

theorem exists_modulus_log_interval {q : ℕ} (hq : 1 ≤ q) {T lo U : ℝ} (hT : 100 ≤ T)
    (h_mem_2319 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h_loc_7910 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ pol_110
  have ha : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set M := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM1 : 1 ≤ M := ha.trans (le_max_left _ _)
  have h_loc_2104 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_le_1633 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    linarith
  have h_lt_421 : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast h_lt_421, (le_max_left _ _).trans h_loc_2104, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos lo) ((le_max_right _ _).trans h_loc_2104)
  · have h_loc_3903 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have h_le_5037 : 0 ≤ Real.log T := Real.log_nonneg pol_110
    have h_le_2254 : Real.log M ≤ max (Real.log q + 10 * Real.log T) lo := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp lo) with hle | hle
      · rw [hM, max_eq_right hle, Real.log_exp]
        exact le_max_right _ _
      · rw [hM, max_eq_left hle, Real.log_mul (by linarith : (0 : ℝ) < q).ne'
          (pow_pos (by linarith : (0 : ℝ) < T) 10).ne', Real.log_pow]
        push_cast
        exact le_max_left _ _
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log h_lt_421 h_le_1633
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ U := by
        rcases le_total (Real.log q + 10 * Real.log T) lo with hle | hle
        · rw [max_eq_right hle] at h_le_2254
          linarith
        · rw [max_eq_left hle] at h_le_2254
          linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
