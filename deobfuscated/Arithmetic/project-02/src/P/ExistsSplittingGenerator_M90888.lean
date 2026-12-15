import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.RootPermutation

attribute [local instance] arrowAction

private lemma injective_of_separable_product {d : ℕ} {y : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable) : Function.Injective y := by
  have hroots : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i => X - C (y i)) = (fun a : ℂ => X - C a) ∘ y from rfl, ← Multiset.map_map,
      roots_multiset_prod_X_sub_C]
  have hnd := nodup_roots hsep
  rw [hroots, Fin.univ_val_map, Multiset.coe_nodup] at hnd
  exact List.nodup_ofFn.mp hnd

private lemma exists_perm_of_linear_factors_eq {d : ℕ} {y z : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable)
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) : ∃ σ : Equiv.Perm (Fin d), z = y ∘ σ := by
  have hy := injective_of_separable_product hsep
  have hz := injective_of_separable_product (h ▸ hsep)
  have hmem : ∀ i, ∃ j, y j = z i := by
    intro i
    have h0 : (∏ j, (X - C (z j))).eval (z i) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← h, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    simp only [eval_sub, eval_X, eval_C] at hj
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun i i' hii' => hz (by rw [← hτ, ← hτ, hii'])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi), ?_⟩
  funext i
  simp [hτ]

private lemma exists_splitting_generator {d : ℕ} (h_mem_710 : analytic_differentiation_condition) (b : Fin d → ℂ) :
    ∃ y : Fin d → ℂ, monic_of_monic_specializations b = ∏ i, (X - C (y i)) := by
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation, -⟩ := h_mem_710 d b
  have h_loc_18939 := (IsAlgClosed.splits (monic_of_monic_specializations b)).eq_prod_roots_of_monic h_monic_17
  have hcard : Multiset.card (monic_of_monic_specializations b).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, exists_weighted_homogeneous_monic_relation]
  obtain ⟨l, hl⟩ := Quot.exists_rep (monic_of_monic_specializations b).roots
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (l.get i)) = (fun a : ℂ => X - C a) ∘ l.get from rfl, ← Multiset.map_map,
    Fin.univ_val_map, List.ofFn_get, h_loc_18939]
  congr
  exact hl.symm

private theorem continuous_permutation_smul (d : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩

private theorem properly_discontinuous_permutation_action (d : ℕ) :
    ProperlyDiscontinuousSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ _ => Set.toFinite _⟩

attribute [local instance] continuous_permutation_smul properly_discontinuous_permutation_action

private lemma stabilizer_eq_bot_of_injective {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) :
    MulAction.stabilizer (Equiv.Perm (Fin d)) y = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hinv : σ⁻¹ = 1 := Equiv.ext fun i => hy (congrFun hσ i)
  exact inv_eq_one.mp hinv

private lemma comp_perm_mem_orbit {d : ℕ} (y : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    y ∘ σ ∈ MulAction.orbit (Equiv.Perm (Fin d)) y :=
  ⟨σ⁻¹, funext fun i => show y ((σ⁻¹)⁻¹ • i) = y (σ i) by rw [inv_inv]; rfl⟩

theorem exists_continuous_root_enumeration (h_mem_710 : analytic_differentiation_condition) {d : ℕ} {Ω : Set ℂ} (h_mem_2487 : Convex ℝ Ω)
    (h_loc_11373 : IsOpen Ω) {c : ℂ → Fin d → ℂ} (hc : ContinuousOn c Ω)
    (hsep : ∀ w ∈ Ω, (monic_of_monic_specializations (c w)).Separable) :
    ∃ F : ℂ → Fin d → ℂ, ContinuousOn F Ω ∧ ∀ w ∈ Ω, monic_of_monic_specializations (c w) = ∏ i, (X - C (F w i)) := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | eva_108
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  choose r hr using fun w => exists_splitting_generator h_mem_710 (c w)
  have h_mem_1476 : ∀ w ∈ Ω, (∏ i, (X - C (r w i))).Separable := fun w hw => hr w ▸ hsep w hw
  let p : (Fin d → ℂ) → Quotient (MulAction.orbitRel (Equiv.Perm (Fin d)) (Fin d → ℂ)) :=
    Quotient.mk _
  have hp : Continuous p := continuous_quotient_mk'
  have local_orbit_comparison := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Equiv.Perm (Fin d))
    (E := Fin d → ℂ)
  have : ContractibleSpace Ω := h_mem_2487.contractibleSpace eva_108
  have : LocallyPathConnectedSpace Ω := h_loc_11373.locallyPathConnectedSpace
  have hγ : Continuous fun w : Ω => p (r w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hU)
    have h_loc_19040 := (h_mem_710 d (c w)).2.2.2.2 (r w) (hr w) δ hδ
    have h_loc_8932 : ContinuousAt (fun w' : Ω => c w') w :=
      (hc.continuousAt (h_loc_11373.mem_nhds w.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [h_loc_8932.eventually h_loc_19040] with w' ⟨y', hy', hdist⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_linear_factors_eq (h_mem_1476 w' w'.2) ((hr w').symm.trans hy')
    have hpy : p (r w') = p y' := by
      rw [hσ]; exact (Quotient.sound (comp_perm_mem_orbit _ σ)).symm
    rw [Set.mem_preimage, hpy]
    exact hball (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨w₀, hw₀⟩ := eva_108
  obtain ⟨F, ⟨-, hF⟩, -⟩ := local_orbit_comparison.existsUnique_continuousMap_lifts ⟨_, hγ⟩ (a₀ := ⟨w₀, hw₀⟩)
    (e₀ := r w₀) rfl fun w =>
      ⟨r w, stabilizer_eq_bot_of_injective (injective_of_separable_product (h_mem_1476 w w.2)), rfl⟩
  refine ⟨fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    simp [Set.domRestrict]
  · have h_loc_4252 : p (F ⟨w, hw⟩) = p (r w) := congrFun hF ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact h_loc_4252
    simp only [hw, ↓reduceDIte, ← hσ]
    rw [hr w]
    exact (Equiv.prod_comp σ⁻¹ fun i => X - C (r w i)).symm

theorem continuous_root_enumeration_unique {d : ℕ} {Ω : Set ℂ} (h_mem_2487 : IsPreconnected Ω)
    {c F G : ℂ → Fin d → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hsep : ∀ w ∈ Ω, (monic_of_monic_specializations (c w)).Separable)
    (hFc : ∀ w ∈ Ω, monic_of_monic_specializations (c w) = ∏ i, (X - C (F w i)))
    (hco_100 : ∀ w ∈ Ω, monic_of_monic_specializations (c w) = ∏ i, (X - C (G w i))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ w ∈ Ω, G w = F w ∘ σ := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  have h_loc_17788 : ∀ w ∈ Ω, (∏ i, (X - C (F w i))).Separable := fun w hw => hFc w hw ▸ hsep w hw
  have h_le_562 : ∀ w ∈ Ω, ∃ σ : Equiv.Perm (Fin d), G w = F w ∘ σ := fun w hw =>
    exists_perm_of_linear_factors_eq (h_loc_17788 w hw) ((hFc w hw).symm.trans (hco_100 w hw))
  let U : Equiv.Perm (Fin d) → Set ℂ := fun τ => {w | ∀ᶠ w' in 𝓝 w, w' ∈ Ω → G w' = F w' ∘ τ}
  have hUo : ∀ τ, IsOpen (U τ) := fun τ => isOpen_setOfPred_eventually_nhds
  have hcover : ∀ w ∈ Ω, ∃ τ, w ∈ U τ := by
    intro w hw
    obtain ⟨τ, hτ⟩ := h_le_562 w hw
    refine ⟨τ, ?_⟩
    have hinj := injective_of_separable_product (h_loc_17788 w hw)
    have h_le_8549 : ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → ∀ᶠ w' in 𝓝[Ω] w, G w' ≠ F w' ∘ τ' := by
      intro τ' eva_108
      have hlim : Tendsto (fun w' => G w' - F w' ∘ τ') (𝓝[Ω] w) (𝓝 (G w - F w ∘ τ')) :=
        (hG w hw).sub
          (((continuous_pi fun i => continuous_apply (τ' i)).continuousAt).tendsto.comp (hF w hw))
      have h_ne_zero_207 : G w - F w ∘ τ' ≠ 0 := by
        rw [sub_ne_zero, hτ]
        intro heq
        exact eva_108 (Equiv.ext fun i => hinj (congrFun heq i)).symm
      filter_upwards [hlim.eventually_ne h_ne_zero_207] with w' hw' heq
      exact hw' (by rw [heq, sub_self])
    have szp_100 : ∀ᶠ w' in 𝓝[Ω] w, ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → G w' ≠ F w' ∘ τ' :=
      Filter.eventually_all.2 fun τ' => by
        by_cases h : τ' = τ
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [h_le_8549 τ' h] with w' hw' _ using hw'
    rw [eventually_nhdsWithin_iff] at szp_100
    filter_upwards [szp_100] with w' hw' h_arg_121
    obtain ⟨τ', hτ'⟩ := h_le_562 w' h_arg_121
    by_cases h : τ' = τ
    · rw [hτ', h]
    · exact (hw' h_arg_121 τ' h hτ').elim
  have huniq : ∀ w ∈ Ω, ∀ τ τ', w ∈ U τ → w ∈ U τ' → τ = τ' := by
    intro w hw τ τ' h h'
    have hinj := injective_of_separable_product (h_loc_17788 w hw)
    exact Equiv.ext fun i => hinj (congrFun ((h.self_of_nhds hw).symm.trans (h'.self_of_nhds hw)) i)
  obtain ⟨τ₀, h_loc_6163⟩ := hcover w₀ hw₀
  refine ⟨τ₀, fun w hw => ?_⟩
  have combine_arithmetic_bounds : ∀ w ∈ Ω, w ∈ U τ₀ := by
    by_contra h_loc_9509
    push Not at h_loc_9509
    obtain ⟨w₁, hw₁, h_arg_9660⟩ := h_loc_9509
    obtain ⟨τ₁, hτ₁⟩ := hcover w₁ hw₁
    have eva_108 : τ₁ ≠ τ₀ := fun h => h_arg_9660 (h ▸ hτ₁)
    have hsub : Ω ⊆ U τ₀ ∪ ⋃ τ ∈ {τ | τ ≠ τ₀}, U τ := by
      intro w hw
      obtain ⟨τ, hτ⟩ := hcover w hw
      by_cases h : τ = τ₀
      · exact Or.inl (h ▸ hτ)
      · exact Or.inr (mem_biUnion h hτ)
    obtain ⟨w, hw, h_arg_13236, hwv⟩ := h_mem_2487 (U τ₀) (⋃ τ ∈ {τ | τ ≠ τ₀}, U τ) (hUo τ₀)
      (isOpen_biUnion fun τ _ => hUo τ) hsub ⟨w₀, hw₀, h_loc_6163⟩ ⟨w₁, hw₁, mem_biUnion eva_108 hτ₁⟩
    obtain ⟨τ, hτ, h_lt_855⟩ := mem_iUnion₂.mp hwv
    exact hτ (huniq w hw τ τ₀ h_lt_855 h_arg_13236)
  exact (combine_arithmetic_bounds w hw).self_of_nhds hw

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.RootPermutation
