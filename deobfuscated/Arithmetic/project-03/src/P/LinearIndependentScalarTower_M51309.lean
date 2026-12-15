module
public import P.LangSilvermanConstantNeBotOfRegular_M95310
public import P.AlgebraMapMemAdjoin_M84555
public import P.ExistsAnalyticInverseAdd_M04009
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open NumberField IsDedekindDomain Neron_1
open scoped TensorProduct

namespace lang_silverman_constant_ne_bot_of_regular

theorem ereal_coe_finset_sum_3 {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem tsum_to_ennreal_ne_top {ι : Type*} (f : ι → EReal) (b : ι → ℝ) (hle : ∀ i, f i ≤ b i)
    (hfin : {i | 0 < b i}.Finite) : ∑' i, (f i).toENNReal ≠ ⊤ := by
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_lt] at hi
    exact EReal.toENNReal_of_nonpos ((hle i).trans (EReal.coe_nonpos.2 hi))]
  exact ENNReal.sum_ne_top.2 fun i _ =>
    EReal.toENNReal_ne_top_iff.2 (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle i))

theorem lang_silverman_constant_ne_bot {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) (hreg : m.Regular_1) (b : HeightOneSpectrum (𝓞 L) → ℝ)
    (hle : ∀ w, m.local_height_contribution w ≤ b w) (hfin : {w | 0 < b w}.Finite) : m.lang_silverman_constant ≠ ⊥ := by
  have hP := tsum_to_ennreal_ne_top m.local_height_contribution b hle hfin
  have h_loc_1904 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s) =
      ((1 / 2 * Real.log (m.archimedean_contribution s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold AffineFunctionFieldModel.lang_silverman_constant AffineFunctionFieldModel.height_threshold_1
  rw [Finset.sum_congr rfl fun s _ => h_loc_1904 s, ← ereal_coe_finset_sum_3, Ne, EReal.neg_eq_bot_iff]
  refine (EReal.add_lt_top ?_ (EReal.coe_ne_top _)).ne
  have hN : -((∑' w, (-m.local_height_contribution w).toENNReal : ENNReal) : EReal) ≤ 0 := by
    rw [EReal.neg_le, neg_zero]
    exact EReal.coe_ennreal_nonneg _
  refine ne_top_of_le_ne_top (fun h => hP (EReal.coe_ennreal_eq_top_iff.1 h)) ?_
  rw [sub_eq_add_neg]
  exact add_le_of_nonpos_right hN

theorem place_above_unique {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {w₁ w₂ : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (h₁ : IsAbovePlace_1 w₁ w')
    (h₂ : IsAbovePlace_1 w₂ w') : w₁ = w₂ := by
  apply HeightOneSpectrum.ext
  ext r
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L), ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
    ← h₁, ← h₂]

theorem finite_positive_log_places {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (W : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L')) (hW : ∀ w, IsAbovePlace_1 w (W w)) {c : L'}
    (hc : c ≠ 0) : {w | 0 < normalizedLogAbs_1 w (W w) c}.Finite := by
  have hinj : Set.InjOn W (W ⁻¹' (HeightOneSpectrum.Support (𝓞 L') c ∪ HeightOneSpectrum.Support (𝓞 L') c⁻¹)) :=
    fun w₁ _ w₂ _ h => place_above_unique (hW w₁) (by rw [h]; exact hW w₂)
  refine (((HeightOneSpectrum.Support.finite (𝓞 L') c).union
    (HeightOneSpectrum.Support.finite (𝓞 L') c⁻¹)).preimage hinj).subset ?_
  intro w hw
  by_contra hno
  simp only [Set.mem_preimage, Set.mem_union, HeightOneSpectrum.Support, Set.mem_setOf_eq, not_or,
    not_lt] at hno
  obtain ⟨h₁, h₂⟩ := hno
  rw [map_inv₀] at h₂
  have h0 : (W w).valuation L' c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have h1 : (W w).valuation L' c = 1 := le_antisymm h₁ ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h₂)
  have : normalizedLogAbs_1 w (W w) c = 0 := by simp [normalizedLogAbs_1, placeOrder_1, h1]
  exact lt_irrefl (0 : ℝ) (this ▸ hw)

theorem exists_integral_linear_decomposition {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ} (O : ValuationSubring K')
    {n : ℕ} (A : Fin n → K') (f : Fin n → Fin g → K') (hA : ∀ j, A j ∈ O) (hf : ∀ j i, f j i ∈ O) :
    ∃ (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
      ∑ j, A j • exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) =
        ∑ j, a j • exteriorPower.ιMulti K' g
          (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i)) := by
  classical
  refine ⟨fun j => if ∀ i, f j i ≠ 0 then A j * ∏ i, f j i else 0,
    fun j i => if h : f j i = 0 then 1 else Units.mk0 (f j i) h, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact mul_mem (hA j) (prod_mem fun i _ => hf j i)
    · exact O.zero_mem
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs with hj
    · have hu : ∀ i, ((if h : f j i = 0 then 1 else Units.mk0 (f j i) h : K'ˣ) : K') = f j i := fun i => by
        rw [dif_neg (hj i)]
        rfl
      simp only [hu]
      rw [AlternatingMap.map_smul_univ, smul_smul, mul_assoc, ← Finset.prod_mul_distrib]
      simp [mul_inv_cancel₀, hj]
    · push_neg at hj
      obtain ⟨i, hi⟩ := hj
      rw [zero_smul, AlternatingMap.map_coord_zero _ i (by simp [hi]), smul_zero]

theorem linear_independent_scalar_tower {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K L]
    [Algebra K E] [Algebra L E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (algebraMap E E' ∘ x)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E')) := by
  classical
  set relation_factorial_bound := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (algebraMap E E' ∘ relation_factorial_bound) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (relation_factorial_bound ∘ Subtype.val ∘ s.equivFin.symm)
      ((relation_factorial_bound.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) relation_factorial_bound
  have h_loc_6107 : ∀ i (n : L), eq.symm (Finsupp.single i n) = relation_factorial_bound i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E') (eq.symm f) = Finsupp.linearCombination L (algebraMap E E' ∘ relation_factorial_bound) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [h_loc_6107, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.linearCombination_single,
        Algebra.smul_def, mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

end lang_silverman_constant_ne_bot_of_regular

open lang_silverman_constant_ne_bot_of_regular has_class_group_bound in
public theorem arithmetic_specialization_condition_holds : arithmetic_specialization_condition_11 := by
  intro _ h_le_5627 h_loc_18930 special_linear backward_orbit_weight L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m hreg hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, h_arg_10714⟩ := hcov
  obtain ⟨hfin, height_linear_forms_le⟩ := backward_orbit_weight L K F a ψ nonvanishing_on_closed_ball_of_frequently
  obtain ⟨L₁, hL₁, extension_size_le, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a' : L₁ →+* base_field := algebraMap L₁ base_field
  have hab : a'.comp a₁ = a := RingHom.ext fun _ => rfl
  have hxb : Dua_100 L (fun j => (m.coord j : K)) := ((h_loc_18930 L K g).1 m).1
  obtain ⟨⟨K', _, _, _, hK'⟩, hcomp⟩ := height_linear_forms_le L₁ a₁ a' hab
  obtain ⟨ψ', h_loc_19099, h_arg_14072, hrange⟩ := hcomp K' hK'
  have hme_104 : c ∈ L₁ := extension_size_le (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  set c₁ : L₁ := ⟨c, hme_104⟩
  have hc₁ : c₁ ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  have h_loc_9247 : ψ' (algebraMap L₁ K' c₁) = algebraMap base_field F c := by
    rw [← RingHom.comp_apply, h_loc_19099.1, RingHom.comp_apply]
    rfl
  have h_loc_10293 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, h_arg_14072]
  have h_mem_1343 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S h_arg_12149 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap base_field F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, h_arg_12149, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  have h_loc_3002 : ∀ O : ValuationSubring K', InLogLattice_1 O (algebraMap L₁ K' c₁⁻¹) (m.base_change_volume_form L₁ K') := by
    intro O
    obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ').exists_le_valuationSubring
    obtain ⟨S, h_arg_12149, hSB⟩ := hcover B
    have hpre : ∀ z ∈ S, ∃ y ∈ O, ψ' y = z := fun z hz => by
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_mem_1343 S h_arg_12149 z hz)
      exact ⟨y, mem_valuation_ring_of_map_mem ψ' O B hB (hSB _ hz), rfl⟩
    obtain ⟨n, A, f, hmem, heq⟩ := h_arg_10714 S h_arg_12149
    choose A' hA' h_loc_12833 using fun j => hpre _ (hmem j).1
    choose f' hf' h_loc_5425 using fun j i => hpre _ ((hmem j).2 i)
    have hsum := ((h_le_5627 L₁ K' base_field F a' ψ' g (n + 1)
      (Fin.cons (algebraMap L₁ K' c₁ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
      (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_loc_19099.1).2 (number_field_embedding_property a')
      ⟨_, dual_tangent_family_map hK' hxb⟩ ?_)
    · rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
      simp only [gram_form_eq_quadratic_of_sum, neg_smul, neg_neg] at hsum
      obtain ⟨a'', u, ha'', hu⟩ := exists_integral_linear_decomposition (L' := L₁) O A' f' hA' hf'
      refine ⟨n, a'', u, ha'', ?_⟩
      rw [← hu, ← hsum, AffineFunctionFieldModel.base_change_volume_form, smul_smul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one,
        one_mul]
      rfl
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, h_loc_9247, h_loc_10293, h_loc_12833]
      have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
        funext fun j => h_loc_10293 _
      have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (h_loc_5425 j)
      rw [hx']
      simp only [hf'']
      rw [heq]
      simp only [gram_form_eq_quadratic_of_sum, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]
  letI : Algebra L L₁ := a₁.toAlgebra
  letI : Algebra L K' := ((algebraMap L₁ K').comp a₁).toAlgebra
  haveI : IsScalarTower L L₁ K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hK'.1 r).symm
  have hW : ∀ w : HeightOneSpectrum (𝓞 L), ∃ w' : HeightOneSpectrum (𝓞 L₁), IsAbovePlace_1 w w' := fun w => by
    obtain ⟨s, hs⟩ := (special_linear L a).1 w
    obtain ⟨w', hw'⟩ := (special_linear L₁ a').2.1 s
    exact ⟨w', valuation_realizes_local_ring.height_one_place_compatibility hab hs hw'⟩
  choose W hW using hW
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L₁ K')) := by
    have e₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap L₁ K').toAlgebra = ‹Algebra L₁ K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have hli := hK'.2.1
    rw [e₁, e₂] at hli
    exact linear_independent_scalar_tower hli
  have htop : IntermediateField.adjoin L₁ (Set.range (algebraMap K K')) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) ≤
        (IntermediateField.adjoin L₁ (Set.range (algebraMap K K'))).toSubfield :=
      Subfield.closure_le.mpr (Set.union_subset (by rintro _ ⟨l, rfl⟩; exact IntermediateField.algebraMap_mem _ l)
        (IntermediateField.subset_adjoin L₁ _))
    rw [hK'.2.2] at hle
    exact eq_top_iff.mpr fun y _ => hle (Subfield.mem_top y)
  have hbound : ∀ w, m.local_height_contribution w ≤ ((normalizedLogAbs_1 w (W w) c₁⁻¹ : ℝ) : EReal) := fun w => by
    have hsup : (⨆ (O : ValuationSubring K')
        (_ : ∀ c' : L₁, algebraMap L₁ K' c' ∈ O ↔ (W w).valuation L₁ c' ≤ 1)
        (_ : ∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
        sInf ((fun t : ℝ => (t : EReal)) '' m.relative_place_values (L' := L₁) (K' := K') w (W w) O)) ≤
        ((normalizedLogAbs_1 w (W w) c₁⁻¹ : ℝ) : EReal) :=
      iSup₂_le fun O _ => iSup_le fun _ => sInf_le ⟨_, ⟨c₁⁻¹, inv_ne_zero hc₁, h_loc_3002 O, rfl⟩, rfl⟩
    unfold AffineFunctionFieldModel.local_height_contribution
    refine le_trans ?_ hsup
    exact iInf_le_of_le L₁ (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
      (iInf_le_of_le inferInstance (iInf_le_of_le K' (iInf_le_of_le inferInstance
      (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
      (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (W w)
      (iInf_le_of_le hinj (iInf_le_of_le htop (iInf_le_of_le (hW w) le_rfl))))))))))))))
  exact lang_silverman_constant_ne_bot m hreg (fun w => normalizedLogAbs_1 w (W w) c₁⁻¹) hbound
    (finite_positive_log_places W hW (inv_ne_zero hc₁))

end w_arith.AbelianHeights_1.Dual
