import P.RelativeHeightEqMulHeight_M36955
import P.NumberFieldHeightConditionHolds_M46190
import P.ComplexTransformMatrixEstimate_M16428
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix Height Height.AdmissibleAbsValues

section Admissible

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem nonarch_vector_support {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i, (Function.mulSupport fun v : nonarchAbsVal (K := F) ↦
      if x i = 0 then (1 : ℝ) else v.val (x i)).Finite := by
    intro i
    by_cases h : x i = 0
    · simp [h]
    · simp only [if_neg h]
      exact AdmissibleAbsValues.hasFiniteMulSupport h
  refine (Set.finite_iUnion hfin).subset fun v wed_100 => ?_
  rw [Set.mem_iUnion]
  by_contra! H
  apply wed_100
  have H1 : ∀ i, x i ≠ 0 → v.val (x i) = 1 := fun i hi => by
    have := H i
    rw [Function.notMem_mulSupport, if_neg hi] at this
    exact this
  refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le i₀ (H1 i₀ hi₀).ge)
  by_cases hi : x i = 0
  · rw [hi, map_zero]; exact zero_le_one
  · exact (H1 i hi).le

private theorem mul_height_le_of_sup_le {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → F} {X : ι'
    → F}
    (hX : X ≠ 0) {c : ℝ} (hc : 1 ≤ c)
    (h_loc_1904 : ∀ v ∈ archAbsVal (K := F), ⨆ i, v (x i) ≤ c * ⨆ i, v (X i))
    (hna : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v (x i) ≤ ⨆ i, v (X i)) :
    mulHeight x ≤ c ^ totalWeight F * mulHeight X := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_mulHeight X)
  rw [mulHeight_eq hx, mulHeight_eq hX]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤
      c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v ↦ c * ⨆ i, v (X i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) h_loc_1904
      _ = c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hF : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) :=
    finprod_le_finprod₀ (nonarch_vector_support hx)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (nonarch_vector_support hX)
      fun v => hna v.1 v.2
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
  have h_ne_zero_861 : 0 ≤ c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
      (Multiset.prod_nonneg fun a ha => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp ha
        exact Real.iSup_nonneg_of_nonnegHomClass v _)
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod * ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (x i)
      ≤ (c ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod) *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i) := mul_le_mul hA hF hF0 h_ne_zero_861
    _ = c ^ totalWeight F * ((archAbsVal.map fun v ↦ ⨆ i, v (X i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (X i)) := by ring

theorem mul_height_unit_vector (n : ℕ) : mulHeight (Fin.cons (1 : F) (0 : Fin n → F)) = 1 := by
  have eva_108 : (Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F) ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp⟩
  have h1 : ∀ v : AbsoluteValue F ℝ, ⨆ t, v ((Fin.cons (1 : F) (0 : Fin n → F) : Fin (n + 1) → F)
      t) = 1 :=
    fun v => le_antisymm
      (ciSup_le fun t => Fin.cases (by simp) (fun t => by simp) t)
      (Finite.le_ciSup_of_le 0 (by simp))
  rw [mulHeight_eq eva_108]
  simp only [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, finprod_one, mul_one]

end Admissible

variable {K : Type} [Field K] [NumberField K]

theorem exists_normalized_compound_row {n R k : ℕ} {L : Fin R → Fin n → K}
    {ω : Fin (n.choose k) → K} (hω : ω ≠ 0) (hR : exterior_coordinate_subspace L ω = K ∙ ω) :
    ∃ (A : Matrix (Fin (n.choose k)) (Fin (n.choose k)) K) (i₀ j₀ : Fin (n.choose k)) (c : K),
      A i₀ = Pi.single j₀ 1 ∧ (∀ i, i ≠ i₀ → ∃ J : Fin k → Fin R, A i = selected_row_minors L J) ∧
      c ≠ 0 ∧ c • ω = A.cramer (Pi.single i₀ 1) := by
  classical
  let N := n.choose k
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => selected_row_minors L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => selected_row_minors L J.1
  have hmem : ∀ z, z ∈ exterior_coordinate_subspace L ω ↔
      ∀ J : Fin k → Fin R, selected_row_minors L J ⬝ᵥ ω = 0 → selected_row_minors L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have exists_det_difference_representation : LinearMap.ker F.mulVecLin = exterior_coordinate_subspace L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J blo_104
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, blo_104⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have h_loc_18833 : Module.finrank K (exterior_coordinate_subspace L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [exists_det_difference_representation, h_loc_18833, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, h_ne_zero_245, h_loc_23603⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card h_loc_23603
    rw [Subtype.range_coe, h_ne_zero_245] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, degree_budget⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨h_loc_23603, by rw [Subtype.range_coe, h_ne_zero_245]; exact degree_budget⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have dif_105 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have height_bihomogeneous_le : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [height_bihomogeneous_le, Equiv.apply_symm_apply] at h1
    have eva_108 : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, eva_108] using h1
  have h_loc_9170 : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [height_bihomogeneous_le, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have height_cons_one_le_sum : v ≠ 0 := fun h => dif_105 (by rw [← h_loc_9170, h, Pi.zero_apply])
  have h_le_18 : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have h_mem_2323 : v ∈ exterior_coordinate_subspace L ω := by
    rw [hmem]
    intro J blo_104
    apply h_le_18
    rw [h_ne_zero_245]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, blo_104⟩⟩, rfl⟩
  rw [hR] at h_mem_2323
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h_mem_2323
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact height_cons_one_le_sum (by rw [← hc, zero_smul])
  refine ⟨A, e.symm none, j₀, c, ?_, fun i hi => ?_, hc0, hc⟩
  · show g (e (e.symm none)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · have hsome : e i ≠ none := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    rcases five_dimensional_bracket : e i with _ | ⟨r, hr⟩
    · exact absurd five_dimensional_bracket hsome
    · obtain ⟨J, blo_104⟩ := hsF hr
      refine ⟨J.1, ?_⟩
      show g (e i) = _
      rw [five_dimensional_bracket]
      exact blo_104.symm

omit [NumberField K] in
theorem abs_selected_minor_le {n R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R)
    (I : Fin (n.choose k)) (v : AbsoluteValue K ℝ) (C : ℝ)
    (hC : C = k.factorial ∨ (C = 1 ∧ IsNonarchimedean v)) :
    v (selected_row_minors L J I) ≤
      C * ∏ a, ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) := by
  let M : Matrix (Fin k) (Fin k) K := (Matrix.of fun a b => L (J b) (subset_index_embedding n k I a))ᵀ
  have hM : ∀ a b, v (M a b) ≤ ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t) :=
    fun a b => Finite.le_ciSup_of_le (subset_index_embedding n k I b).succ (by simp [M])
  have dif_105 : selected_row_minors L J I = M.det := (Matrix.det_transpose _).symm
  rw [dif_105]
  rcases hC with rfl | ⟨rfl, wed_100⟩
  · have := number_field_height_condition_holds_2 K v k M (fun a => ⨆ t, v ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t))
      (fun _ => 1) (fun _ => 1) 1 zero_le_one
      (fun a => Real.iSup_nonneg_of_nonnegHomClass v _) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (fun a b => by simpa using hM a b)
    simpa using this
  · rw [one_mul]
    exact matrix_absolute_value_estimate K v wed_100 k M _ hM

private theorem affine_height_eq_normalized_log {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    affineHeight_1 x = Real.log (mulHeight x) / Module.finrank ℚ K := by
  unfold affineHeight_1
  rw [relative_height_eq_mul_height_2 hx]

private theorem form_height_nonneg_1 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight_1 l := by
  have eva_108 : (Fin.cons 1 l : Fin (n + 1) → K) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  unfold formHeight_1
  rw [affine_height_eq_normalized_log eva_108]
  exact div_nonneg (Real.log_nonneg (one_le_mulHeight _)) (Nat.cast_nonneg _)

theorem number_field_submodule_condition_holds : number_field_submodule_condition := by
  intro n R K _ _ L T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := plucker_coordinates (transform_section_component T) with h_arg_2217
  have analytic_bound_of_normalizer_reduction : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have val_151 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos analytic_bound_of_normalizer_reduction
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h_lt_325 : 0 ≤ listHeight_1 L := Real.iSup_nonneg fun r => form_height_nonneg_1 (L r)
  have hbound : 0 ≤ (4 : ℝ) ^ n * n * (listHeight_1 L + n) := by positivity
  unfold subspace_height
  rw [← h_arg_2217]
  by_cases hω : ω = 0
  · rw [hω]
    have h_loc_3137 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    refine (affine_height_le_log_of_house_le le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [h_loc_3137]; exact zero_le_one
    · rw [Real.log_one]; exact hbound
  obtain ⟨A, i₀, j₀, c, h_ne_zero_861, h_loc_16765, hc0, hc⟩ := exists_normalized_compound_row hω hR
  choose J blo_104 using h_loc_16765
  let b : Fin N → K := Pi.single i₀ 1
  let v : Fin N → K := A.cramer b
  have height_cons_one_le_sum : v ≠ 0 := by
    intro h
    apply hω
    have h' : c • ω = 0 := hc.trans h
    exact (smul_eq_zero.mp h').resolve_left hc0
  rw [← affine_height_smul_of_ne_zero hω hc0, hc]
  let ℓ : Fin N → Fin k → Fin n → K := fun i a => if h : i = i₀ then 0 else L (J i h a)
  let y : Fin N × Fin k → Fin (n + 1) → K := fun p => Fin.cons 1 (ℓ p.1 p.2)
  have hy0 : ∀ p, y p ≠ 0 := fun p => Function.ne_iff.mpr ⟨0, by simp [y]⟩
  let X : (Fin N × Fin k → Fin (n + 1)) → K := fun I => ∏ p, y p (I p)
  have h_loc_24386 : X ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 0, by simp [X, y]⟩
  have h_loc_6157 : ∀ w : AbsoluteValue K ℝ, ⨆ I, w (X I) = ∏ p, ⨆ t, w (y p t) := fun w => by
    simp_rw [X, map_prod]
    exact Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass w
  have h_loc_10002 : mulHeight X = ∏ p, mulHeight (y p) := mulHeight_fun_prod_eq hy0
  have hloc : ∀ (w : AbsoluteValue K ℝ) (fin_succ_index analytic_matrix_data : ℝ), 1 ≤ fin_succ_index → 0 ≤ analytic_matrix_data →
      (∀ (J : Fin k → Fin R) (I : Fin N), w (selected_row_minors L J I) ≤
        fin_succ_index * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J a)) : Fin (n + 1) → K) t)) →
      (∀ (P : Matrix (Fin N) (Fin N) K) (β : Fin N → ℝ), (∀ i, 0 ≤ β i) →
        (∀ i j, w (P i j) ≤ β i) → w P.det ≤ analytic_matrix_data * ∏ i, β i) →
      ⨆ j, w (v j) ≤ analytic_matrix_data * fin_succ_index ^ N * ⨆ I, w (X I) := by
    intro w fin_succ_index analytic_matrix_data h_le_7483 h_le_1955 hfw dif_105
    have h_loc_3705 : ∀ p, 1 ≤ ⨆ t, w (y p t) := fun p => Finite.le_ciSup_of_le 0 (by simp [y])
    let β : Fin N → ℝ := fun i => fin_succ_index * ∏ a, ⨆ t, w (y (i, a) t)
    have h_le_1699 : ∀ i, 1 ≤ β i := fun i => one_le_mul_of_one_le_of_one_le h_le_7483
      ((Finset.prod_const_one).symm.le.trans
        (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => h_loc_3705 (i, a)))
    have hei_103 : ∀ (i : Fin N) (x : K), (x = 0 ∨ x = 1) → w x ≤ β i := by
      rintro i x (rfl | rfl)
      · rw [map_zero]; exact zero_le_one.trans (h_le_1699 i)
      · rw [map_one]; exact h_le_1699 i
    have hrows : ∀ j i j', w (A.updateCol j b i j') ≤ β i := by
      intro j i j'
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply hei_103
        by_cases hi : i = i₀
        · right; simp [b, hi]
        · left; simp [b, hi]
      · by_cases hi : i = i₀
        · apply hei_103
          rw [hi, h_ne_zero_861]
          by_cases hj : j' = j₀
          · right; simp [hj]
          · left; simp [hj]
        · have hy : ∀ a, y (i, a) = Fin.cons 1 (L (J i hi a)) := fun a => by simp [y, ℓ, hi]
          calc w (A i j') = w (selected_row_minors L (J i hi) j') := by rw [blo_104 i hi]
            _ ≤ fin_succ_index * ∏ a, ⨆ t, w ((Fin.cons 1 (L (J i hi a)) : Fin (n + 1) → K) t) := hfw _ _
            _ = β i := by
              show _ = fin_succ_index * ∏ a, ⨆ t, w (y (i, a) t)
              congr 1
              refine Finset.prod_congr rfl fun a _ => ?_
              rw [hy a]
    have height_bound_prod : ∏ i, β i = fin_succ_index ^ N * ⨆ I, w (X I) := by
      rw [h_loc_6157, Fintype.prod_prod_type]
      show ∏ i, (fin_succ_index * ∏ a, ⨆ t, w (y (i, a) t)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle_111 : 0 ≤ analytic_matrix_data * fin_succ_index ^ N * ⨆ I, w (X I) :=
      mul_nonneg (mul_nonneg h_le_1955 (pow_nonneg (zero_le_one.trans h_le_7483) _))
        (Real.iSup_nonneg_of_nonnegHomClass w _)
    refine Real.iSup_le (fun j => ?_) hle_111
    show w (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply, mul_assoc, ← height_bound_prod]
    exact dif_105 _ β (fun i => zero_le_one.trans (h_le_1699 i)) (hrows j)
  have hk! : (1 :
      ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hN! : (1 :
      ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hc1 : (1 : ℝ) ≤ (N.factorial : ℝ) * (k.factorial : ℝ) ^ N :=
    one_le_mul_of_one_le_of_one_le hN! (one_le_pow₀ hk!)
  have hH : mulHeight v ≤ ((N.factorial : ℝ) * (k.factorial : ℝ) ^
      N) ^ totalWeight K * mulHeight X := by
    refine mul_height_le_of_sup_le h_loc_24386 hc1 (fun w _ => ?_) (fun w hw => ?_)
    · refine hloc w k.factorial N.factorial hk! (Nat.cast_nonneg _)
        (fun J I => abs_selected_minor_le L J I w _ (Or.inl rfl)) fun P β hβ hP => ?_
      have h := number_field_height_condition_holds_2 K w N P β (fun _ => 1) (fun _ => 1) 1 zero_le_one hβ
        (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i j => by simpa using hP i j)
      simpa using h
    · have h_loc_16518 := isNonarchimedean w hw
      have h := hloc w 1 1 le_rfl zero_le_one
        (fun J I => abs_selected_minor_le L J I w _ (Or.inr ⟨rfl, h_loc_16518⟩))
        fun P β _ hP => by rw [one_mul]; exact matrix_absolute_value_estimate K w h_loc_16518 N P β hP
      simpa using h
  have hd' : (totalWeight K : ℝ) = Module.finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have exh_100 : Real.log (mulHeight v) ≤ Module.finrank ℚ K *
      Real.log ((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) + ∑ p, Real.log (mulHeight (y p)) := by
    calc Real.log (mulHeight v)
        ≤ Real.log (((N.factorial : ℝ) * (k.factorial : ℝ) ^ N) ^ totalWeight K * mulHeight X) :=
          Real.log_le_log (mulHeight_pos _) hH
      _ = _ := by
          rw [Real.log_mul (pow_pos (zero_lt_one.trans_le hc1) _).ne' (mulHeight_ne_zero _),
            Real.log_pow, h_loc_10002, Real.log_prod fun p _ => mulHeight_ne_zero _, hd']
  have definable_irreducible_chart_criterion : ∀ p, Real.log (mulHeight (y p)) = Module.finrank ℚ K * formHeight_1 (ℓ p.1 p.2) := by
    intro p
    have h := affine_height_eq_normalized_log (hy0 p)
    have h2 : formHeight_1 (ℓ p.1 p.2) = affineHeight_1 (y p) := rfl
    rw [h2, h]
    field_simp
  have hF : ∀ p : Fin N × Fin k, formHeight_1 (ℓ p.1 p.2) ≤ listHeight_1 L := by
    rintro ⟨i, a⟩
    by_cases hi : i = i₀
    · have eva_108 : (Fin.cons (1 : K) (0 : Fin n → K) : Fin (n + 1) → K) ≠ 0 :=
        Function.ne_iff.mpr ⟨0, by simp⟩
      have h0 : formHeight_1 (ℓ i a) = 0 := by
        simp only [ℓ, dif_pos hi]
        unfold formHeight_1
        rw [affine_height_eq_normalized_log eva_108, mul_height_unit_vector, Real.log_one, zero_div]
      rw [h0]
      exact h_lt_325
    · simp only [ℓ, dif_neg hi]
      exact Finite.le_ciSup_of_le (J i hi a) le_rfl
  have hsum : ∑ p : Fin N × Fin k, formHeight_1 (ℓ p.1 p.2) ≤ (N * k : ℝ) * listHeight_1 L := by
    calc ∑ p : Fin N × Fin k, formHeight_1 (ℓ p.1 p.2) ≤ ∑ _p : Fin N × Fin k, listHeight_1 L :=
          Finset.sum_le_sum fun p _ => hF p
      _ = (N * k : ℝ) * listHeight_1 L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  simp only [definable_irreducible_chart_criterion] at exh_100
  rw [← Finset.mul_sum, Real.log_mul (by positivity) (by positivity), Real.log_pow] at exh_100
  have hfin := log_factorial_product_le val_151 analytic_bound_of_normalizer_reduction hN1 hN2 h_lt_325
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hfin
  rw [affine_height_eq_normalized_log height_cons_one_le_sum, div_le_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hsum hd.le
  have h2 := mul_le_mul_of_nonneg_left hfin hd.le
  nlinarith [h1, h2, exh_100]

end ExplicitBounds_1.EffectiveSubspace_1
