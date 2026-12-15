import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace field_growth_condition_holds

open w_arith.V.SchemeSetting_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem regular_on_mono {p m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm_1 L K p m}
    (hω : IsRegularOn_1 L p m S ω) : IsRegularOn_1 L p m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

theorem fiber_pullback_smul (m p : ℕ) (a f : K) (τ : Fin p → K) :
    exists_branched_fibers_and_pullback m (a • wedgeD_1 L p τ) f = exists_joint_modular_model L m τ (f * a ^ m) := by
  simp only [exists_branched_fibers_and_pullback, exists_joint_modular_model]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p Ω[K⁄L])).map_smul_univ
    (fun _ => a) (fun _ => wedgeD_1 L p τ)
  rw [h, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem chart_subset_local_ring (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) :
    (X.exists_chart_for_parameter_fiber b : Set K) ⊆ X.localRing_1 b q := fun y hy =>
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem local_ring_antitone (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) {q q' : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)}
    (hle : q.asIdeal ≤ q'.asIdeal) : X.localRing_1 b q' ⊆ X.localRing_1 b q := by
  rintro y ⟨s, hs, h⟩
  exact ⟨s, fun h' => hs (hle h'), h⟩

theorem coord_mem_local_ring {n : ℕ} (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b))
    (z : Fin n → K) (hz : is_unit_of_specialized_block_matrix (X.localRing_1 b q) z = affine_ratio_relations X b q) (i : Fin n) :
    z i ∈ X.localRing_1 b q := by
  have hmem : z i ∈ is_unit_of_specialized_block_matrix (X.localRing_1 b q) z := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact chart_subset_local_ring X b q (one_mem _)
      · exact chart_subset_local_ring X b q (zero_mem _)
    · simp
  rw [hz] at hmem
  obtain ⟨s, a, hs, -, h⟩ := hmem
  exact ⟨s, hs, h ▸ a.2⟩

theorem empty_family_plane_parametrization {p m : ℕ} (X : ProjectiveImageCriterion L K) (O : ValuationSubring K)
    {ω : PluriForm_1 L K p m} (hω : IsRegularOn_1 L p m (O : Set K) ω) :
    (GradedEquationFamily.empty X).plane_parametrization_condition O ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  set z' : Fin t → Fin m → Fin p → K := fun a e i =>
    if O.valuation (z a e i) = 1 then z a e i else z a e i + 1 with h_loc_15669
  have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
    intro a e i
    simp only [h_loc_15669]
    split_ifs with h
    · exact h
    · have hle : O.valuation (z a e i) ≤ 1 := (O.valuation_le_one_iff _).mpr (hz a e i)
      have hlt : O.valuation (z a e i) < O.valuation (1 : K) := by
        rw [map_one]; exact lt_of_le_of_ne hle h
      rw [Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hw : ∀ a e, wedgeD_1 L p (z' a e) = wedgeD_1 L p (z a e) := by
    intro a e
    simp only [wedgeD_1]
    congr 1
    funext i
    simp only [h_loc_15669]
    split_ifs
    · rfl
    · simp
  have eva_108 : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
    intro a
    refine Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have := hz' a e i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, ?_, ?_, ?_⟩
  · intro a e i
    exact hz' a e i
  · intro a
    have h1 : O.valuation (c a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc a)
    simp only [Option.elim, pow_zero, Finset.prod_const_one]
    show O.valuation (c a * ∏ e, ∏ i, z' a e i) ^ 1 ≤ 1
    rw [pow_one, map_mul, map_prod]
    simp only [map_prod, hz', Finset.prod_const_one, mul_one]
    exact h1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (eva_108 a)]
    congr 2
    funext e
    exact (hw a e).symm

theorem empty_family_chart_parameters {n p m : ℕ} (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1))
    (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (z : Fin n → K)
    (ι : Fin (GradedEquationFamily.empty X).count → Option (Fin n))
    (ω : PluriForm_1 L K p m) (eventually_det_norm_controls_sum : ChartParameterSystem (GradedEquationFamily.empty X) b q z ι)
    (ht : pluriform_coordinate_condition (GradedEquationFamily.empty X) (X.localRing_1 b q) z ι ω) :
    IsRegularOn_1 L p m (X.localRing_1 b q) ω := by
  obtain ⟨c, hc, rfl⟩ := ht
  have h1 : ∀ g : Fin (GradedEquationFamily.empty X).count → K, ∏ j, g j = 1 :=
    fun g => Fin.prod_univ_zero g
  let e := Fintype.equivFin (Fin m → Fin p → Fin n)
  refine ⟨Fintype.card (Fin m → Fin p → Fin n), fun k => c (e.symm k),
    fun k f i => z (e.symm k f i), fun k => hc _,
    fun k f i => coord_mem_local_ring X b q z eventually_det_norm_controls_sum.parameters _, ?_⟩
  refine (e.symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, div_one]
  rfl

end field_growth_condition_holds

theorem field_growth_condition_holds : model_lifting_field_growth_condition := by
  intro h_arg_5368 h_loc_8922 h_loc_2867 h_arg_12986 h_arg_1447 h_loc_6384 hLog L K _ _ _ _ X hX
  have : CharZero L := (algebraMap L ℂ).charZero
  have eva_108 : Nonempty (w_arith.V.SchemeSetting_1.ProjectiveImageCriterion L K) := ⟨X⟩
  obtain ⟨n, hn⟩ := h_loc_8922 L K eva_108
  rw [(h_arg_1447 L K eva_108).1]
  constructor
  · rintro hno ⟨p, m, ω, f, hp, hind, hreg⟩
    apply hno
    have exh_100 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        regular_pluriform_at O (exists_branched_fibers_and_pullback m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_loc_2867 L K X O hO
      exact (hLog L K p m O _).1 (field_growth_condition_holds.regular_on_mono hsub (hreg i b q))
    obtain ⟨a, rfl⟩ := h_loc_6384 L K p m ω f eva_108 hind exh_100
    refine ⟨p, m, fun i => f i.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · simpa only [field_growth_condition_holds.fiber_pullback_smul] using hind
    · intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_loc_2867 L K X O hO
      rw [← field_growth_condition_holds.fiber_pullback_smul]
      exact field_growth_condition_holds.regular_on_mono hsub (hreg i b q)
  · rintro hno ⟨p, m, τ, f, hp, hind, hreg⟩
    apply hno
    have hlo_133 : (GradedEquationFamily.empty X).projective_tuple_condition_1 m τ f :=
      ⟨hp, hind, fun i O hO => field_growth_condition_holds.empty_family_plane_parametrization X O (hreg i O hO)⟩
    have htf := (h_arg_12986 L K X (GradedEquationFamily.empty X) n p m τ f (empty_family_prime_condition h_arg_5368 hn hX)).2 hlo_133
    refine ⟨p, m, w_arith.V.SchemeSetting_1.wedgeD_1 L p τ, f, hp, hind, fun i b q => ?_⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨z, ι, eventually_det_norm_controls_sum, ht⟩ := htf.2.2 i b ⟨M, hM.isPrime⟩ hM
    exact field_growth_condition_holds.regular_on_mono
      (field_growth_condition_holds.local_ring_antitone X b (q' := ⟨M, hM.isPrime⟩) hle)
      (field_growth_condition_holds.empty_family_chart_parameters X b _ z ι _ eventually_det_norm_controls_sum ht)

end w_arith.uniform_bombieri_lang
