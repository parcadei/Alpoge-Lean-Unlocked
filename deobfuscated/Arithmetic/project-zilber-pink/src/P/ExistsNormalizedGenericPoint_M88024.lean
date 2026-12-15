module
public import P.RelNeTopOfGenericFiberwise_M93406

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteMatrixIntegration
open int_102 int_102.Sub Closed_1
variable {T : Closed_1} {n : T.toint_102.Sub Unit}

theorem integrable_on_of_antitone_tail_zero {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have cover : Ioi (0 : ℝ) ⊆ Icc 0 (max a 0) ∪ Ioi (max a 0) := fun r hr => by
    rcases le_or_gt r (max a 0) with h' | h'
    exacts [.inl ⟨le_of_lt hr, h'⟩, .inr h']
  refine (IntegrableOn.union ((hf.antitoneOn _).integrableOn_isCompact isCompact_Icc) ?_).mono_set cover
  exact integrableOn_zero.congr_fun (fun r hr => (h r ((le_max_left _ _).trans (le_of_lt hr))).symm)
    measurableSet_Ioi

def drop (A B : T.toint_102.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.exists_uniform_valuation_bound_of_is_algebraic (-r) B)).toReal

theorem drop_nonneg (A B : T.toint_102.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem rel_shift_eq_drop (A B : T.L Unit) (r : ℝ) : Con_101.rel A (ShiftedValuedLattice.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.matrix_family_identity, neg_neg, CommensurableSublatticeFamily.rel_eq_of_real, ENNReal.toReal_ofReal (Con_101.rel_nonneg _ _)]
  rfl

theorem chain_eq_of_comparable_steps (x x' : T.toCommensurableSublatticeFamily.X) (r : ℝ) : ProjectiveKobayashiChain.exists_monic_annihilator_of_commute x x' r = drop x.pt.1 x'.pt.1 r :=
  rel_shift_eq_drop x.pt x'.pt r

theorem fiber_of_bijective_sections : (ShiftedValuedLattice.base : T.L Unit).1 = T.o := Closed_1.pow_unit_1 T.o

variable {A A' B B' : T.toint_102.Sub Unit}

theorem drop_zero_1 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, zero_stage_eq_self (T.matrix_card_le _ hB)]

theorem antitone_drop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r r' h => by
  have le : T.exists_uniform_valuation_bound_of_is_algebraic (-r) B ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-r') B := span_power_bound_antitone_1 (neg_le_neg h) (T.matrix_card_le _ hB)
  refine ENNReal.toReal_mono (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (N := T.toCommensurableSublatticeFamily) ⟨A, hA⟩ ⟨_, transform_mem_of_mem (-r) hB⟩) ?_
  simpa only [T.ree_100 le, add_zero] using T.rel_triangle_1 A (T.exists_uniform_valuation_bound_of_is_algebraic (-r) B) (T.exists_uniform_valuation_bound_of_is_algebraic (-r') B)

theorem drop_eq_zero_of_bounds (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-a) T.o) (h' : T.exists_uniform_valuation_bound_of_is_algebraic b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have hC := T.matrix_card_le _ origin_mem_lattice
  have e : T.exists_uniform_valuation_bound_of_is_algebraic (-r + b) T.o = T.exists_uniform_valuation_bound_of_is_algebraic (-r) (T.exists_uniform_valuation_bound_of_is_algebraic b T.o) := matrix_pow_prod_add_single _ _ hC
  have le : A ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-r) B := h.trans <| (span_power_bound_antitone_1 (by linarith) hC).trans <| e.trans_le <|
    (transform_le_transform_iff _ (T.iterate_mem_ratio_closure _ _ hC) (T.matrix_card_le _ hB)).2 h'
  rw [drop, T.ree_100 le, ENNReal.toReal_zero]

def exi_109 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ n) (h' : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) : T.toCommensurableSublatticeFamily.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.matrix_family_identity (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((zero_stage_eq_self (T.matrix_card_le _ hn)).ge.trans (span_power_bound_antitone_1 (neg_nonpos.2 hs) (T.matrix_card_le _ hn))).trans this.le
  integrable_point_shift_base := by
    simp only [rel_shift_eq_drop, fiber_of_bijective_sections]
    exact integrable_on_of_antitone_tail_zero (antitone_drop hn origin_mem_lattice) (a := φ + 0) fun r =>
      drop_eq_zero_of_bounds origin_mem_lattice h' (zero_stage_eq_self (T.matrix_card_le _ origin_mem_lattice)).le
  integrable_base_shift_point := by
    simp only [rel_shift_eq_drop, fiber_of_bijective_sections]
    refine integrable_on_of_antitone_tail_zero (antitone_drop origin_mem_lattice hn) (a := 0 + φ) fun r => drop_eq_zero_of_bounds hn ?_ h
    rw [neg_zero, zero_stage_eq_self (T.matrix_card_le _ origin_mem_lattice)]

theorem rel_to_real_le_dist (x x' : T.toCommensurableSublatticeFamily.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := ProjectiveKobayashiChain.log_estimate_of_parameter_bounds x x'
  have rk : ShiftedValuedLattice.rank (T.L Unit) = 1 := by
    show ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  rw [rk, Real.sqrt_one, one_mul, Con_101.derivation_correction_formula] at h
  rw [CommensurableSublatticeFamily.rel_eq_of_real, ENNReal.toReal_ofReal (Con_101.rel_nonneg _ _)]
  linarith [Con_101.rel_nonneg x'.pt x.pt]

theorem galois_family_estimate (x x' : T.toCommensurableSublatticeFamily.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [ProjectiveKobayashiChain.dist_eq_sqrt_integral, chain_eq_of_comparable_steps]

theorem constant_radius_family_estimate (x x' : T.toCommensurableSublatticeFamily.X) {φ : ℝ} (h₁ : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o)
    (h₁' : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ : 0 ≤ φ := nonneg_of_shift_le_neg_shift (h₁.trans h₂)
  have hx := x.pt.2
  have hx' := x'.pt.2
  set g := fun r => drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r
  have anti : Antitone g := (antitone_drop hx hx').add (antitone_drop hx' hx)
  have zero : ∀ r, φ + φ ≤ r → g r = 0 := fun r hr => by
    simp only [g, drop_eq_zero_of_bounds hx' h₂ h₁' hr, drop_eq_zero_of_bounds hx h₂' h₁ hr, add_zero]
  have int := integrable_on_of_antitone_tail_zero anti zero
  have split : ∫ r in Ioi (0:ℝ), g r = ∫ r in (0:ℝ)..φ + φ, g r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ φ + φ),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (int.mono_set Ioc_subset_Ioi_self)
        (int.mono_set (Ioi_subset_Ioi (by linarith))),
      show ∫ r in Ioi (φ + φ), g r = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr => zero r (le_of_lt hr),
      add_zero]
  have bound : ∫ r in (0:ℝ)..φ + φ, g r ≤ ∫ _ in (0:ℝ)..φ + φ, g 0 :=
    intervalIntegral.integral_mono_on (by linarith) anti.intervalIntegrable intervalIntegrable_const
      fun r hr => anti hr.1
  have symmetric_shear_conjugation : g 0 = (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal := by
    simp only [g, drop_zero_1 hx', drop_zero_1 hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, symmetric_shear_conjugation] at bound
  have pos : 0 ≤ ∫ r in Ioi (0:ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _)
  rw [galois_family_estimate, Real.sq_sqrt (mul_nonneg zero_le_two pos), split]
  nlinarith [bound]

def trunc (x : T.toCommensurableSublatticeFamily.X) (φ : ℕ) : T.toCommensurableSublatticeFamily.X :=
  exi_109 (n := x.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (transform_mem_of_mem _ origin_mem_lattice)) (transform_mem_of_mem _ origin_mem_lattice)) le_sup_right
    (sup_le inf_le_right (span_power_bound_antitone_1 (neg_le_self φ.cast_nonneg) (T.matrix_card_le _ origin_mem_lattice)))

theorem trunc_point_eq_inf_sup (x : T.toCommensurableSublatticeFamily.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o := rfl

theorem tendsto_trunc_rel_sum_zero (x : T.toCommensurableSublatticeFamily.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [Closed_1.pow_unit_1] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, trunc_point_eq_inf_sup]
  rw [add_comm]
  generalize T.exists_uniform_valuation_bound_of_is_algebraic (-(φ : ℝ)) T.o = P
  generalize T.exists_uniform_valuation_bound_of_is_algebraic (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.rel_triangle_1 X (X ⊓ P) _).trans ?_) ((T.rel_triangle_1 _ (Q ⊔ X) X).trans ?_)
  · rw [T.ree_100 le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.rel_inf_le_2 X P X
  · rw [T.ree_100 (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.rel_finset_sup_le_integral Q X X

theorem truncation_drop_sum_le (x : T.toCommensurableSublatticeFamily.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.matrix_card_le _ origin_mem_lattice
  let O : T.L Unit := ⟨T.o, origin_mem_lattice⟩
  let P : T.L Unit := ⟨_, transform_mem_of_mem (-(φ : ℝ)) origin_mem_lattice⟩
  let Q : T.L Unit := ⟨_, transform_mem_of_mem (φ : ℝ) origin_mem_lattice⟩
  have h_le_8240 : Q ≤ O := T.ackermann_iterate_bound _ φ.cast_nonneg _ hC
  have h_le_2840 : O ≤ P := (zero_stage_eq_self hC).ge.trans (span_power_bound_antitone_1 (neg_nonpos.2 φ.cast_nonneg) hC)
  have hx : x.pt ≤ ShiftedValuedLattice.shift r x.pt := x.chain r hr
  have e₁ : drop (trunc x φ).pt.1 x.pt.1 r = Con_101.rel (x.pt ⊓ P ⊔ Q) (ShiftedValuedLattice.shift r x.pt) :=
    (rel_shift_eq_drop _ _ r).symm
  have e₂ : drop x.pt.1 (trunc x φ).pt.1 r = Con_101.rel x.pt (ShiftedValuedLattice.shift r (x.pt ⊓ P ⊔ Q)) :=
    (rel_shift_eq_drop _ _ r).symm
  have e₃ : drop T.o x.pt.1 r = Con_101.rel O (ShiftedValuedLattice.shift r x.pt) := (rel_shift_eq_drop O x.pt r).symm
  have e₄ : drop x.pt.1 T.o r = Con_101.rel x.pt (ShiftedValuedLattice.shift r O) := (rel_shift_eq_drop x.pt O r).symm
  rw [e₁, e₂, e₃, e₄]
  refine add_le_add ?_ ?_
  · refine (Con_101.relation_join_bound _ _ _).trans ?_
    rw [Con_101.ree_100 (inf_le_left.trans hx), zero_add]
    exact Con_101.rel_monotone_left h_le_8240 _
  · have le : x.pt ⊓ ShiftedValuedLattice.shift r O ≤ ShiftedValuedLattice.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((ShiftedValuedLattice.shift r).monotone h_le_2840))
    refine (Con_101.rel_antitone_right_1 _ le).trans_eq ?_
    rw [Con_101.rel, Con_101.rel, ← inf_assoc, inf_idem]

theorem tendsto_trunc_1 (x : T.toCommensurableSublatticeFamily.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((ProjectiveKobayashiChain.integrable_on_positive_ray ProjectiveKobayashiChain.o x).add (ProjectiveKobayashiChain.integrable_on_positive_ray x ProjectiveKobayashiChain.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, chain_eq_of_comparable_steps, ProjectiveKobayashiChain.origin_point_eq_base, fiber_of_bijective_sections]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((antitone_drop (trunc x φ).pt.2 hx).add
      (antitone_drop hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _))]
      exact truncation_drop_sum_le x φ (le_of_lt hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_trunc_rel_sum_zero x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (antitone_drop ht hx (le_of_lt hr)) (antitone_drop hx ht (le_of_lt hr))).trans_eq ?_
      rw [drop_zero_1 hx, drop_zero_1 ht, Function.comp_apply, ENNReal.toReal_add
        (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (N := T.toCommensurableSublatticeFamily) _ _) (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (N := T.toCommensurableSublatticeFamily) _ _)]
  rw [integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  have := (lim.const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at this
  exact this.congr fun φ => (galois_family_estimate _ _).symm

end Ari_102.FiniteMatrixIntegration
