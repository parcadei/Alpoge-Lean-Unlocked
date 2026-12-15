import P.AlgebraicMemValuationSubring_M72138
import P.WittFiltrationFinsetProd_M68862

noncomputable section

namespace w_arith.ProjectiveHeights_1

open IntermediateField Module HeightTransfer_1

theorem algebraic_of_larger_coefficient_ring {K : Type} [Field K] [CharZero K] {x : K}
    (hx : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → x ∈ O) : IsAlgebraic ℚ x := by
  have hmem : x ∈ ⨅ V : {V : ValuationSubring K // Set.range (algebraMap ℚ K) ⊆ V.toSubring},
      V.1.toSubring := by
    rw [Subring.mem_iInf]
    intro V
    exact hx V.1 fun q => V.2 ⟨q, by simp⟩
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨p, hp, hpx⟩ := hmem
  have hle : Subring.closure (Set.range (algebraMap ℚ K)) ≤ (algebraMap ℚ K).range :=
    Subring.closure_le.2 (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  have h_loc_16179 : ∀ n, (p.map (algebraMap (Subring.closure (Set.range (algebraMap ℚ K))) K)).coeff n ∈
      Set.range (algebraMap ℚ K) := fun n => by
    rw [Polynomial.coeff_map]
    exact hle (p.coeff n).2
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 h_loc_16179)
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact (hp.map _).ne_zero hq.symm
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map, hpx]

variable {M : ℕ} (X : EquivariantResidueModel M)

abbrev constant_field : IntermediateField ℚ X.K := algebraicClosure ℚ X.K

theorem derivation_eq_zero_on_constants (δ : Derivation ℚ X.K X.K) : ∀ a ∈ constant_field X, δ a = 0 :=
  fun _ ha => derivation_zero_on_algebraic_extension δ (mem_algebraicClosure_iff.1 ha)

def derivation_over_constant_field_1 (δ : Derivation ℚ X.K X.K) : Derivation (constant_field X) X.K X.K :=
  derivation_over_intermediate_field _ δ (derivation_eq_zero_on_constants X δ)

@[simp]
theorem derivation_apply_eq_1 (δ : Derivation ℚ X.K X.K) (a : X.K) : derivation_over_constant_field_1 X δ a = δ a := rfl

theorem mem_bot_of_algebraic_over_constants (a : X.K) (ha : IsAlgebraic (constant_field X) a) :
    a ∈ (⊥ : IntermediateField (constant_field X) X.K) := by
  have ha' : IsAlgebraic ℚ a := by
    by_contra h
    exact Transcendental.algebraicClosure h ha
  exact IntermediateField.mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 ha'⟩, rfl⟩

theorem transcendence_basis_over_constants {ι : Type} {z : ι → X.K} (hz : IsTranscendenceBasis ℚ z) :
    IsTranscendenceBasis (constant_field X) z :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (constant_field X)).1 hz

theorem fg_over_constant_field : (⊤ : IntermediateField (constant_field X) X.K).FG := by
  classical
  refine ⟨Finset.univ.image X.x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro y _
  have hy : y ∈ adjoin ℚ (Set.range X.x) := X.top ▸ mem_top
  exact (adjoin_le_iff (T := (adjoin (constant_field X) (Set.range X.x)).restrictScalars ℚ)).2
    (subset_adjoin (constant_field X) (Set.range X.x)) hy

theorem rat_cast_mem_of_constants {O : ValuationSubring X.K}
    (hk : ∀ c : constant_field X, algebraMap (constant_field X) X.K c ∈ O) (q : ℚ) : (q : X.K) ∈ O := by
  simpa using hk (q : constant_field X)

theorem constants_mem_of_rat_cast {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    (c : constant_field X) : algebraMap (constant_field X) X.K c ∈ O :=
  algebraic_mem_valuation_subring_1 O (fun q => by simpa using hO q) (mem_algebraicClosure_iff.1 c.2)

theorem regular_of_local_data (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : derivation_order_condition_2 (fun i => derivation_over_constant_field_1 X (X.D i)) m g) : ArithmeticExtensions_1.Regular_1 X m g := by
  intro O hO
  obtain ⟨a, u, hu⟩ := h O (discrete_valuation_ring_of_divisorial X hn hO) (constants_mem_of_rat_cast X hO.1)
  have hj : ArithmeticExtensions_1.complement_jacobian X (fun l => (u l : X.K)) =
      (Matrix.of fun i j => derivation_over_constant_field_1 X (X.D i) (u j)).det := by
    rw [← Matrix.det_transpose]
    rfl
  have hj0 : ArithmeticExtensions_1.complement_jacobian X (fun l => (u l : X.K)) ≠ 0 := by
    rw [hj]
    intro h0
    exact hg (by rw [hu, h0, zero_pow hm.ne', mul_zero])
  refine ⟨fun l => u l, fun l => (u l).2, hj0, ?_⟩
  rw [hu, ← hj, mul_div_cancel_right₀ _ (pow_ne_zero _ hj0)]
  exact a.2

theorem constant_field_algebra (hn : 0 < X.n) (hG : SearchHeights_1.projective_valuation_matrix_condition X.K) : polynomial_field_space (constant_field X) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hG X.n X.D hn
  have trace_bound_of_entry_bounds := hind.transcendental ⟨0, hn⟩
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h0 => trace_bound_of_entry_bounds (by simp [h0, isAlgebraic_zero])
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exfalso
      have hO : ∀ i, IsAlgebraic ℚ (f i) := fun i => algebraic_of_larger_coefficient_ring fun O hO => by
        have h := hf i O hO
        have h_loc_4613 : {w | ∃ z : Fin 0 → Fin X.n → O, w = ∏ e, SearchHeights_1.complement_jacobian X.D fun a => (z e a : X.K)} =
            {1} := by
          ext w
          simp
        rw [h_loc_4613] at h
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      apply trace_bound_of_entry_bounds
      exact mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (hO _))
        (mem_algebraicClosure_iff.2 (hO 0)))
    · exact hm
  set z : Fin X.n → X.K := fun i => f i.succ / f 0 with h_arg_1171
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  set J := derivation_matrix_3 X.D z
  have blo_104 : J.det ≠ 0 := derivation_matrix_det_ne_zero X.D hz
  have hreg : ∀ i, derivation_order_condition_2 (fun l => derivation_over_constant_field_1 X (exists_dual_coordinate_expansion X.D z l)) m (f i / J.det ^ m) := by
    intro i O _ hk
    have : Inhabited (Fin X.n → O) := ⟨0⟩
    have hψ : ∀ u : Fin X.n → O, SearchHeights_1.complement_jacobian X.D (fun a => (u a : X.K)) =
        J.det * (Matrix.of fun i j => derivation_over_constant_field_1 X (exists_dual_coordinate_expansion X.D z i) (u j)).det := by
      intro u
      have h1 := det_dual_coordinate_change X.D z (fun a => (u a : X.K))
      have h2 : SearchHeights_1.complement_jacobian X.D (fun a => (u a : X.K)) = (derivation_matrix_3 X.D fun a => (u a : X.K)).det := by
        rw [← Matrix.det_transpose]
        rfl
      change _ = J.det * (derivation_matrix_3 (exists_dual_coordinate_expansion X.D z) fun a => (u a : X.K)).det
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ blo_104, one_mul]
    obtain ⟨a, ha, u, hu⟩ := theta_polynomial_span O (fun u : Fin X.n → O =>
      (Matrix.of fun i j => derivation_over_constant_field_1 X (exists_dual_coordinate_expansion X.D z i) (u j)).det) hm _ hψ
      (hf i O (rat_cast_mem_of_constants X hk))
    refine ⟨⟨a, ha⟩, u, ?_⟩
    rw [hu, mul_div_cancel_left₀ _ (pow_ne_zero _ blo_104)]
  refine ⟨fg_over_constant_field X, X.n, z, fun l => derivation_over_constant_field_1 X (exists_dual_coordinate_expansion X.D z l), m, f 0 / J.det ^ m,
    transcendence_basis_over_constants X hz, dual_coordinate_matrix_eq_one X.D hz, hm,
    div_ne_zero eq_zero_of_rat_mul_integral (pow_ne_zero _ blo_104), hreg 0, fun i => ?_⟩
  have : f 0 / J.det ^ m * z i = f i.succ / J.det ^ m := by
    rw [h_arg_1171]
    field_simp
  rw [this]
  exact hreg _

def constant_field_coordinate_derivation : Fin X.n → Derivation (constant_field X) X.K X.K := fun i => derivation_over_constant_field_1 X (X.D i)

theorem coordinate_derivation_matrix_eq_one : (Matrix.of fun i j => constant_field_coordinate_derivation X i (X.x (X.T j))) = 1 := by
  ext i j
  simp [constant_field_coordinate_derivation, X.dual, Matrix.one_apply]

theorem exists_generic_projective_point {m : ℕ} (h : adjoin (constant_field X) {a | ∃ g g', derivation_order_condition_2 (constant_field_coordinate_derivation X) m g ∧
    derivation_order_condition_2 (constant_field_coordinate_derivation X) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, derivation_order_condition_2 (constant_field_coordinate_derivation X) m (g i)) ∧
      (∀ i, derivation_order_condition_2 (constant_field_coordinate_derivation X) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', derivation_order_condition_2 (constant_field_coordinate_derivation X) m g ∧ derivation_order_condition_2 (constant_field_coordinate_derivation X) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (constant_field X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (constant_field X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := constant_field X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (transcendence_basis_over_constants X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (constant_field X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => polynomial_criterion_of_level_bounds (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind

theorem intermediate_field_valuation_theorem : filtration_breakpoints_of_weighted_relations := by
  intro m₀ hm₀ hB M X hn hG
  have hgen := hB X.n (constant_field X) X.K (X.x ∘ X.T) (constant_field_coordinate_derivation X) (mem_bot_of_algebraic_over_constants X) (constant_field_algebra X hn hG)
    (transcendence_basis_over_constants X X.basis) (coordinate_derivation_matrix_eq_one X)
  obtain ⟨g, g', hg, hg', hind⟩ := exists_generic_projective_point X hgen
  have eva_108 : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, ArithmeticExtensions_1.Regular_1 X (m₀ X.n) (g i) := fun i =>
    regular_of_local_data X hn (hm₀ _) (eva_108 i).1 (hg i)
  have hr' : ∀ i, ArithmeticExtensions_1.Regular_1 X (m₀ X.n) (g' i) := fun i =>
    regular_of_local_data X hn (hm₀ _) (eva_108 i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, ArithmeticExtensions_1.Regular_1 X (m₀ X.n) (a j)) →
      ArithmeticExtensions_1.Regular_1 X (X.n * m₀ X.n) (∏ j, a j) := fun a ha => by
    simpa using ArithmeticExtensions_1.Regular_1.witt_filtration_finset_prod (ha ⟨0, hn⟩) ha Finset.univ
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (eva_108 j).2]
      · simp
    rw [this]
    exact hind

end w_arith.ProjectiveHeights_1
