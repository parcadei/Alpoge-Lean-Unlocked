module
public import P.MvPolynomialReductionCondition_M00728
public import P.Jump_M35996
public import P.ResidueCongrMul_M76217

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent exists_joint_modular_model derivations_and_finite_family_condition)
open Fintype (card)

private theorem effective_form_bound_mono {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, he⟩

private theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g g' : ℕ} (h : X.Pol_100 g) (hg : g ≤ g') : X.Pol_100 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_111 (h.size.1 j) hg,
    fun l => alg_111 (h.size.2.1 l) hg, fun i => alg_111 (h.size.2.2 i) hg⟩

private theorem ht_nonneg_of_number_field (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem arithmetic_scale_of_bound_le {X : AnalyticLocalSection} {g g' e e' : ℕ} {J : ℝ} (h : X.ArithmeticScaleConditions g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.ArithmeticScaleConditions g' e' J := by
  obtain ⟨hs, ht, exists_bounded_automorphy_factor_1, hgen⟩ := h
  have blo_104 : 0 ≤ J := (Nat.cast_nonneg e).trans exists_bounded_automorphy_factor_1.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have lie_bracket_eq_zero_of_ne : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨polynomial_size_bounds_mono_2 hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' blo_104),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' blo_104)⟩,
    ⟨lie_bracket_eq_zero_of_ne.trans exists_bounded_automorphy_factor_1.1, fun k => (mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne (ht_nonneg_of_number_field _)).trans (exists_bounded_automorphy_factor_1.2 k)⟩,
    fun f hf => hgen f (alg_111 hf he)⟩

private theorem prime_power_fiber_scaling_mono {X : AnalyticLocalSection} {g g' : ℕ} {Φ : Finset X.K} (h : X.PrimePowerFiberScaling g Φ) (hg : g ≤ g') :
    X.PrimePowerFiberScaling g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => alg_111 (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem separated_basis_data_mono {X : AnalyticLocalSection} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.SeparatedBasisData g v) (hg : g ≤ g') : X.SeparatedBasisData g' v :=
  ⟨h.1, h.2.1, fun a i => alg_111 (h.2.2 a i) hg⟩

private theorem derivation_span_vanishes_on_subfield {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem basis_condition_mono {X : AnalyticLocalSection} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (hlo_136 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.genus_indexed_derivation_family_condition g v')
    (hg : g ≤ g') : X.genus_indexed_derivation_family_condition g' v := by
  obtain ⟨b, t, hb, ht, log_height_le_of_size_bound, h_loc_5765⟩ := h
  refine ⟨b, t, hb, ht, fun k => alg_111 (log_height_le_of_size_bound k) hg, fun a k => ?_⟩
  refine derivation_span_vanishes_on_subfield (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact h_loc_5765 c k
  · rw [hlo_136]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem rank_le_of_separated_basis {G : ℕ → ℕ} (hvol : prime_absolute_value_condition_2 G) {X : AnalyticLocalSection} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.ArithmeticScaleConditions g (G g) J)
    (hΦ : X.PrimePowerFiberScaling g Φ) (wed_100 : X.SeparatedBasisData g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, dif_105, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ wed_100).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra eva_108
    apply dif_105
    unfold der_108
    exact Matrix.det_zero_of_column_eq eva_108 (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem alg_of_size_modular_model {G : ℕ → ℕ} (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) {X : AnalyticLocalSection} {r k p : ℕ} (hX : X.Pol_100 p)
    (i : Fin (r + 1) → Fin X.s) (exists_weighted_homogeneous_monic_relation : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    Alg_102 (G p) X.y (exists_joint_modular_model (X.T ∘ i) b) := by
  classical
  let E : FinitelyIndexedField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, Alg_102 p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (exists_bihomogeneous_coordinates.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := exists_weighted_homogeneous_monic_relation
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, exists_joint_modular_model]

private theorem derivation_minor_bound_1 {G : ℕ → ℕ} (h_loc_8095 : polynomial_degree_condition_12) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (com_102 : ded_100 G)
    (h_arg_2347 : algebraic_size_bound_for_derivations G) {X : AnalyticLocalSection} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (hlo_121 : p ≤ G p) (h_arg_3017 : G p ≤ G (G p)) (hX : X.Pol_100 p) (wed_100 : X.SeparatedBasisData p v) (exists_weighted_homogeneous_monic_relation : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (h_arg_5089 : G (G p) ≤ q) (h_mem_205 : q ≤ G q) (h_le_2285 : X.ArithmeticScaleConditions q (G q) J)
    (hind : derivations_and_finite_family_condition v (exists_joint_modular_model (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, dif_105⟩ := h_loc_8095 X.K r (Fin (r + 1) → Fin k) v (exists_joint_modular_model (X.T ∘ i)) hind
  have h_le_3059 : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => exists_eventual_affine_exponent (v ∘ a b) (exists_joint_modular_model (X.T ∘ i) l) with h_arg_5284
  let E : FinitelyIndexedField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, Alg_102 (G (G p)) X.y (M b l) := by
    intro b l
    refine h_arg_2347 X (G p) (mm b) (v ∘ a b) _ (polynomial_size_bounds_mono_2 hX hlo_121) ((hmm b).le.trans (h_le_3059 ▸ hcard)) ?_
      (alg_of_size_modular_model exists_bihomogeneous_coordinates hX i exists_weighted_homogeneous_monic_relation l)
    intro c
    exact ⟨wed_100.1 (a b c), fun j => alg_111 (wed_100.2.2 _ _) hlo_121⟩
  have h_loc_18477 : Alg_102 (G (G (G p))) X.y M.det :=
    (exists_bihomogeneous_coordinates.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [h_le_3059]; exact hcard.trans h_arg_3017) hentry
  have h_loc_3417 : X.z.val M.det ≠ 0 :=
    (((com_102 X q J).2 h_le_2285 M.det (alg_111 h_loc_18477 hq)).1) dif_105
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    h_le_2285.2.2.2 _ (alg_111 (hentry b l) (h_arg_5089.trans h_mem_205))
  rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.det_mem_and_map_1 X.z M hmem] at h_loc_3417
  have eva_108 : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero h_loc_3417
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp eva_108
  refine ⟨mm b, a b, by rw [← h_le_3059]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, h_arg_5284, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem window_add_cubic_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_majorant g)) hi
  have h0 : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.lev_100 h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.mat_101 h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.lev_100 (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.mat_101 (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.lev_100 h5 h4

private theorem logarithmic_index_bound {G : ℕ → ℕ} (hG : Num_100 G) {g g₂ h_loc_1138 N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (h_ne_zero_938 : h_loc_1138 = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G h_loc_1138 + 1) + 1) : G^[N + 1] h_loc_1138 ≤ jump_1 G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_majorant g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.iterate_le_iterate_add_1 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.two_pow_succ_le_of_scale_separation a1
  have a3 : h_loc_1138 ≤ G^[13] g := h_ne_zero_938 ▸ hG.up (hG.iterate_le_iterate_add_1 6 hg₂) (by norm_num)
  have le_one_sub_inv_mul : G h_loc_1138 ≤ G^[14] g := hG.apply_le_iterate_succ a3
  have iterate_two_pow_le_ack : G h_loc_1138 + 1 ≤ G^[15] g := hG.lev_100 le_one_sub_inv_mul (hc 1 (by norm_num) 14 (by norm_num))
  have iterate_ack_le_higher_ack : 2 ^ G^[2] g₂ * (G h_loc_1138 + 1) ≤ G^[16] g := hG.mat_101 (hG.up a2 (by norm_num)) iterate_two_pow_le_ack
  have a7 : 2 ^ G^[2] g₂ * (G h_loc_1138 + 1) + 15 ≤ G^[17] g := hG.lev_100 iterate_ack_le_higher_ack (hc 15 (by norm_num) 16 (by norm_num))
  have h_loc_21525 : N + 1 + 13 = 2 ^ G^[2] g₂ * (G h_loc_1138 + 1) + 15 := by rw [hN]
  have iterate_ack_six_le_ack_eight : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (h_loc_21525.le.trans a7) (by norm_num)
  exact (hG.iterate_le_iterate_add_1 (N + 1) a3).trans (hG.iterate_le_jump_2 iterate_ack_six_le_ack_eight)

theorem polynomial_height_condition_holds_6 : field_extension_of_theta_locus := by
  intro h_loc_8095 G G' hGG' exists_bihomogeneous_coordinates com_102 h_arg_9503 h_arg_2347 comm indep small h_arg_299 order X E Φ r g v J h_le_2285 hΦ wed_100 h_loc_24452
  classical
  have hG : Num_100 G := hGG'.1
  have h_loc_18270 : ∀ b, jump_1 G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := theta_locus_at.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := h_le_2285.2.2.1.1
  have h_le_8433 : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have h_le_7478 : g + 2 ≤ G g := hG.add_two_le_majorant_1 g
  have h_loc_7132 : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have h_le_3492 : g₂ ≤ G^[7] g := hg₂ ▸ window_add_cubic_le_iterate hG g
  have h_le_6096 : G g ≤ g₂ := by rw [hg₂]; omega
  have h_loc_9611 : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.iterate_le_iterate_add_1 i h_le_3492) (by omega)
  obtain ⟨k, hkle, matrix_comparison_of_local_data, h_loc_18716⟩ := small g₂
  obtain ⟨h_loc_1138, h_ne_zero_938⟩ : ∃ h_loc_1138, h_loc_1138 = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G h_loc_1138 + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] h_loc_1138 := ⟨_, rfl⟩
  have h_loc_10555 : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N h_loc_1138]
    exact (logarithmic_index_bound hG h_le_3492 h_ne_zero_938 hN).trans (h_loc_18270 g)
  have h_le_4344 : ∀ j ≤ N, G^[j] h_loc_1138 ≤ e := fun j hj => he ▸ hG.iterate_le_size_add_mul hj le_rfl
  have heG : e ≤ G e := (hG.weight_lt_of_boundary_bound e).le
  have h_le_4974 : ∀ j, g₂ ≤ G^[j] h_loc_1138 := fun j =>
    (h_ne_zero_938 ▸ hG.le_iterate_of_growth 6 g₂ : g₂ ≤ h_loc_1138).trans (hG.le_iterate_of_growth j h_loc_1138)
  have h_le_5253 : ∀ j, G g ≤ G^[j] h_loc_1138 := fun j => h_le_6096.trans (h_le_4974 j)
  have h_mem_2548 : ∀ j, g ≤ G^[j] h_loc_1138 := fun j => (by omega : g ≤ G g).trans (h_le_5253 j)
  have has_independent_restrictions : g ≤ e := he ▸ h_mem_2548 N
  have h_loc_21429 : G g ≤ e := he ▸ h_le_5253 N
  have h_loc_21209 : r ≤ g := rank_le_of_separated_basis h_arg_9503 (E := E) (arithmetic_scale_of_bound_le h_le_2285 le_rfl h_le_8433) hΦ wed_100.1
  obtain ⟨v', h_loc_23269, hlo_136, hcomm, h_loc_5323⟩ := comm X r g e v J has_independent_restrictions (arithmetic_scale_of_bound_le h_le_2285 le_rfl h_loc_10555) wed_100
  have h_subset_23 : ∀ Φ', X.PrimePowerFiberScaling e Φ' → Φ ⊆ Φ' → X.derivation_bound_condition E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => h_loc_5323 E Φ' _ h₁ (h_loc_24452 Φ' (prime_power_fiber_scaling_mono h₁ (heG.trans h_loc_10555)) h₂)
  have h_lt_1127 : g₂ ≤ G g₂ := (hG.weight_lt_of_boundary_bound g₂).le
  rcases indep X r (G g₂) k v' (polynomial_size_bounds_mono_2 h_le_2285.1 ((by omega : g ≤ g₂).trans h_lt_1127))
      (separated_basis_data_mono h_loc_23269 (h_le_6096.trans h_lt_1127)) hkle with hint | ⟨i, hind⟩
  · exact basis_condition_mono hlo_136 hint (h_loc_9611 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, h_arg_701, h_mem_816⟩ := h_loc_18716 X r v' i J
    (arithmetic_scale_of_bound_le h_le_2285 (by omega) (h_loc_9611 1 (by norm_num))) (separated_basis_data_mono h_loc_23269 h_le_6096) hcomm
  have val_151 : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans h_lt_1127
  have exists_weighted_homogeneous_monic_relation : (r + 1) * k ≤ G^[2] g₂ := hG.mat_101 hr1 val_151
  have ten_101 : k ^ (r + 1) ≤ G^[2] g₂ := hG.pow_le_span_bounded_monomials val_151 hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.le_iterate_of_growth 2 g₂)
  have h_le_4346 : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.le_iterate_of_growth 5 g₂)
  obtain ⟨m₀, a₀, hm₀, eva_108⟩ := derivation_minor_bound_1 h_loc_8095 exists_bihomogeneous_coordinates com_102 h_arg_2347 (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.weight_lt_of_boundary_bound _).le (hG.1 (hG.weight_lt_of_boundary_bound _).le) (polynomial_size_bounds_mono_2 h_le_2285.1 h2g)
    (separated_basis_data_mono h_loc_23269 (h_le_6096.trans (hG.le_iterate_of_growth 2 g₂))) exists_weighted_homogeneous_monic_relation (ten_101.trans (hG.weight_lt_of_boundary_bound _).le) le_rfl
    (hG.iterate_le_size_add_mul (i := 4) (j := 5) (by norm_num) le_rfl) (hG.weight_lt_of_boundary_bound _).le
    (arithmetic_scale_of_bound_le h_le_2285 h_le_4346 (h_loc_9611 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v' ∘ a) (exists_joint_modular_model (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, eva_108⟩
  have h_le_1495 : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, eva_108⟩
  have h_le_7959 : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_mem_816 _ (not_le.mp h) a)
  have h_le_949 : Nat.find hex ≤ G^[2] g₂ := by omega
  have h_le_3398 : r + 1 + k + Nat.find hex ≤ h_loc_1138 := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.lev_100 hr1 val_151
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.lev_100 h₁ h_le_949
    exact h₂.trans (h_ne_zero_938 ▸ hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have exists_square_parameter_configuration : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.PrimePowerFiberScaling (G^[j] h_loc_1138) Ψ ∧ Φ ⊆ Ψ ∧
      X.compact_chart_density_gluing E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.compact_chart_density_gluing E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, prime_power_fiber_scaling_mono hΦ (h_mem_2548 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, h_arg_863⟩ := ih (by omega)
      have h_le_7089 : G (G^[j] h_loc_1138) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j h_loc_1138]
        exact (h_le_4344 (j + 1) hj).trans (heG.trans h_loc_10555)
      obtain ⟨h_loc_7724, h_loc_20096, h_loc_2927, h_loc_4271⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] h_loc_1138) v' i y
        (J / (g + 1)) g J (arithmetic_scale_of_bound_le h_le_2285 (h_mem_2548 j) h_le_7089) hΨ (separated_basis_data_mono h_loc_23269 (h_le_5253 j))
        (h_le_3398.trans (hG.le_iterate_of_growth j h_loc_1138)) (fun l => h_le_2285.2.1.2 l)
        (h_subset_23 Ψ (prime_power_fiber_scaling_mono hΨ (h_le_4344 j (by omega))) hsub) h_arg_701
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨h_loc_7724, by rw [Function.iterate_succ_apply']; exact h_loc_20096, hsub.trans h_loc_2927, ?_⟩
      set m := Nat.find hex
      have constraint_indicator_product : (g₂ : ℝ) * k ≤ m := by exact_mod_cast h_le_7959
      have joint_observable_filtration : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have binary_cubic_value_1 : (r : ℝ) ≤ g := by exact_mod_cast h_loc_21209
      have dedekind_weierstrass_of_integrality : (1 : ℝ) ≤ k := by exact_mod_cast matrix_comparison_of_local_data
      have analytic_polynomial_hypothesis_1 : (G (G^[j] h_loc_1138) : ℝ) ≤ J := (by exact_mod_cast h_le_7089 : (G (G^[j] h_loc_1138) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right joint_observable_filtration (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right constraint_indicator_product h_loc_7132.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h_loc_12468 : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this h_loc_12468
        linarith
      have h_loc_12468 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h_loc_7132.le dedekind_weierstrass_of_integrality
      have hΔ : J ≤ 2 ^ m * (X.compact_chart_density_gluing E h_loc_7724 v' - X.compact_chart_density_gluing E Ψ v') := by linarith
      have h_loc_21985 : J / 2 ^ m ≤ X.compact_chart_density_gluing E h_loc_7724 v' - X.compact_chart_density_gluing E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, h_arg_863⟩ := exists_square_parameter_configuration N le_rfl
  have h_loc_4737 : X.PrimePowerFiberScaling e Ψ := he ▸ hΨ
  have height_linear_forms_le := h_arg_299 X E Ψ r e v' (-(J / (g + 1))) J (arithmetic_scale_of_bound_le h_le_2285 has_independent_restrictions h_loc_10555) h_loc_4737
    (separated_basis_data_mono h_loc_23269 h_loc_21429) (h_subset_23 Ψ h_loc_4737 hsub)
  have h_le_7135 : G h_loc_1138 ≤ G' g := h_ne_zero_938 ▸ h_loc_9611 7 (by norm_num)
  have hei_109 := (h_arg_9503 X E Φ h_loc_1138 (Fin r) v' J (arithmetic_scale_of_bound_le h_le_2285 (h_mem_2548 0) h_le_7135) (prime_power_fiber_scaling_mono hΦ (h_mem_2548 0))
    (separated_basis_data_mono h_loc_23269 (h_le_5253 0))).2.2.1
  set m := Nat.find hex
  have h_mem_2016 : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 h_loc_21209).trans h_le_8433 : (G r : ℝ) ≤ G' g).trans hJ'
  have h_loc_18445 : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have h_loc_3292 := (abs_le.mp hei_109).1
  have ht : 0 < J / 2 ^ m := by positivity
  have h_loc_6888 : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have projection_intertwines_matrix : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) h_le_949
  have hN' : (2 : ℝ) ^ m * (G h_loc_1138 + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G h_loc_1138 + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G h_loc_1138 + 1) * (J / 2 ^ m) = (G h_loc_1138 + 1) * J := by
    calc (2 : ℝ) ^ m * (G h_loc_1138 + 1) * (J / 2 ^ m) = (G h_loc_1138 + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G h_loc_1138 + 1) * J := by rw [h_loc_6888]
  linarith

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
