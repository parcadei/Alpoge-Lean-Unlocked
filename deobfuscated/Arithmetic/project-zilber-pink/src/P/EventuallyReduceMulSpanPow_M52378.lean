import P.LinearFactorPowDvdOfWeightGap_M12222
import P.ExistsCommonCoordinateIndexing_M27992

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
open Matrix valuative_approximation RootCorootAxioms
open L (SurjectiveParabolicLieEndomorphism ad_mul_vec_eq_neg_swap ad_neg_2)

theorem exists_common_coordinate_indexing {Γ α : Type} [Group Γ] (P : Subgroup Γ) (φ : Γ → α) {N : ℕ} (h : (Set.range φ).encard ≤ N)
    (q : ∀ g g', φ g = φ g' → g⁻¹ * g' ∈ P) : P.index ≠ 0 ∧ P.index ≤ N := by
  have f : Function.Injective fun x : Γ ⧸ P => (⟨φ x.out, _, rfl⟩ : Set.range φ) := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 (q _ _ (congrArg Subtype.val e))
  have a := Set.finite_of_encard_le_coe h
  have := a.to_subtype
  have := Finite.of_injective _ f
  rw [← a.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at h
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans h⟩
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K} {a h x y : complex_coordinate_condition n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : transform_compatible n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (complex_coordinate_condition n K)}
theorem ad_mem_graded_sum (p : x ∈ lo L h 0) (q : y ∈ lo L h i) : ad L K x *ᵥ y ∈ lo L h i :=
  le_mul_of_difference_bound ((lo L h i).comap (ad L K x).mulVecLin) (fun j l y q => show ad L K x *ᵥ y ∈ lo L h i by
    rw [ad_mul_vec_eq_neg_swap]
    exact neg_mem (le_mul_of_difference_bound ((lo L h i).comap (ad L K y).mulVecLin) (fun k l' x p => mem_lo_of_mem_wt_of_le (by omega) (Adj_101.mul_vec_mem_of_weight_add q p)) p)) q
theorem exists_uniform_adjoint_residual_bound (g : GL (Fin n) K) (y : complex_coordinate_condition n K) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
theorem poly_prime_of_valuation_test (g : GL (Fin n) K) (y : complex_coordinate_condition n K) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := exists_uniform_adjoint_residual_bound g⁻¹ y
theorem exists_bounded_conjugate_cocharacter (g u : GL (Fin n) K) (y : complex_coordinate_condition n K) : (g * u).1 *ᵥ y = g.1 *ᵥ u.1 *ᵥ y := (mulVec_mulVec _ _ _).symm
theorem mul_vec_mem_weight_space_iff (m : g ∈ G L K) : g.1 *ᵥ y ∈ wt L (g.1 *ᵥ h) i ↔ y ∈ wt L h i :=
  ⟨fun p => by simpa only [exists_uniform_adjoint_residual_bound] using Adj_101.mul_vec_mem_weight ((Adj_101.mem_weight_space_iff.1 (inv_mem m)).1 _) p, Adj_101.mul_vec_mem_weight ((Adj_101.mem_weight_space_iff.1 m).1 h)⟩
theorem lower_weight_mem_action_iff (m : g ∈ G L K) : g.1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i :=
  ⟨fun p => by simpa only [exists_uniform_adjoint_residual_bound] using intertwiner_maps_lower_weight_space ((Adj_101.mem_weight_space_iff.1 (inv_mem m)).1 _) p, intertwiner_maps_lower_weight_space ((Adj_101.mem_weight_space_iff.1 m).1 h)⟩
theorem integral_realization_mul_vec (m : g ∈ G L K) (z : IntegralMatrixRealization L c h) : IntegralMatrixRealization L c (g.1 *ᵥ h) := top_unique fun y _ => poly_prime_of_valuation_test g y ▸
  Adj_101.integral_realization_induction z (g.1 *ᵥ · ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i) (by simp) (fun x y p q => by
    simpa only [mulVec_add] using add_mem p q) (fun j l y p => le_biSup (wt L _) l ((mul_vec_mem_weight_space_iff m).2 p)) _
theorem integral_matrix_realization_neg_2 (z : IntegralMatrixRealization L c h) : IntegralMatrixRealization L c (-h) := top_unique fun y _ => Adj_101.integral_realization_induction z (· ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (-h) i)
  (zero_mem _) (fun _ _ => add_mem) (fun j l y p => le_biSup (wt L _) (show -j ∈ Set.Icc (-c : ℤ) c from ⟨neg_le_neg l.2, neg_le.1 l.1⟩)
    (fixed_or_fixed_iff_ad_eigenvalue.2 (by rw [ad_neg_2, neg_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 p, Int.cast_neg, neg_smul]))) y
theorem arithmetic_family_action_bounds (p : 0 ≤ r) (m : g ∈ bounded_linear_family L v r) {s : ℝ} (q : 0 ≤ s) (w : Ari_100 v s x) : Ari_100 v s (g.1 *ᵥ x) ∧ Ari_100 v (r * s) (x - g.1 *ᵥ x) := by
  obtain ⟨-, m1, dot_product_singleton_words⟩ := (ModularMatrix_2.mem_congruence_subgroup_iff_1 p).1 m
  refine ⟨one_mul s ▸ m1.1.exi_110 w one_pos.le q, ?_⟩
  have := (ModularMatrix_2.separating_coordinates_neg dot_product_singleton_words).exi_110 w p q
  rwa [neg_sub, sub_mulVec, one_mulVec] at this
def lie_subspace_stabilizer (L : IntegralLieBracket n) (V : Submodule K (complex_coordinate_condition n K)) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | ∀ y ∈ V, g *ᵥ y ∈ V},
  fun a b y m => by rw [← mulVec_mulVec]; exact a _ (b y m)⟩, fun y m => by rwa [one_mulVec]⟩
variable [CharZero K]
theorem evr_100 (ok : AffineRelationSystem L v c b) : 1 ≤ b ∧ (scaled_mul_mem_filtration L K).det ≠ 0 ∧ ∀ k, AffineRelationSystem L v c (b ^ (k + 1)) := by
  have p := v.ν.nonneg ((2 * c).factorial * (scaled_mul_mem_filtration L K).det)
  have : v.ν ((2 * c).factorial * (scaled_mul_mem_filtration L K).det) ≤ 1 := Adj_101.abs_le_one_of_is_integral ((isIntegral_natCast _).mul
    (IsIntegral.det fun _ _ => isIntegral_intCast _))
  have o : 1 ≤ b := ok.2.trans (mul_le_of_le_one_right (le_of_not_gt fun w => by nlinarith [ok.2]) this)
  exact ⟨o, fun z => by have := ok.2; rw [z, mul_zero, map_zero, mul_zero] at this; exact this.not_gt one_pos, fun k =>
    ⟨ok.1, ok.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o k.succ_ne_zero) p)⟩⟩
theorem preserves_weight_filtration (p : PeriodIsogenyData L v c V (-a) r u) (q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) : ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i := by
  obtain ⟨s, -, rfl, p⟩ := p
  refine List.prod_induction (fun u : GL (Fin n) K => ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i) (fun g u a b y m => by
    rw [exists_bounded_conjugate_cocharacter]; exact a _ (b y m)) (fun y m => by rwa [Units.val_one, one_mulVec]) fun g m y w => ?_
  obtain ⟨x, m, -, -, e⟩ := p g m
  rw [e, IsNilpotent.exp, sum_mulVec]
  have : ∀ k, (ad L K x ^ k) *ᵥ y ∈ lo L h i := fun k => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k t => rw [pow_succ', ← mulVec_mulVec]; exact ad_mem_graded_sum (q x m.1 (neg_neg a ▸ m.2)) t
  exact sum_mem fun k _ => by rw [smul_mulVec]; exact Submodule.smul_of_tower_mem _ _ (this k)

omit [CharZero K] in
theorem ad_mul_vec_eq_zero_1 (mollify_support_and_fderiv : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) (s : g ∈ lie_subspace_stabilizer L V) (p : y ∈ V) (q : y ∈ wt L (g.1 *ᵥ a) 0) :
    ad L K (g.1 *ᵥ h) *ᵥ y = 0 := by
  rw [← poly_prime_of_valuation_test g y, mul_vec_mem_weight_space_iff s.1] at q
  have := fixed_or_fixed_iff_ad_eigenvalue.1 ((mul_vec_mem_weight_space_iff s.1).2 (mollify_support_and_fderiv (g⁻¹.1 *ᵥ y) (s.2.2 y p) q))
  rwa [poly_prime_of_valuation_test, Int.cast_zero, zero_smul] at this
variable (L v V a h r) in
def integral_matrix_relation_1 (u u' : GL (Fin n) K) : Prop := u ∈ bounded_linear_family L v r ∧ u * u' ∈ lie_subspace_stabilizer L V ∧ ∀ m ∈ lie_subspace_stabilizer L V, m.1 *ᵥ a = a →
  ∀ i y, (u' * m).1 *ᵥ y ∈ lo L (m.1 *ᵥ h) i ↔ y ∈ lo L h i
theorem eventually_residue_span_bound (mollify_support_and_fderiv : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) (p : PeriodIsogenyData L v c V (-a) b u) (p' : PeriodIsogenyData L v c V (-a) b u⁻¹) (s : g ∈ lie_subspace_stabilizer L V)
    (f : g.1 *ᵥ a = a) : (u * g).1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i := by
  have q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L (g.1 *ᵥ h) 0 := fun y p q => by
    rw [← poly_prime_of_valuation_test g y, ← f, lower_weight_mem_action_iff s.1] at q
    rw [← poly_prime_of_valuation_test g y, lower_weight_mem_action_iff s.1]
    exact mollify_support_and_fderiv _ (s.2.2 y p) q
  rw [exists_bounded_conjugate_cocharacter, ← lower_weight_mem_action_iff (y := y) s.1]
  exact ⟨fun w => by simpa only [exists_uniform_adjoint_residual_bound] using preserves_weight_filtration p' q _ w, preserves_weight_filtration p q _⟩
theorem rel (fin : differential_integrality_1) (d : (scaled_mul_mem_filtration L K).det ≠ 0) (tendsto_inv_pow_at_top_zero : 0 < r) (z : IntegralMatrixRealization L c h) (hV : h ∈ V) (ha : h ∈ wt L a 0)
    (mollify_support_and_fderiv : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) {𝒜 : Subgroup (GL (Fin n) K)} (is : 𝒜 ≤ bounded_linear_family L v 1) (sV : 𝒜 ≤ lie_subspace_stabilizer L V)
    (Q : ∀ g : 𝒜, ∃ u u', integral_matrix_relation_1 L v a h r V u u' ∧ g.1.1 *ᵥ a = (u * u').1 *ᵥ a) :
    (preserves_product_and_polynomial L v h r).relIndex 𝒜 ≠ 0 ∧ (preserves_product_and_polynomial L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n := by
  choose w w' p q using Q
  have s : ∀ g : 𝒜, (w g * w' g)⁻¹ * g ∈ lie_subspace_stabilizer L V ∧ ((w g * w' g)⁻¹ * g).1 *ᵥ a = a := fun g =>
    ⟨mul_mem (inv_mem (p g).2.1) (sV g.2), by rw [exists_bounded_conjugate_cocharacter, q, exists_uniform_adjoint_residual_bound]⟩
  have f : ∀ g g' : 𝒜, ((w g * w' g)⁻¹ * g).1 *ᵥ h = ((w g' * w' g')⁻¹ * g').1 *ᵥ h → SeparatingLevelCoordinates v 1 (g.1⁻¹ * g').1 ∧ ∀ i, ∀ x ∈ lo L h i,
      ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (|r| * s) ((g.1⁻¹ * g').1 *ᵥ x - y) := fun g g' e =>
    ⟨(is (g⁻¹ * g').2).2.1.1, fun i x m t t0 l => by
      have a1 := arithmetic_family_action_bounds tendsto_inv_pow_at_top_zero.le (mul_mem (p g).1 (inv_mem (p g').1)) t0 (arithmetic_family_action_bounds one_pos.le (is g'.2) t0 l).1
      have a2 := fun y t t0 l => (arithmetic_family_action_bounds (x := y) (s := t) one_pos.le (is (inv_mem g.2)) t0 l).1
      refine ⟨_, ((p g).2.2 _ (s g).1 (s g).2 i _).1 ?_, a2 _ _ t0 a1.1, ?_⟩
      · rw [e, ← exists_bounded_conjugate_cocharacter, ← exists_bounded_conjugate_cocharacter, ← exists_bounded_conjugate_cocharacter, show w' g * ((w g * w' g)⁻¹ * g) * g.1⁻¹ * (w g * (w g')⁻¹) * g' =
          w' g' * ((w g' * w' g')⁻¹ * g') by group]
        exact ((p g').2.2 _ (s g').1 (s g').2 i _).2 m
      · rw [abs_of_pos tendsto_inv_pow_at_top_zero, exists_bounded_conjugate_cocharacter, ← mulVec_sub]
        exact a2 _ _ (by positivity) a1.2⟩
  refine exists_common_coordinate_indexing _ (fun g : 𝒜 => ((w g * w' g)⁻¹ * g).1 *ᵥ h) (fin n L K c _ d ?_) fun g g' e => ⟨f g g' e, f g' g e.symm⟩
  rintro _ ⟨g, rfl⟩
  refine ⟨integral_realization_mul_vec (s g).1.1 z, ?_⟩
  rintro _ ⟨g', rfl⟩
  refine ad_mul_vec_eq_zero_1 mollify_support_and_fderiv (s g).1 ((s g').1.2.1 h hV) ?_
  rw [(s g).2]
  exact (congrArg (fun a => _ ∈ wt L a 0) (s g').2).mp ((mul_vec_mem_weight_space_iff (s g').1.1).2 ha)

theorem cont_diff_and_polynomial_of_linear_generators (p1 : number_field_scalar_condition_1) (dom : local_conjugate_weight_compatibility) (un : polynomial_scale_condition_1) (fin : differential_integrality_1) (adjoin_image_eq_top_of_base_change : uniform_transform_bound_3) (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) (quadratic_form_eq_neg_trace : differential_regularity) : field_valuation_hypothesis := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, adjoin_image_eq_top_of_base_change⟩ := adjoin_image_eq_top_of_base_change c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, quadratic_form_le_of_weight_bound⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨exi_122, d, ok⟩ := evr_100 pd.ok.1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ exi_122
  obtain ⟨a, r, sp, tendsto_inv_pow_at_top_zero, rc, ⟨a', h_loc_5229, Q⟩, RationalGradedStabilizer⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_left _ _)).trans_lt l)
  have la := monomial_circuit_antitone ((adjoin_image_eq_top_of_base_change L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (exists_uniform_valuation_bound_of_is_algebraic (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace quadratic_form_le_of_weight_bound := (quadratic_form_le_of_weight_bound n L K v b pd.ok.1).1
  have cont_diff_at_smul_fderiv_apply := pd.zero_free_polydisc_iff_ring_bifiltration.1.1
  obtain ⟨h, x, E, F, B, sum_vanishes_iff_on_uniqueness_sets, mollify_support_and_fderiv⟩ := dom c (by omega) L K T R e μ a d cont_diff_at_smul_fderiv_apply pd.zero_free_polydisc_iff_ring_bifiltration.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (quadratic_form_eq_neg_trace n n' L L' K T' R' e e' ψ d (evr_100 pd.ok.2).2.1 pd.zero_free_polydisc_iff_ring_bifiltration.1 pd.zero_free_polydisc_iff_ring_bifiltration.2.2).2.2
  replace hy : IrreducibleChartCriterion R' e := ⟨cont_diff_at_smul_fderiv_apply, pd.zero_free_polydisc_iff_ring_bifiltration.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 adjoin_image_eq_top_of_base_change dom
  have mem_range_iff_mul_vec_eq : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (mem_range_iff_mul_vec_eq _).2 (exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply ((mem_range_iff_mul_vec_eq x).1 p) ((mem_range_iff_mul_vec_eq y).1 q))
  have weighted_basis_element := (mem_range_iff_mul_vec_eq a).2 sp.2.2.1
  have hV := (mem_range_iff_mul_vec_eq h).2 sum_vanishes_iff_on_uniqueness_sets.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have family_projection_1 : 0 < ρ := by rw [hρ]; positivity
  have h_cont_107 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have h_loc_7310 : ρ ≤ 1 := by
    by_contra! w
    exact (h_cont_107.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (mollify_support_and_fderiv 0 y q ((mem_range_iff_mul_vec_eq y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (mem_range_iff_mul_vec_eq y).1 p ▸ le_mul_of_difference_bound ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (mollify_support_and_fderiv k _ (Adj_101.mul_vec_mem_weight (cont_diff_at_smul_fderiv_apply.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1])).2 (by omega)) q
  have key : ∀ u u', PeriodIsogenyData L v c V a r u → PeriodIsogenyData L v c V (-a) (b ^ C₁) u' → integral_matrix_relation_1 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub weighted_basis_element tendsto_inv_pow_at_top_zero.le ((le_mul_of_one_le_left tendsto_inv_pow_at_top_zero.le (one_le_pow₀ (one_le_pow₀ exi_122))).trans
      (hρ.ge.trans (h_loc_7310.trans (one_le_pow₀ exi_122))))).2
    have U' := (un (-a) _ (integral_matrix_realization_neg_2 sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem weighted_basis_element) (by positivity)
      (exists_uniform_valuation_bound_of_is_algebraic (k := C₁) (by omega))).2
    have w : ∀ u, PeriodIsogenyData L v c V a r u → SeparatingLevelCoordinates v 1 u.1 := fun u p => by
      simpa using (log_sup_difference_estimate (U u p).2.1 (hρ.ge.trans h_loc_7310)).add separating_identity
    exact ⟨(ModularMatrix_2.mem_congruence_subgroup_iff_1 family_projection_1.le).2 ⟨quadratic_form_le_of_weight_bound (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨quadratic_form_le_of_weight_bound (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨quadratic_form_le_of_weight_bound (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => eventually_residue_span_bound d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := key u u' p p'
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ad_mul_vec_eq_inclusion_mul_ad_mul_projection 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have common_divisor_coordinates := (mem_range_iff_mul_vec_eq _).1 (mul_106.2.1 h hV)
  have scaled_product_le_scaled_sq : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← poly_prime_of_valuation_test u' y, ← exists_bounded_conjugate_cocharacter, lower_weight_mem_action_iff mul_106.1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨sum_vanishes_iff_on_uniqueness_sets.ty, sum_vanishes_iff_on_uniqueness_sets.mem, pow_mul_mem_of_span_mul_le R' T' (R'.dec _).1 fun k o => (o ?_).elim, common_divisor_coordinates,
    fun z => sum_vanishes_iff_on_uniqueness_sets.w.2.2.1 (by rw [← exists_uniform_adjoint_residual_bound (u * u') h, z, mulVec_zero]), integral_realization_mul_vec mul_106.1 sum_vanishes_iff_on_uniqueness_sets.w.2.2.2⟩, family_projection_1, h_cont_107, fun i =>
    ⟨fun y m s p q => ⟨_, (scaled_product_le_scaled_sq i _).1 ((poly_prime_of_valuation_test u y).symm ▸ m), arithmetic_family_action_bounds family_projection_1.le (inv_mem shifted_commutator_sandwich_eq_zero) p q⟩,
      fun y m s p q => ⟨_, (scaled_product_le_scaled_sq i y).2 m, arithmetic_family_action_bounds family_projection_1.le shifted_commutator_sandwich_eq_zero p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.definable_coordinate_bounds common_divisor_coordinates o
    have := theta_polynomial_criterion R' (eq_zero_of_forall_lie_eq_zero R' k) k ((u * u').1 *ᵥ h)
    rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_zero_1 (y := R'.c k) d0 mul_106 ((mem_range_iff_mul_vec_eq _).2 (exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply w (hy.polynomial_family_relation_of_det_bound k w).1)) (wei_121 R' h_loc_5229 (eq_zero_of_forall_lie_eq_zero R' k)), neg_zero, mulVec_zero, exists_rescaled_parameter_bounds, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (mem_range_iff_mul_vec_eq _).2 (by
    rw [mulVec_mulVec, Adj_101.mem_centralizer_singleton_iff_1.1 (is.1 m).2, ← mulVec_mulVec, (mem_range_iff_mul_vec_eq y).1 p])
  exact rel fin d family_projection_1 sum_vanishes_iff_on_uniqueness_sets.w.2.2.2 hV (wei_121 R sp.1 sum_vanishes_iff_on_uniqueness_sets.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := RationalGradedStabilizer 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
