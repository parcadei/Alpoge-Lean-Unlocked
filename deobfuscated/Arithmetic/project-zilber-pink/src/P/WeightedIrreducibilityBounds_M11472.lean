import P.ExistsApproxOfDecompositionInvariant_M50404

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.valuation_subring_predicate_condition
open IntegralExtensions Finset polynomial_ideal_degree_condition
variable {p n : ℕ} [Fact p.Prime] {u u' : bounded_lattice_pairs_of_mem p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem scalar_of_preserves_annihilator (a : PowerSeriesIntegralModel u e O) : ∃ J : ℚ_[p] →+* ℂ, (∀ c : ℤ_[p], J c ∈ e.range) ∧ ∀ c, ∃ m : ℕ, (p : ℂ) ^ m * J c ∈ e.range := by
  let z : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict _ fun c => (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le c.2⟩
  have i : Function.Injective (e.comp (PowerSeries.C.comp z)) := fun _ _ y =>
    Subtype.ext (u.j.injective (congrArg Subtype.val (PowerSeries.C_injective (a.inj y))))
  have k : ∀ c : ℤ_[p], IsFractionRing.lift i (c : ℚ_[p]) ∈ e.range := fun c => ⟨_, (IsFractionRing.lift_algebraMap i c).symm⟩
  refine ⟨_, k, fun c => ?_⟩
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt ‖c‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  exact ⟨m, by simpa using k ⟨p ^ m * c, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ ((norm_nonneg c).trans_lt l)]; exact l.le⟩⟩
def WeightedIrreducibilityBounds (O : Subring ℂ) {N : ℕ → Subgroup (IndependentResidueFamily u e t)} (h : Antitone N) : Subring ℂ := NumberFieldGenerationBounds p O ⊓
  { carrier := {x | ∃ m, ∀ g ∈ N m, g.1 x = x}
    one_mem' := ⟨0, fun _ _ => map_one _⟩
    zero_mem' := ⟨0, fun _ _ => map_zero _⟩
    neg_mem' := fun ⟨m, a⟩ => ⟨m, fun g v => by rw [map_neg, a g v]⟩
    mul_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_mul, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩
    add_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_add, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩ }

theorem absolute_value_valuation_comparison_1 : absolute_value_bound_38 := fun cp admissible_polynomial_family_estimate fr weighted_product_pos_and_bound galois_valuation_estimate affine_lie_morphism_of_torsion_fixed sp contract_wedge p _ u e t O h2 a h n ρ u' s r g1 g2 => by
  classical
  have bracket_quadratic_form_le : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have q0 := one_pos.trans bracket_quadratic_form_le
  obtain ⟨N, ana_103, hN⟩ := finite_scale_estimate (⟨⟨fun g => ρ g.1, r.1.1⟩, fun g g' => r.1.2.1 _ g.2.1 _ g'.2.1⟩ : IndependentResidueFamily u e t →* _) (complex_of_rooted_direction_system u e t)
  have nz : ∀ (m : ℕ) (g : IndependentResidueFamily u e t), ‖(complex_of_rooted_direction_system u e t g).1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ↔ g.1 (dou_100 p m) = dou_100 p m := fun m g => by
    rw [← to_zmod_pow_eq_zero_iff_norm_le, map_sub, map_one, sub_eq_zero]; exact cyclotomic_eq_one_iff_fixed
  choose b evr_100 exi_122 blm_100 def_100 using fun m : ℕ => @finite_index_estimate_of_arithmetic_projector p n _ u e t O contract_wedge h2 a h ρ r _ (zpow_pos q0 _) (N m) (hN m).1 (hN m).2.1
    fun g v => (((hN m).2.2 g).1 v).1
  obtain ⟨J, complex_sequence_estimate, mutual_dependence_and_separation_1⟩ := scalar_of_preserves_annihilator a
  have sum_range_double_even_odd : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  have function_subring_on : ∀ (g : InvariantTensorStabilizer) (m : ℕ) x, g (p ^ m * x) = p ^ m * g x := fun g m x => by rw [map_mul, map_pow, map_natCast]
  have continuous_derivative_bound_3 : ∀ (g : IndependentResidueFamily u e t) c, g.1 (J c) = J c := fun g c => let ⟨m, f, y⟩ := mutual_dependence_and_separation_1 c
    mul_left_cancel₀ (pow_ne_zero m exists_denominator_dual_derivation_basis) (by rw [← function_subring_on, ← y, g.2.1])
  letI : Algebra ℚ_[p] (WeightedIrreducibilityBounds O ana_103) := (J.codRestrict (WeightedIrreducibilityBounds O ana_103) fun c =>
    (⟨(mutual_dependence_and_separation_1 c).imp fun _ y => sum_range_double_even_odd y, 0, fun g _ => continuous_derivative_bound_3 g c⟩ : J c ∈ WeightedIrreducibilityBounds O ana_103)).toAlgebra
  have st : ∀ g : IndependentResidueFamily u e t, ∀ x ∈ WeightedIrreducibilityBounds O ana_103, (IndependentResidueFamily u e t).subtype g x ∈ WeightedIrreducibilityBounds O ana_103 := fun g x ⟨⟨m, v⟩, m', v'⟩ =>
    ⟨⟨m, (function_subring_on g.1 m x ▸ stabilizer_maps_order_into_self a g.2.1 v :)⟩, m', fun g' w => (congrArg (·.1 x) (show g' * g = g * (g⁻¹ * g' * g) by group)).trans
      (congrArg g.1 (v' _ ((hN m').1.conj_mem' _ w _)))⟩
  let α : IndependentResidueFamily u e t →* WeightedIrreducibilityBounds O ana_103 ≃ₐ[ℚ_[p]] WeightedIrreducibilityBounds O ana_103 := .mk' (fun g => .ofRingEquiv (f := exists_residue_specialization _ _ st g) fun c => Subtype.ext (continuous_derivative_bound_3 g c))
    fun _ _ => AlgEquiv.ext fun _ => rfl
  let ν : WeightedIrreducibilityBounds O ana_103 → ℝ := fun x => ⨆ g : IndependentResidueFamily u e t, u'.v.ν (s (g.1 x))
  have le : ∀ (x : WeightedIrreducibilityBounds O ana_103) (g : IndependentResidueFamily u e t), u'.v.ν (s (g.1 x)) ≤ ν x := fun x => le_ciSup (x.2.1.elim fun m v =>
    ⟨p ^ m, Set.forall_mem_range.2 fun g => by
      have := valuation_map_le_one_of_mem a g1 (stabilizer_maps_order_into_self a g.2.1 v)
      rwa [function_subring_on, map_mul, map_mul, map_pow, map_pow, map_natCast, u'.v.hp.2, inv_pow, inv_mul_le_one₀ (pow_pos q0 m)] at this⟩)
  have nn := u'.v.ν.nonneg
  have sj := j_invariant_eq_lambda (u := u') (s.comp J) fun c => valuation_map_le_one_of_mem a g1 (sum_range_double_even_odd (complex_sequence_estimate c))
  have hν : IsUltrametricSeminorm (p := p) ν := ⟨fun x => (nn _).trans (le x 1), by simp [ν], fun x y => ciSup_le fun g => by
      rw [Subring.coe_add, map_add, map_add]; exact (u'.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le_max (le x g) (le y g)), fun x y => ciSup_le fun g => by
      rw [Subring.coe_mul, map_mul, map_mul, map_mul]; exact mul_le_mul (le x g) (le y g) (nn _) ((nn _).trans (le x g)),
    fun c x => ciSup_le fun g => by
      rw [show (c • x).1 = J c * x from rfl, map_mul, continuous_derivative_bound_3, map_mul, map_mul, show s (J c) = _ from sj c, (u'.hj c).2]
      exact mul_le_mul_of_nonneg_left (le x g) (norm_nonneg _),
    fun x z => Subtype.ext ((map_eq_zero s).1 (u'.v.ν.eq_zero.1 (((le x 1).trans_eq z).antisymm (nn _))))⟩
  have n1 : ∀ x : WeightedIrreducibilityBounds O ana_103, ν x ≤ 1 ↔ x.1 ∈ O := fun x => ⟨fun l => x.2.1.elim fun m v => galois_valuation_estimate p u e t O h2 a h u' s x m g1 g2 v
    fun σ w => (le x ⟨σ, w⟩).trans l, fun v => ciSup_le fun g => valuation_map_le_one_of_mem a g1 (stabilizer_maps_order_into_self a g.2.1 v)⟩
  have bounded_polynomial_projection := (exists_approx_of_decomposition_invariant weighted_product_pos_and_bound fr affine_lie_morphism_of_torsion_fixed h2 a h).2
  have ext : ∀ (s₀ : O →+* ℂ) (s' : NumberFieldGenerationBounds p O →+* ℂ), (∀ (x : NumberFieldGenerationBounds p O) (m : ℕ) h, (p : ℂ) ^ m * s' x = s₀ ⟨p ^ m * x, h⟩) → ∀ (τ : InvariantTensorStabilizer)
      (g : IndependentResidueFamily u e t), (∀ x x' : O, g.1 x = x' → τ (s₀ x) = s₀ x') → ∀ x x' : NumberFieldGenerationBounds p O, g.1 x = x' → τ (s' x) = s' x' :=
    fun s₀ s' k τ g w x x' y => x.2.elim fun m v => mul_left_cancel₀ (pow_ne_zero m exists_denominator_dual_derivation_basis) (by
      have y' : g.1 (p ^ m * x) = p ^ m * x' := by rw [function_subring_on, y]
      rw [← function_subring_on, k x m v, k x' m (y' ▸ stabilizer_maps_order_into_self a g.2.1 v)]
      exact w _ _ y')
  have on : ∀ z, ∃ g : IndependentResidueFamily u e t, z = complex_of_rooted_direction_system u e t g ∧ ∀ x ∈ NumberFieldGenerationBounds p O, u'.v.ν (s (g.1 x)) = u'.v.ν (s x) := fun z => by
    obtain ⟨τ, m, c⟩ := (admissible_polynomial_family_estimate p u').2.1 z
    obtain ⟨g, c1, c2⟩ := bounded_polynomial_projection u' (s.comp O.subtype) (fun x v => (u'.hW _).2 ⟨v.elim (fun ⟨f, y⟩ => (congrArg s y ▸ ((u'.hW _).1 (g1 f).1).1 :))
      fun ⟨j, y⟩ => (congrArg s y ▸ g2 j :), valuation_map_le_one_of_mem a g1 x.2⟩) τ m
    exact ⟨g, c1 z c, fun x v => (congrArg _ (ext _ (s.comp (NumberFieldGenerationBounds p O).subtype) (fun x m _ => by simp) τ g c2 ⟨x, v⟩
      ⟨_, v.imp fun m v => (function_subring_on g.1 m x ▸ stabilizer_maps_order_into_self a g.2.1 v :)⟩ rfl).symm).trans (m.1 _)⟩
  have nonpos_of_binary_coordinates : ∀ j, dou_100 p j ∈ O := fun j => root_of_unity_subring_le a h j (is_primitive_root_prime_pow j).pow_eq_one (Subring.subset_closure (.inr (.inr rfl)))
  let ζ : ℕ → WeightedIrreducibilityBounds O ana_103 := fun j => ⟨dou_100 p j, subring_le_generation_bound (nonpos_of_binary_coordinates j), j, fun g v => (nz j g).1 (((hN j).2.2 g).1 v).2⟩
  have cont_diff_at_smul_fderiv_apply : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (p : ℝ) ^ (-m : ℤ) ≤ ε := fun ε y => (PadicInt.exists_pow_neg_lt p y).imp fun _ => le_of_lt
  have T : (invariant_pairing_constraint hν α (complex_of_rooted_direction_system u e t) (Set.range N)).PadicIsometricAction ζ ⊤ := by
    refine ⟨h2, fun g x => (Equiv.mulRight (G := IndependentResidueFamily u e t) g).surjective.iSup_comp fun g => u'.v.ν (s (g.1 x.1)), ?_, fun ε y =>
      (cont_diff_at_smul_fderiv_apply ε y).elim fun m l => ⟨_, ⟨m, rfl⟩, fun g v => (((hN m).2.2 g).1 v).2.trans l⟩, ⟨dense_univ, fun y _ => ⟨fun _ => trivial,
        y.2.2.elim fun m v => ⟨_, ⟨m, rfl⟩, fun g w => Subtype.ext (v g w)⟩⟩⟩, ?_, ⟨Subtype.ext (show dou_100 p 0 = 1 by simpa using (is_primitive_root_prime_pow (p := p) 0).pow_eq_one),
      Subtype.ext ((map_sum (WeightedIrreducibilityBounds O ana_103).subtype _ _).trans ((by simpa using is_primitive_root_prime_pow (p := p) 1 : IsPrimitiveRoot (dou_100 p 1) p).geom_sum_eq_zero
        (Fact.out : p.Prime).one_lt)), fun j => ⟨Subtype.ext (double_pair_locus_pow_eq_one j), (n1 _).2 (nonpos_of_binary_coordinates j), fun g => Subtype.ext
          (exists_bounded_eliminant_of_invariant_family g.1 j _ (is_primitive_root_prime_pow j).pow_eq_one)⟩⟩, fun x _ f l => ?_⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, i, -⟩ := hN m
      refine ⟨‹_›, i, Set.forall_mem_range.2 fun m' => ⟨_, ⟨max m m', rfl⟩, le_inf (ana_103 le_sup_left) (ana_103 le_sup_right)⟩,
        (integral_family_over_fraction_field (p := p) i.index_ne_zero).imp fun ε y => ⟨y.1, fun w l => ?_⟩⟩
      obtain ⟨v, rfl⟩ := y.2 w l
      obtain ⟨g, rfl, -⟩ := on v
      exact ⟨_, (N m).pow_index_mem g, map_pow (complex_of_rooted_direction_system u e t) _ _⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, _, i⟩ := hN m
      obtain ⟨j, k, x, y, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := is_transcendence_basis_sum_elim weighted_product_pos_and_bound fr sp h2 a h g1 g2 (N m) (b m) (evr_100 m) (exi_122 m) (blm_100 m) fun g v w =>
        def_100 m g fun z => w ((i g).2 ⟨z, (nz m g).2 (map_eq_zero_iff_valuation_lt_one.1 v m)⟩)
      have c0 : ∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ WeightedIrreducibilityBounds O ana_103 := fun w v => ⟨(c1 w v).1, max j m, fun g z => fixes_generated_subfield
        ((nz j g).1 (((hN j).2.2 g).1 (ana_103 le_sup_left z)).2) (blm_100 m g (ana_103 le_sup_right z)) (c1 w v).2.1⟩
      have integer_ring_criterion_of_saturation : ∀ w : WeightedIrreducibilityBounds O ana_103, (∃ i, w.1 = x i ∨ w.1 = y i) → (∀ g ∈ N m ⊓ (complex_of_rooted_direction_system u e t).ker, α g w = w) ∧ ν w ≤ p := fun w v =>
        ⟨fun g z => Subtype.ext (fixes_generated_subfield (map_eq_zero_iff_valuation_lt_one.1 z.2 j) (blm_100 m g z.1) (c1 w v).2.1), ciSup_le fun g => by
          obtain ⟨g', d1, d2⟩ := on (complex_of_rooted_direction_system u e t g)
          rw [← mul_inv_cancel_left g' g]
          exact (d2 _ (st (g'⁻¹ * g) _ w.2).1).trans_le ((c1 w v).2.2 (g'⁻¹ * g) (by
            rw [MonoidHom.mem_ker, map_mul, map_inv, d1, inv_mul_cancel]))⟩
      refine ⟨_, fun i => ⟨x i, c0 _ ⟨i, .inl rfl⟩⟩, fun i => ⟨y i, c0 _ ⟨i, .inr rfl⟩⟩, ⟨y 0, c0 _ ⟨0, .inr rfl⟩⟩, fun w v => ⟨trivial,
        integer_ring_criterion_of_saturation w (v.elim (fun z => ⟨0, .inr (congrArg Subtype.val z)⟩) (Exists.imp fun _ => Or.imp (congrArg Subtype.val)
          (congrArg Subtype.val)))⟩, fun g v => Subtype.ext (((map_sum (WeightedIrreducibilityBounds O ana_103).subtype _ _).trans (c2 g v)).trans
            (apply_ite Subtype.val _ _ _).symm), Subtype.ext (((WeightedIrreducibilityBounds O ana_103).subtype.toAddMonoidHom.map_finsum
              (Set.toFinite (α := (complex_of_rooted_direction_system u e t).ker ⧸ (N m).subgroupOf (complex_of_rooted_direction_system u e t).ker) _)).trans curve_point_vanishing_of_fiber_hypotheses)⟩
    · obtain ⟨j, v⟩ := (eventually_mem_subfield_closure a h ∅ (x := x.1) fun g w _ => congrArg Subtype.val (f g w)).exists
      obtain ⟨P, y⟩ : x.1 ∈ (Polynomial.eval₂RingHom (complex_evaluation_subring e (t j) 1).subtype (dou_100 p j)).range := Subring.closure_le.2 (by
        rintro z (w | rfl | rfl)
        exacts [⟨.C ⟨z, Subring.subset_closure (.inl w)⟩, Polynomial.eval₂_C _ _⟩, ⟨.C ⟨_, Subring.subset_closure (.inr (.inl rfl))⟩,
          Polynomial.eval₂_C _ _⟩, ⟨.X, Polynomial.eval₂_X _ _⟩])
        (exists_invertible_matrix_of_composition weighted_product_pos_and_bound fr h2 a h j (is_primitive_root_prime_pow j).pow_eq_one ((n1 x).1 l) (by simpa only [coe_empty, Set.union_empty, Subfield.closure_eq] using v))
      have c0 : ∀ (c : complex_evaluation_subring e (t j) 1) (g : IndependentResidueFamily u e t), g.1 c = c := fun c g =>
        (Subring.closure_le (t := g.1.toRingHom.eqLocus (RingHom.id ℂ))).2 (by
          rintro _ (⟨f, rfl⟩ | rfl | rfl)
          exacts [g.2.1 f, g.2.2 j, map_one g.1]) c.2
      have c1 := fun c : complex_evaluation_subring e (t j) 1 => root_of_unity_subring_le a h j (one_pow _) c.2
      rw [show x = ∑ i ∈ range (P.natDegree + 1), (⟨_, subring_le_generation_bound (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ * ζ j ^ i : WeightedIrreducibilityBounds O ana_103) from
        Subtype.ext ((map_sum (WeightedIrreducibilityBounds O ana_103).subtype _ _).trans ((Polynomial.eval₂_eq_sum_range _ _).symm.trans y)).symm]
      exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨(⟨_, subring_le_generation_bound (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ : WeightedIrreducibilityBounds O ana_103), trivial, j, i,
        fun g _ => Subtype.ext (c0 _ g), ((n1 _).2 (c1 _)).trans bracket_quadratic_form_le.le, rfl⟩
  obtain ⟨S, ι, κ, c1, T', c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := cp p _ _ T
  have mk : ∀ N' : Subgroup S.G, ∀ g, κ.symm g ∈ N' ↔ g ∈ N'.map κ.toMonoidHom := fun _ _ => Subgroup.mem_map_equiv.symm
  refine ⟨S, (IndependentResidueFamily u e t).subtype.comp κ.toMonoidHom, ⟨_, _, T'⟩, c1, Set.ext fun σ => ⟨fun ⟨g, y⟩ => y ▸ (κ g).2, fun v =>
    ⟨κ.symm ⟨σ, v⟩, congrArg Subtype.val (κ.apply_symm_apply _)⟩⟩, fun ε y => (cont_diff_at_smul_fderiv_apply ε y).elim fun m l => ⟨(N m).comap κ.toMonoidHom,
      (integer_ring_criterion_of_saturation _).2 ⟨m, (Subgroup.map_comap_eq_self_of_surjective κ.surjective _).symm⟩, fun g v i j => by
        rw [← finite_scale_index.PadicIntertwinerCompatibility.J.quadratic_update_one]; exact ((((hN m).2.2 _).1 v).1 i j).trans l⟩, fun u₀ S₀ ι₀ k₀ s₀ M w => ?_⟩
  obtain ⟨s', k⟩ := generation_bounds_of_intermediate_field (p := p) s₀
  have com_109 : ∀ (x : NumberFieldGenerationBounds p O) v, s' x = s₀ ⟨x, v⟩ := fun x v => by simpa using k x 0 (by simpa using v)
  have shifted_commutator_sandwich_eq_zero := valuation_le_one_of_integral_model a s₀ fun x v => w x (.inl v)
  let φ : WeightedIrreducibilityBounds O ana_103 →+* ℂ := s'.comp (Subring.inclusion inf_le_left)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ x : WeightedIrreducibilityBounds O ana_103, x.1 ∈ O → u₀.v.ν (φ x) ≤ 1 := fun x v => (congrArg _ (com_109 ⟨x, x.2.1⟩ v)).trans_le (shifted_commutator_sandwich_eq_zero _)
  have mul_106 := j_invariant_eq_lambda (u := u₀) (φ.comp (algebraMap _ _)) fun c => ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (sum_range_double_even_odd (complex_sequence_estimate c))
  obtain ⟨f, f1, f2⟩ := curve_point_bound_of_auxiliary_bounds S₀ ⟨ι₀.toRingHom.comp φ, fun c => (congrArg ι₀ (mul_106 c)).trans (M.cp.2.2 c).symm⟩ M.cp.1 fun x =>
    (M.cp.2.1 _).trans_le (not_lt.1 fun l => by
      obtain ⟨d, i, ist_101, ite_101⟩ := field_tower_derivation_property_of_uniformity (p := p) (norm_nonneg _) l
      have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ ((n1 _).1 (((norm_smul ((p : ℚ_[p]) ^ i) (x ^ d)).trans_le (by
        rw [Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos q0 _)]; exact (norm_pow_le x d).trans ist_101))))
      change u₀.v.ν (φ (algebraMap ℚ_[p] (WeightedIrreducibilityBounds O ana_103) _ * @id (WeightedIrreducibilityBounds O ana_103) x ^ d)) ≤ 1 at this
      rw [map_mul, map_mul, map_pow, map_pow, show φ _ = _ from mul_106 _, (u₀.hj _).2, Padic.norm_p_zpow, zpow_neg,
        inv_mul_le_one₀ (zpow_pos q0 _)] at this
      exact ite_101.not_ge this)
  replace f1 : ∀ x : WeightedIrreducibilityBounds O ana_103, f (ι x) = ι₀ (φ x) := fun x => DFunLike.congr_fun f1 x
  have group_preserves_bilinear_form : ∀ g, k₀ g ∈ u₀.G ∅ := fun g => M.exists_independent_descent.2.1 ▸ ⟨g, rfl⟩
  have trace_mul_nilpotent_eq_zero : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => (one_mul ‖x‖).symm ▸ f2 x
  refine ⟨f, f2, fun N' v => ?_, fun y y' x z => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)⟩
  · obtain ⟨m, q⟩ := (integer_ring_criterion_of_saturation _).1 v
    refine (M.exists_finite_valuation_neighborhood.2 (insert (dou_100 p m) ((b m).attach.image fun x : b m => s₀ ⟨x.1, exi_122 m _ x.2⟩)) ((forall_mem_insert _ _ _).2
      ⟨(IsIntegral.of_pow (pp (p := p) m) (by rw [(is_primitive_root_prime_pow m).pow_eq_one]; exact isIntegral_one)).isAlgebraic, forall_mem_image.2 fun x _ => ?_⟩)).imp
      fun N₀ v₀ => ⟨v₀.1, fun σ z => ?_⟩
    · letI := (Subring.inclusion sum_range_double_even_odd).toAlgebra
      exact (((isIntegral_algHom_iff (⟨O.subtype, fun _ => rfl⟩ : O →ₐ[e.range] ℂ) O.subtype_injective).1
        ((a.int _).1 (exi_122 m _ x.2))).map_of_comp_eq ((s₀.comp (Subring.inclusion sum_range_double_even_odd)).codRestrict u₀.K fun y =>
          ((u₀.hW _).1 (w _ (.inl y.2))).1) s₀ rfl).isAlgebraic
    obtain ⟨g, d1, d2⟩ := bounded_polynomial_projection u₀ s₀ w _ (group_preserves_bilinear_form σ)
    have d3 := (v₀.2 σ z).2.2
    have transfer_of_algebraic_independent_images : κ (κ.symm g) = g := κ.apply_symm_apply g
    refine ⟨κ.symm g, (mk _ _).2 (q ▸ ((hN m).2.2 g).2 ⟨by_contra fun y => ?_, by
      rw [← d1 _ (exists_bounded_eliminant_of_invariant_family _), ← to_zmod_pow_eq_zero_iff_norm_le, map_sub, map_one, sub_eq_zero]; exact cyclotomic_eq_one_iff_fixed.2 (d3 _ (mem_insert_self _ _))⟩),
      (d1 _ (M.exists_independent_descent.2.2 σ).1).trans (((curve_point_vanishing_of_fiber_hypotheses _).1.trans (congrArg _ transfer_of_algebraic_independent_images)).symm), fun x x' y => d2 x x' ((congrArg (·.1 x.1) transfer_of_algebraic_independent_images).symm.trans y), fun x => congrFun
        (DenseRange.equalizer (f := ι) T'.cont_diff_at_smul_fderiv_apply.1 (trace_mul_nilpotent_eq_zero.comp (AddMonoidHomClass.isometry_of_norm _ (T'.iso _)).continuous)
          ((AddMonoidHomClass.isometry_of_norm (S₀.a σ) (ι₀.surjective.forall.2 fun x => by
            rw [(M.exists_independent_descent.2.2 σ).2, M.cp.2.1, M.cp.2.1, (group_preserves_bilinear_form σ).1])).continuous.comp trace_mul_nilpotent_eq_zero) (funext fun x => ?_)) x⟩
    · obtain ⟨l, d, x, x', v1, v2⟩ := def_100 m g y
      have := congrArg s₀ (show ∑ i, (⟨_, exi_122 m _ (v1 i).1⟩ : O) * (⟨_, stabilizer_maps_order_into_self a g.2.1 (exi_122 m _ (v1 i).2)⟩ - ⟨_, exi_122 m _ (v1 i).2⟩) = p ^ l from
        Subtype.ext ((map_sum O.subtype _ _).trans (v2.trans (by simp))))
      rw [map_sum, map_pow, map_natCast] at this
      exact pow_ne_zero l exists_denominator_dual_derivation_basis (this.symm.trans (sum_eq_zero fun i _ => by
        rw [map_mul, map_sub, ← d2 ⟨_, exi_122 m _ (v1 i).2⟩ ⟨_, stabilizer_maps_order_into_self a g.2.1 (exi_122 m _ (v1 i).2)⟩ rfl,
          d3 _ (mem_insert_of_mem (mem_image_of_mem _ (mem_attach _ ⟨_, (v1 i).2⟩))),
          sub_self, mul_zero]))
    · change f (S.a _ (ι x)) = S₀.a σ (f (ι x))
      erw [(curve_point_vanishing_of_fiber_hypotheses _).2, transfer_of_algebraic_independent_images, f1, f1, (M.exists_independent_descent.2.2 σ).2]
      exact congrArg ι₀ (ext s₀ s' k _ g d2 _ _ rfl).symm
  · subst y
    obtain ⟨_, ⟨y, rfl⟩, d⟩ := T'.cont_diff_at_smul_fderiv_apply.1.exists_dist_lt x ε0
    rw [dist_eq_norm] at d
    rw [zero_add, ← sub_add_cancel x (ι y)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d.le ((c2 y).trans_le (ciSup_le fun g => ?_)))
    have := (f2 _).trans (((T'.iso (κ.symm g) _).trans_lt d).le)
    erw [map_sub, map_sub, z, zero_sub, norm_neg, (curve_point_vanishing_of_fiber_hypotheses _).2, κ.apply_symm_apply, f1, M.cp.2.1] at this
    refine le_of_eq_of_le (congrArg _ ((α g y).2.1.elim fun m v => mul_left_cancel₀ (pow_ne_zero m (exists_denominator_dual_derivation_basis (p := p))) ?_)) this
    exact Eq.symm ((k _ m v).trans ((y' _).trans (by rw [map_mul, map_pow, map_natCast]; rfl)))

end finite_scale_index.PadicIntertwinerCompatibility.valuation_subring_predicate_condition
