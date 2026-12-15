import P.ExistsRingMapsWithNilpotentImages_M44651
import P.DistLeOfRareResidueError_M26373

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem structure_map_mem_centralizer (inj : ratio_data_of_finite_fiber_images) : intermediate_field_valuation_condition_10 := by
  intro T m V p G x I τ c
  haveI := NoZeroDivisors.to_isDomain (ZeroFreePolydisc T (IsLocalRing.ResidueField V))
  let r := (dist_le_of_rare_residue_error V _).comp (τ.toRingHom.restrict ((integral_power_series_subring V _).comap τ.toRingHom) (integral_power_series_subring V _) fun _ h => h)
  haveI := RingHom.ker_isPrime r
  obtain ⟨w, h⟩ := exists_alg_closed_valuation_extension (f := T.ι.comp (Subring.subtype _)) (local_inclusion_injective.comp Subtype.val_injective) (RingHom.ker r)
  have k : ∀ f, CompatibleRingLift V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ WeightedIrreducibilityBounds V (τ f)) := fun f a =>
    (h ⟨f, mem_iff_compatible_ring_lift.2 a⟩).imp_right fun e => e.trans (reduced_pullback_finite_type _)
  exact ⟨w, fun a => have := (inj T m V p G x).2 I τ c a; (k _ this.1).imp_right fun e => e.trans this.2, k⟩
section
variable {R B L : Type} [CommRing R] [CommRing B] [CommRing L] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
include h
theorem derivation_mem_of_is_algebraic (W : Subring L) (φ : B →+* L) (k : ∀ b, φ b ∈ W) (δ : B →+ L) (l : ∀ x y, δ (x * y) - (φ x * δ y + φ y * δ x) ∈ W)
    (z : ∀ x, δ (f x) ∈ W) (b : B) : ∃ N : ℕ, φ (f s ^ N) * δ b ∈ W := by
  let := Module.compHom (L ⧸ (1 : Submodule W L)) (φ.codRestrict W k)
  have e : ∀ y : L, y ∈ (1 : Submodule W L) ↔ y ∈ W := fun y => Submodule.mem_one.trans ⟨fun ⟨t, q⟩ => q ▸ t.2, fun q => ⟨⟨y, q⟩, rfl⟩⟩
  exact (derivation_of_leibniz_1 f _ (etale_comp_localization_of_away_map h).formallyUnramified ((1 : Submodule W L).mkQ.toAddMonoidHom.comp δ)
    (fun x y => (Submodule.Quotient.eq _).2 ((e _).2 (l x y))) (fun x => (Submodule.Quotient.mk_eq_zero _).2 ((e _).2 (z x))) b).imp
    fun N q => (e _).1 ((Submodule.Quotient.mk_eq_zero _).1 q)
theorem eq_of_congruent_maps_of_unit [IsDomain L] {𝔪 : Ideal L} (n : 𝔪 ≠ ⊤) {a b : B →+* L} (e : ∀ y, a (f y) = b (f y)) (u1 : IsUnit (a (f s)))
    (d : ∀ y, a y - b y ∈ 𝔪) : a = b := by
  have mem_subfield_of_algebraic_sequence : IsUnit (b (f s)) := e s ▸ u1
  have := ring_hom_ext_of_congruent (etale_comp_localization_of_away_map h) _ n (IsLocalization.Away.lift (f s) u1) (IsLocalization.Away.lift (f s) mem_subfield_of_algebraic_sequence) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext e) fun y => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers (f s)) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun y => Ideal.Quotient.eq.2 (d y))) y)
  rw [← IsLocalization.Away.lift_comp (S := Localization.Away (f s)) (f s) u1, this, IsLocalization.Away.lift_comp]
end
theorem valuation_lift_of_unit_constant {R B σ : Type} [CommRing R] [CommRing B] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
    (τ : B →+* MvPowerSeries σ ℂ) (k : ∀ b, constantCoeff (τ b) ∈ V) (u : V.valuation (constantCoeff (τ (f s))) = 1)
    (z : ∀ a, CompatibleRingLift V (τ (f a))) (b : B) (μ : σ →₀ ℕ) : coeff μ (τ b) ∈ V := by
  induction μ using WellFoundedLT.induction generalizing b with
  | ind μ ih =>
    obtain rfl | mu_ne_zero := eq_or_ne μ 0
    · exact k b
    obtain ⟨N, q⟩ := derivation_mem_of_is_algebraic h V.toSubring (constantCoeff.comp τ) k (.mk' (fun f => coeff μ (τ f)) fun f g => by rw [map_add, map_add])
      (fun f g => by
        have := coeff_mul_sub_extremes_mem V.toSubring.toAddSubgroup (τ f) (τ g) mu_ne_zero fun a s b t => V.toSubring.mul_mem (ih a s f) (ih b t g)
        rwa [← map_mul, sub_sub] at this) (fun a => z a μ) b
    rw [map_pow] at q
    replace q : constantCoeff (τ (f s)) ^ N * coeff μ (τ b) ∈ V := q
    rwa [← V.valuation_le_one_iff, map_mul, map_pow, u, one_pow, one_mul, V.valuation_le_one_iff] at q
theorem filtration_inf_bound {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : (Subring.inclusion l a).1 = a.1 := rfl
theorem compatible_lift_of_mem_subring (inj : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (e : m.SplitInvariantFrame V A) (c : valuation_relation_condition m V x I τ) {f : T.R} (r : f ∈ m.B V A) : CompatibleRingLift V (τ f) := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.1.2
  obtain ⟨θ, q⟩ : ∃ θ : m.B V A →+* ZeroFreePolydisc T ℂ, ∀ b, θ b = τ b.1 := ⟨τ.toRingHom.comp (m.B V A).subtype, fun _ => rfl⟩
  have := valuation_lift_of_unit_constant (e d k ⟨_, m.mem_submonoid_of_conjugate_period_lattice V d⟩ rfl).1 θ (fun b => by rw [q, c.2.2.1]; exact eval_mem_of_generators_mem c.1.1 b.2)
    (by rw [q, c.2.2.1, filtration_inf_bound]; exact u) (fun a => by rw [q, filtration_inf_bound]; exact ((inj T m V p G x).2 I τ c a).1) ⟨f, r⟩
  rwa [q] at this
theorem ideal_condition_of_analytic_extension (inj : ratio_data_of_finite_fiber_images) : differential_height_valuation_condition := by
  refine fun T m V p G A _ _ e => ⟨fun x I τ c f r => compatible_lift_of_mem_subring inj G e c r, ?_⟩
  rintro L _ _ 𝔪 a b n h ⟨c, k, u⟩ d
  obtain ⟨l, e⟩ := e
  exact eq_of_congruent_maps_of_unit (e c k ⟨_, m.mem_submonoid_of_conjugate_period_lattice V c⟩ rfl).1 n (fun y => h _ (by rw [filtration_inf_bound]; exact y.2)) (u _ (filtration_inf_bound l _)) d
def det_rename_update_eq_update_row (A : Subgroup T.G) : Subring (T.G → T.R) where
  carrier := {φ | ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (a b : ι → T.R), (∀ i, a i ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ b i ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ T.ideal_tuple_condition (d i) (a i)) ∧
    ∀ γ, ∑ i, a i * T.ρ γ (b i) = φ γ}
  mul_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι × ι', inferInstance, fun i => d i.1 + d' i.2,
    fun i => a i.1 * a' i.2, fun i => b i.1 * b' i.2, fun i => ⟨(ThetaLevelHypotheses A).mul_mem (h _).1 (h' _).1, (ThetaLevelHypotheses A).mul_mem (h _).2.1 (h' _).2.1,
      total_degree_mul_le_of_add_le (h _).2.2 (h' _).2.2⟩, fun γ => by
      rw [Pi.mul_apply, ← e, ← e', Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp only [map_mul, mul_mul_mul_comm]⟩
  one_mem' := ⟨Unit, inferInstance, 0, 1, 1, fun _ => ⟨(ThetaLevelHypotheses A).one_mem, (ThetaLevelHypotheses A).one_mem, fun _ _ => by simp⟩, by simp⟩
  add_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι ⊕ ι', inferInstance, Sum.elim d d', Sum.elim a a',
    Sum.elim b b', Sum.forall.2 ⟨h, h'⟩, fun γ => by simp [e, e']⟩
  zero_mem' := ⟨Empty, inferInstance, 0, 0, 0, (·.elim), by simp⟩
  neg_mem' := fun ⟨ι, _, d, a, b, h, e⟩ => ⟨ι, inferInstance, d, a, -b, fun i => ⟨(h i).1, (ThetaLevelHypotheses A).neg_mem (h i).2.1, (h i).2.2⟩,
    fun γ => by simp [← e]⟩
theorem exists_intermediate_degree_dvd : valuation_subextension_condition_1 := by
  intro T m A l c k
  replace l := arithmetic_function_family_of_intertwining l
  have c1 : ∀ a ∈ T.exists_base_coordinates_of_galois_stable_line A, (fun _ => a) ∈ det_rename_update_eq_update_row A := fun a h => ⟨Fin ((T.recursive_weight_bound a).natDegree + 1), inferInstance, (·.1), ((T.recursive_weight_bound a).coeff ·.1),
    1, fun i => ⟨recursive_coeff_mem_2 h _, (ThetaLevelHypotheses A).one_mem, recursive_coeff_mem_1 _ _⟩, fun γ => by
      simp only [Pi.one_apply, map_one, mul_one]; rw [Fin.sum_univ_eq_sum_range, ← recursive_weight_coeff_sum]⟩
  have c2 : ∀ b ∈ T.exists_base_coordinates_of_galois_stable_line A, (T.ρ · b) ∈ det_rename_update_eq_update_row A := fun b h =>
    ⟨Unit, inferInstance, 0, 1, fun _ => b, fun _ => ⟨(ThetaLevelHypotheses A).one_mem, h, fun _ _ => by simp⟩, by simp⟩
  have key : ∀ g : m.Γ, ∃ t ∈ det_rename_update_eq_update_row A, ∃ N : ℕ, t 1 = m.compare_compatible_matrix_images c ^ N ∧ (g.1 ∉ A → t g = 0) := fun g => by
    by_cases n : g.1 ∈ A
    · exact ⟨1, one_mem _, 0, by simp, fun h => absurd n h⟩
    let J : Ideal (m.B ⊤ A) := ⟨⟨⟨{b | ∃ t ∈ det_rename_update_eq_update_row A, t 1 = b.1 ∧ t g = 0}, fun ⟨t, a, b, c⟩ ⟨t', a', b', c'⟩ =>
      ⟨t + t', add_mem a a', by simp [b, b'], by simp [c, c']⟩⟩, 0, zero_mem _, rfl, rfl⟩, fun y _ ⟨t, a, b, c⟩ =>
      ⟨_, mul_mem (c1 _ (m.sum_smul_div_pow_mem.1 y.2).1) a, by simp [b], by simp [c]⟩⟩
    obtain ⟨N, t, a, b, d⟩ : ⟨_, m.top_bound_le_subgroup_bound l.le (m.mem_submonoid_of_conjugate_period_lattice ⊤ c)⟩ ∈ J.radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun {q} ⟨i, _⟩ => ?_
      obtain ⟨w, u⟩ := exists_valuation_over_prime_2 q
      obtain ⟨Q, _, j⟩ := exists_balanced_affine_rescaling T.ι w fun f => m.mem_valuation_subring_of_is_integral T.ι w (fun a b => (u ⟨a, m.top_bound_le_subgroup_bound l.le b⟩).1) (m.is_integral_over_top f)
      refine (u _).2.1 ((j _).1 (l.exists_embedding_transcendental_image g.2 n k Q fun b r => (j _).2 ((u ((⟨_, l.trace_span_of_paired_scalars ⊤ g.2 (mem_top_algebra r)⟩ : m.B ⊤ A) - ⟨b, mem_top_algebra r⟩)).2.2 (i
        ⟨_, sub_mem (c1 _ (m.sum_smul_div_pow_mem.1 (l.trace_span_of_paired_scalars ⊤ g.2 (mem_top_algebra r))).1) (c2 b r), by simp, by simp⟩))))
    exact ⟨t, a, N, b, fun _ => d⟩
  choose t t0 N t1 t2 using key
  haveI := m.lie_germ_compatible l.op
  haveI := Fintype.ofFinite (m.lie_germ_condition A)
  have inv : ∀ s ∈ det_rename_update_eq_update_row A, ∀ γ, ∀ a ∈ A, s (γ * a) = s γ := fun s ⟨_, _, _, _, _, h, e⟩ γ a r => by
    rw [← e, ← e]; exact Finset.sum_congr rfl fun i _ => by rw [rho_mul_apply, (h i).2.1 a r]
  obtain ⟨ι, _, d, a, b, h, e⟩ := prod_mem (t := Finset.univ) fun (q : m.lie_germ_condition A) _ => t0 q.out
  let E := (Fintype.equivFin ι).symm
  refine ⟨∑ q : m.lie_germ_condition A, N q.out, _, d ∘ E, a ∘ E, b ∘ E, fun i => h _, fun γ r => (E.sum_comp fun i => a i * T.ρ γ (b i)).trans ?_⟩
  rw [e, Finset.prod_apply]
  split_ifs with s
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun q _ => by rw [← t1, ← inv _ (t0 _) 1 γ s, one_mul]
  · obtain ⟨y, q⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
    refine Finset.prod_eq_zero (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : m.lie_germ_condition A)) ?_
    rw [q, ← inv _ (t0 _) γ y.1.1 y.2]
    exact t2 _ fun z => s ((A.mul_mem_cancel_right y.2).1 z)

end finite_scale_index.ValuationLinearAlgebra.P
