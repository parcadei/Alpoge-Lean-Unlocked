import P.IntegralFieldRealization_M64320
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4.FiniteIntegralSums_1
open Filter Topology Function Set
section
variable {A Y I : Type} [TopologicalSpace A] [TopologicalSpace Y] [T2Space Y] [Finite I]
theorem eventually_ne_of_injective_fderiv {f g : A → Y} {a : A} (c : ContinuousAt f a) (c' : ContinuousAt g a) (n : f a ≠ g a) : ∀ᶠ b in 𝓝 a, f b ≠ g b :=
  (c.prodMk c').eventually (isClosed_diagonal.isOpen_compl.mem_nhds n)
theorem exists_integral_commutator_expansion {f : A → Y} {r : A → I → Y} {a : A} {i : I} (c : ContinuousAt f a) (c' : ContinuousAt r a) (j : Injective (r a))
    (m : ∀ᶠ b in 𝓝 a, f b ∈ range (r b)) (e : r a i = f a) : ∀ᶠ b in 𝓝 a, r b i = f b := by
  filter_upwards [m, eventually_all.2 fun l => eventually_all.2 fun n : l ≠ i => eventually_ne_of_injective_fderiv (continuousAt_pi.1 c' l) c (e ▸ j.ne n)] with b ⟨l, p⟩ q
  rwa [show l = i from by_contra fun n => q l n p] at p
theorem local_orbit_comparison {Z : A → Set Y} (h : ∀ a, ∃ r : A → I → Y, ∀ᶠ b in 𝓝 a, ContinuousAt r b ∧ Injective (r b) ∧ Z b = range (r b)) :
    IsCoveringMap fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1 := fun a => by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨r, hr⟩ := h a
  obtain ⟨U, u, o, m⟩ := eventually_nhds_iff.1 hr
  choose reindex_sigma_of_admissible hx using fun e : (fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => (u _ e.2).2.2.le e.1.2
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I) ⟨inferInstance, U, m, o, o.preimage (by fun_prop),
    ⟨⟨fun e => (⟨_, e.2⟩, reindex_sigma_of_admissible e), fun q => ⟨⟨(q.1, r q.1 q.2), (u _ q.1.2).2.2.ge ⟨_, rfl⟩⟩, q.1.2⟩,
      fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (hx e))), fun q => Prod.ext rfl ((u _ q.1.2).2.1 (hx ⟨⟨(q.1, r q.1 q.2), _⟩, q.1.2⟩))⟩,
    Continuous.prodMk (by fun_prop) ((IsLocallyConstant.iff_eventually_eq _).2 fun e => ?_).continuous,
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_prod_of_discrete_right.2 fun i =>
      continuous_iff_continuousAt.2 fun x => (continuousAt_pi.1 (u _ x.2).1 i).comp continuousAt_subtype_val)) _) _⟩, fun _ => rfl⟩
  exact (exists_integral_commutator_expansion (f := fun e : (fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => e.1.1.2) (r := fun e => r e.1.1.1) (by fun_prop)
    ((u _ e.2).1.comp_of_eq (by fun_prop) rfl) (u _ e.2).2.1 (.of_forall fun e => ⟨_, hx e⟩) (hx e)).mono
      fun e' q => (u _ e'.2).2.1 ((hx e').trans q.symm)
end

theorem compare_compatible_matrix_images : lattice_pair_integral_polynomial_condition := fun e σ I _ _ ⟨i₀⟩ Ω S o c h => by
  classical
  obtain rfl | ⟨w, hw⟩ := Ω.eq_empty_or_nonempty
  · exact ⟨0, fun _ => False.elim, fun _ => False.elim⟩
  have := c.contractibleSpace ⟨w, hw⟩
  have := o.locallyPathConnectedSpace
  have commuting_span_involution_bound := local_orbit_comparison (I := I) (Z := fun a : Ω => S a) fun a => by
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := h a a.2
    refine ⟨fun b i => g i b, (continuousAt_subtype_val.eventually ((eventually_all.2 fun i => (g1 i).eventually_analyticAt).and
      ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun n : i ≠ j =>
        eventually_ne_of_injective_fderiv (g1 i).continuousAt (g1 j).continuousAt (g2.ne n)).and lift_compatibility_of_intertwining))).mono fun b k => ⟨continuousAt_pi.2 fun i =>
          (k.1 i).continuousAt.comp continuousAt_subtype_val, fun i j q => by_contra fun n => k.2.1 i j n q, k.2.2⟩⟩
  obtain ⟨g, -, -, lift_compatibility_of_intertwining⟩ := h w hw
  obtain ⟨F, -, joint_observable_filtration⟩ := (commuting_span_involution_bound.existsUnique_continuousMap_lifts (.id Ω) ⟨w, hw⟩ ⟨(⟨w, hw⟩, g i₀ w), lift_compatibility_of_intertwining.self_of_nhds.ge ⟨i₀, rfl⟩⟩ rfl).exists
  obtain ⟨f, hf⟩ : ∃ f : (Fin e → ℂ) → σ → ℂ, ∀ a : Ω, f a = (F a).1.2 := ⟨fun v => if k : v ∈ Ω then (F ⟨v, k⟩).1.2 else 0, fun a => dif_pos a.2⟩
  have m : ∀ v ∈ Ω, f v ∈ S v := fun v k => (hf ⟨v, k⟩).symm ▸ (congrArg (fun a : Ω => S a) (congrFun joint_observable_filtration ⟨v, k⟩)).le (F ⟨v, k⟩).2
  have cf : ContinuousOn f Ω := continuousOn_iff_continuous_restrict.2 ((show Continuous fun a => (F a).1.2 by fun_prop).congr
    fun a => (hf a).symm)
  refine ⟨f, fun v k => ?_, m⟩
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := h v k
  obtain ⟨i, q⟩ := lift_compatibility_of_intertwining.self_of_nhds.le (m v k)
  exact (g1 i).congr (exists_integral_commutator_expansion (r := fun b i => g i b) (cf.continuousAt (o.mem_nhds k)) (continuousAt_pi.2 fun i => (g1 i).continuousAt) g2
    (by filter_upwards [lift_compatibility_of_intertwining, o.mem_nhds k] with b x y using x.le (m b y)) q)

theorem exists_ratio_generators : prime_distribution_condition_2 := fun σ _ R t S E b n l hS hE h a m => by
  classical
  let G (s : ℕ) (c : Fin s → σ → ℂ) : Prop := (∀ i, S (c i)) ∧ ∀ i j, i ≠ j → ¬ E (c i, c j)
  have ex : ∃ s, ∀ c, ¬ G (s + 1) c := ⟨t, fun c k => let ⟨i, j, p, q⟩ := h c k.1; k.2 i j p q⟩
  obtain ⟨s, s1, s2, c, hc⟩ : ∃ s ≤ t, (∀ c, ¬ G (s + 1) c) ∧ ∃ c, G s c := by
    refine ⟨Nat.find ex, Nat.find_min' ex fun c k => let ⟨i, j, p, q⟩ := h c k.1; k.2 i j p q, Nat.find_spec ex, ?_⟩
    cases e : Nat.find ex with
    | zero => exact ⟨0, finZeroElim, finZeroElim⟩
    | succ s => simpa using Nat.find_min ex (e ▸ s.lt_succ_self)
  have evr_100 : ContainsSpecialLinear_1 (A 1 R) := NumberFieldPolynomials_5.exi_138 b
  have up : ∀ j, R ≤ A j R := fun j => K.P.le_expanded_bound_of_level_le j R
  have c0 : ∀ r, smooth_transition_chain_rule ℂ Unit ≤ r := fun r => by simp [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι]
  have c1 : smooth_transition_chain_rule ℂ (σ → ℂ) ≤ R := by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using n
  have c2 : smooth_transition_chain_rule ℂ (Fin s → σ → ℂ) ≤ A 1 R := by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (j := 0) (s1.trans l) n
  have curve_point_vanishing_of_fiber_hypotheses : smooth_transition_chain_rule ℂ (Unit × (Fin s → σ → ℂ)) ≤ A 1 R := by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using c2
  have integer_ring_criterion_of_saturation : smooth_transition_chain_rule ℂ ((σ → ℂ) × (σ → ℂ)) ≤ A 1 R := by simpa [smooth_transition_chain_rule, WeightedAutomorphyFactor.ι] using NumberFieldPolynomials_5.ad b (j := 0) n n
  have p : ∀ i, GeneratedDegreeBound ℂ (A 1 R) fun x : Unit × (Fin s → σ → ℂ) => x.2 i := fun i j =>
    K.P.generated_degree_bound_id (K := ℂ) (α := Unit × (Fin s → σ → ℂ)) (K.P.exists_rescaled_parameter_bounds evr_100) (Sum.inr (i, j))
  have d : bounded_automorphy_condition (A 2 R) fun x : Unit × (Fin s → σ → ℂ) => G s x.2 := fun _ x _ x' q k =>
    ⟨fun i => (K.box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ _ _ _ evr_100 curve_point_vanishing_of_fiber_hypotheses (c1.trans (up 1))).2.2.2.2.2.2 period_point_functional _ _ (p i) (K.P.expression_bound_condition_mono hS (up 1)) _ _ _ _ q (k.1 i),
      fun i j ne r => k.2 i j ne ((K.box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ _ _ _ evr_100 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation).2.2.2.2.2.2 period_point_functional (fun x => (x.2 i, x.2 j)) _ (Sum.rec (p i) (p j))
        (K.P.expression_bound_condition_mono hE (up 1)) _ _ _ _ (K.P.is_symm_smul_single_zero q) r)⟩
  obtain ⟨c', k, r⟩ := (K.box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ (NumberFieldPolynomials_5.exi_138 b) (c0 _) (c2.trans (NumberFieldPolynomials_5.level_bound_mono one_le_two)) _ d () () c hc).1
  have al : dependent_automorphy_entries ℂ (A 5 R) c' := K.box_parametrization_principle.weighted_vanishing_transfer.1 _ _ (A 4 R) (NumberFieldPolynomials_5.exi_138 b) (c0 _) (c2.trans (NumberFieldPolynomials_5.level_bound_mono (by omega))) () c' (fun j => j.elim) r
  by_contra! z
  have z' := fun i => z (c' i) (k.1 i) fun j => (al (i, j)).imp fun _ u => ⟨u.1, u.2.1.trans (NumberFieldPolynomials_5.level_bound_mono (by omega)),
    fun i => (u.2.2.1 i).trans (Nat.cast_le.2 (NumberFieldPolynomials_5.level_bound_mono (by omega))), u.2.2.2⟩
  exact s2 (Fin.cons a c') ⟨Fin.cases m k.1, Fin.cases (Fin.cases (fun u => (u rfl).elim) fun j _ => (z' j).1)
    fun i => Fin.cases (fun _ => (z' i).2) fun j u => k.2 i j fun v => u (congrArg _ v)⟩

end PolynomialMethods.PolynomialSpan_4.FiniteIntegralSums_1
