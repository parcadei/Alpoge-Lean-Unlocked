import P.AutomorphyFactorAction_M72960
import P.FgAdjoinAndIsTranscendenceBasis_M94744
import P.ExistsExponentialCountingParameters_M64142
import P.ExistsMonicDivisionDegreeBound_M57049

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.K
open Matrix Complex Filter Topology Polynomial Lagrange
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lift_mul_eq_lift_add)
open analytic_on_complex_ball (differential_height_family_condition smooth_continuity_condition_2 local_parameter)
open analytic_on_complex_ball.P (intertwining_condition mem_of_eq_on_domain one_le_log_norm_discr_sum valuation_subring_coordinate_criterion matrix_mul_action_eq_comp_apply matrix_action_mem_of_maps_le)
open holds_after_finite_extension (HomogeneousConePresentation)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
variable {D : IsHypersurfacePresentation} {f : differential_generation_condition D} {y : complex_coordinate_condition D.n ℝ} {k M : ℕ} {γ : matrix_transformation_group D.n}

theorem scaled_from_cols_weight_le {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) {n} (h : n ≤ s.card) :
    (∏ i ∈ s, (X - C (t * x i))).coeff n = t ^ (s.card - n) * (∏ i ∈ s, (X - C (x i))).coeff n := by
  have : ∀ x : ι → ℂ, (∏ i ∈ s, (X - C (x i))).coeff n = (-1) ^ (s.card - n) * (s.1.map x).esymm (s.card - n) := fun x => by
    have := Multiset.prod_X_sub_C_coeff (s.1.map x) (k := n) (h.trans_eq (Multiset.card_map _ _).symm)
    rwa [Multiset.map_map, Multiset.card_map] at this
  rw [this, this, mul_left_comm, ← smul_eq_mul (t ^ _), Multiset.pow_smul_esymm, Multiset.map_map]
  rfl

theorem root_abs_le_of_coeff_bound {d : ℕ} {a : Fin d → ℂ} {z : ℂ} (h : z ^ d + ∑ i, a i * z ^ (i : ℕ) = 0) (o : 1 ≤ ‖z‖) :
    ‖z‖ ≤ ∑ i, ‖a i‖ := by
  obtain _ | d := d
  · simp at h
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le o) d)
  rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_right₀ o i.is_le)) (norm_nonneg _))

theorem homogeneous_eval_weight {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, D.OrthogonalTripotentDecomposition M k (θ · i)) {P : MvPolynomial κ ℂ} {m}
    (p : P.IsHomogeneous m) : D.OrthogonalTripotentDecomposition M (k * m) fun y => MvPolynomial.eval (θ y) P :=
  ⟨mem_of_eq_on_domain (MvPolynomial.eval₂_mem (f := algebraMap ℂ _) (s := intertwining_condition D) (p := P) (fun _ _ => algebraMap_mem _ _)
    fun i => (h i).1) fun y _ => (analytic_on_complex_ball.complex_intermediate_field_bound.aeval_function_apply_eq_eval_1 (fun i y => θ y i) P y).symm, fun γ a y hy =>
    (congrArg (MvPolynomial.eval · P) (funext fun i => ((h i).2 γ a y hy).trans (mul_comm _ _))).trans
      ((analytic_on_complex_ball.complex_intermediate_field_bound.aeval_smul_of_homogeneous _ _ p).trans (by rw [mul_comm, pow_mul]; rfl))⟩

theorem sc' {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) (n) :
    (nodal s fun i => t * x i).coeff n = t ^ (s.card - n) * (nodal s x).coeff n := (le_or_gt n s.card).elim (scaled_from_cols_weight_le s x t)
  fun h => by rw [coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h), mul_zero]

theorem polynomial_growth_and_local_extension {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℂ) (i : ι) {a b} (p : u i = a) (q : v i = b) :
    a * (nodal Finset.univ v).derivative.eval b = (∑ β, C (u β) * nodal (Finset.univ.erase β) v).eval b := by
  rw [← p, ← q, eval_finsetSum, Finset.sum_eq_single i (fun β _ n => by
    rw [eval_mul, eval_nodal_at_node (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ _⟩), mul_zero]) (by simp),
    eval_mul, eval_C, eval_nodal_derivative_eval_node_eq (Finset.mem_univ _)]

theorem theta_bound_of_reduced_periods {G T : Type} [Group G] (Λ : Subgroup G) (φ : G → T) (group_action_of_lie_data : (φ '' Λ).Finite)
    (h : ∀ a b, ∀ c ∈ Λ, φ a = φ b → φ (a * c) = φ (b * c)) : ∃ Γ ≤ Λ, ∃ 𝒪 : Finset G, 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ Λ) ∧
      (∀ γ ∈ Λ, ∃ β ∈ 𝒪, γ * β⁻¹ ∈ Γ) ∧ (∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) ∧ ∀ γ ∈ Γ, φ γ = φ 1 := by
  choose! g g1 g2 lift_compatibility_of_intertwining using show ∀ t ∈ φ '' Λ, ∃ β ∈ Λ, φ β = t ∧ (t = φ 1 → β = 1) from fun t ⟨a, b, c⟩ =>
    (em (t = φ 1)).elim (fun e => ⟨1, one_mem _, e.symm, fun _ => rfl⟩) fun n => ⟨a, b, c, (n · |>.elim)⟩
  obtain ⟨𝒪, o⟩ := (group_action_of_lie_data.image g).exists_finset_coe
  refine ⟨⟨⟨⟨{γ | γ ∈ Λ ∧ φ γ = φ 1}, fun a b => ⟨mul_mem a.1 b.1, (h _ _ _ b.1 a.2).trans (by rw [one_mul, b.2])⟩⟩,
    one_mem _, rfl⟩, fun a => ⟨inv_mem a.1, by simpa using (h _ _ _ (inv_mem a.1) a.2).symm⟩⟩, fun _ a => a.1, 𝒪,
    o.ge ⟨_, ⟨1, one_mem _, rfl⟩, lift_compatibility_of_intertwining _ ⟨1, one_mem _, rfl⟩ rfl⟩, fun β b => (o.le b).elim fun t a => a.2 ▸ g1 t a.1,
    fun γ a => ⟨_, o.ge ⟨_, ⟨γ, a, rfl⟩, rfl⟩, mul_mem a (inv_mem (g1 _ ⟨γ, a, rfl⟩)), (h _ _ _ (inv_mem (g1 _ ⟨γ, a, rfl⟩))
      (g2 _ ⟨γ, a, rfl⟩).symm).trans (by rw [mul_inv_cancel])⟩, fun a p b q e => ?_, fun _ a => a.2⟩
  obtain ⟨t, p', rfl⟩ := o.le p
  obtain ⟨t', q', rfl⟩ := o.le q
  have := h _ _ _ (g1 _ q') e.2
  rw [inv_mul_cancel_right, one_mul, g2 _ p', g2 _ q'] at this
  rw [this]

theorem ev_algebra_map_mul {κ : Type} {P : MvPolynomial κ ℂ} {m} (p : P.IsHomogeneous m) (s : ℂ) (v) :
    MvPolynomial.eval (s • v) P = s ^ m * MvPolynomial.eval v P := ((congrArg (MvPolynomial.eval · P)
  (funext fun _ => mul_comm _ _)).trans (analytic_on_complex_ball.complex_intermediate_field_bound.aeval_smul_of_homogeneous v s p)).trans (mul_comm _ _)

def ev (x : complex_coordinate_condition D.n ℝ) : intertwining_condition D →+* ℂ := (Pi.evalRingHom _ x).comp (intertwining_condition D).val.toRingHom

theorem lift {r} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (b : AnalyticParametrization 3 k θ) (p : (intertwining_condition D)[X]) (e : ℕ → ℕ) (h : ∀ n, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X,
    (p.map (ev (arithmeticAction_1 γ y))).coeff n = (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k) ^ e n * (p.map (ev y)).coeff n) :
    ∃ P : (MvPolynomial (Fin r) ℂ)[X], ∀ s, ∀ x ∈ D.X, ∀ n,
      (P.map (MvPolynomial.eval (s • θ x))).coeff n = s ^ e n * (p.map (ev x)).coeff n := by
  simp only [coeff_map, ← pow_mul] at h ⊢
  choose P p1 p2 using fun n => b.2.2.2.2 (e n) (p.coeff n).1 ⟨(p.coeff n).2, h n⟩
  refine ⟨∑ n ∈ p.support, monomial n (P n), fun s x hx n => ?_⟩
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with a
  · exact (ev_algebra_map_mul (p1 n) s _).trans (congrArg _ (p2 n x hx).symm)
  · rw [notMem_support_iff.1 a, map_zero, map_zero, mul_zero]

variable (D) in
def exists_residue_specialization : intertwining_condition D →+* (D.X → ℂ) := (RingHom.pi fun y => Pi.evalRingHom _ y.1).comp (intertwining_condition D).val.toRingHom

theorem prime_quotient_substitution_relations (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : IsDomain (exists_residue_specialization D).range := by
  have : Nonempty D.X := ⟨⟨_, analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients⟩⟩
  have : NoZeroDivisors (exists_residue_specialization D).range := ⟨by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ z
    exact ((count_le_succ_height_mul_pi D _ _ analytic_on_complex_ball.complex_intermediate_field_bound.exists_spanning_field_generators).2.2.2.2.2.2.2.1 u.1 v.1 u.2.1 v.2.1 fun y m => congrFun (Subtype.ext_iff.1 z) ⟨y, m.1⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 ⟨x.2, L.mem_derivation_residue_set_top⟩)) fun z =>
        Subtype.ext (funext fun x => z x.1 ⟨x.2, L.mem_derivation_residue_set_top⟩)⟩
  exact NoZeroDivisors.to_isDomain _

variable (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (c : HomogeneousConePresentation D)
include hc ce cn c
theorem regular_function_pullback (lv : F.CanonicalHeights_1) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (h : FinitelyGeneratedRelAlgClosedBase D k f) {g} (a : D.OrderedFamilyIso D g) : FinitelyGeneratedRelAlgClosedBase D k (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) k f) := by
  obtain ⟨d, d0, H⟩ := conj cn lv a
  obtain ⟨Δ, a1, a2, a3⟩ := exists_theta_addition_numerator (Γ := D.norm_kronecker_eq_mul (3 * d)) (Λ := D.norm_kronecker_eq_mul 3) fun z => ((reindex_sigma_of_admissible D).1 _ (mul_pos three_pos d0)
    ).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right ((reindex_sigma_of_admissible D).1 3 three_pos).1 z)
  refine ⟨automorphic_transform_mem cn hc ce c (finite_family_of_ordered_iso a) h.1, (h.2.image2 (fun φ δ (y : D.X) =>
    height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g * exists_congruent_lift_of_small_coordinates ℝ δ) k (Function.extend Subtype.val φ 0) y) a1).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, evr_100, blm_100⟩ := a3 γ b
  obtain ⟨β, def_100, e⟩ := H 3 _ blm_100
  have q := analytic_on_complex_ball.G.differential_height_family_condition.mul (finite_family_of_ordered_iso a) (lift_satisfies_family_condition cn (a2 evr_100))
  refine ⟨_, ⟨β, def_100, rfl⟩, δ, evr_100, funext fun y => ?_⟩
  beta_reduce
  rw [height_estimate_transform γ, weight_action_mul cn _ (lift_satisfies_family_condition cn b) y.2, ← inv_mul_cancel_right γ δ, lift_mul_eq_lift_add, ← mul_assoc, ← e, mul_assoc,
    ← weight_action_mul cn _ q y.2, ← height_estimate_transform]
  exact congrArg (· / _) (Subtype.val_injective.extend_apply _ _ ⟨_, q.2 _ y.2⟩)

theorem affine_pullback_transform_mem (a : γ ∈ D.norm_kronecker_eq_mul M) (m : f ∈ D.affine_pullback_mem) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f ∈ D.affine_pullback_mem :=
  height_estimate_transform γ ▸ automorphic_transform_mem cn hc ce c (lift_satisfies_family_condition cn a) m

theorem exists_monic_relation_on_set (h : FinitelyGeneratedRelAlgClosedBase D k f) : ∃ (d : ℕ) (a : Fin d → differential_generation_condition D), (∀ i : Fin d, D.OrthogonalTripotentDecomposition 3 (k * (d - i)) (a i)) ∧
    ∀ y ∈ D.X, f y ^ d + ∑ i, a i y * f y ^ (i : ℕ) = 0 := by
  obtain ⟨s, hs⟩ := h.2.exists_finset_coe
  choose a ha using (lifts_iff_coeff_lifts (f := exists_residue_specialization D) (∏ φ ∈ s, (X - C φ))).1 (prod_mem fun φ a => by
    obtain ⟨β, b, rfl⟩ := hs.le a
    exact (mem_lifts _).2 ⟨X - C ⟨_, affine_pullback_transform_mem hc ce cn c b h.1⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩)
  have ev : ∀ n y (hy : y ∈ D.X), (a n).1 y = (∏ φ ∈ s, (X - C (φ ⟨y, hy⟩))).coeff n := fun n y hy =>
    (congrFun (ha n) ⟨y, hy⟩).trans ((coeff_map (Pi.evalRingHom (fun _ : D.X => ℂ) ⟨y, hy⟩) n).symm.trans
      (by simp [Polynomial.map_prod]))
  refine ⟨s.card, fun i => (a i).1, fun i => ⟨(a i).2, fun γ b y hy => ?_⟩, fun y hy => ?_⟩
  · let u := fun (φ : D.X → ℂ) (x : D.X) => φ ⟨_, matrix_action_mem_of_maps_le (admissible_of_mem_level b) x.2⟩ / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k
    have e : ∀ β, u (fun x => analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f x) = fun x => analytic_on_complex_ball.height_estimate_of_quartic_duplication D (β * γ) k f x.1 := fun β =>
      funext fun x => pullback_pullback_apply cn β b x.2
    have bi := (h.2.surjOn_iff_bijOn_of_mapsTo (f := u) fun _ ⟨β, a, p⟩ => p ▸ ⟨_, mul_mem a b, (e β).symm⟩).1
      fun _ ⟨β, a, p⟩ => ⟨_, ⟨_, mul_mem a (inv_mem b), rfl⟩, (e _).trans (by rw [inv_mul_cancel_right]; exact p)⟩
    rw [← hs] at bi
    beta_reduce
    rw [ev _ _ hy, ev _ _ (matrix_action_mem_of_maps_le (admissible_of_mem_level b) hy), pow_mul, ← scaled_from_cols_weight_le _ _ _ i.2.le]
    exact congrArg (coeff · _) (Finset.prod_nbij u bi.1 bi.2.1 bi.2.2 fun φ _ => congrArg (X - C ·)
      (mul_div_cancel₀ _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn (admissible_of_mem_level b) hy).1)).symm)
  · have := congrArg (eval (f y)) (monic_prod_X_sub_C (fun φ => φ ⟨y, hy⟩) s).as_sum
    rw [eval_prod, Finset.prod_eq_zero (hs.ge ⟨1, one_mem _, rfl⟩) (by
      beta_reduce
      rw [eval_sub, eval_X, eval_C, height_estimate_transform, L.matrix_lift_one, variable_sub_one_mem cn hy, sub_self]), natDegree_finsetProd_X_sub_C_eq_card,
      Finset.sum_range] at this
    simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, ← ev] using this.symm

theorem quotient_coordinate_adjoin (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (h : D.DifferentiablePointGerm f) {p : (intertwining_condition D)[X]} (local_congruence_of_intertwining : p.Monic)
    (e : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, (p.map (ev y)).eval (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y) = 0) : FinitelyGeneratedRelAlgClosedBase D k f := by
  choose B n b using fun i : Fin p.natDegree => (p.coeff i).2.2
  have m : f ∈ D.affine_pullback_mem := ⟨h, 1 + ∑ i, |B i|, ∑ i, n i, fun y hy => by
    have o := one_le_pow₀ (n := ∑ i, n i) (one_le_log_norm_discr_sum y)
    have e := e 1 (one_mem _) y hy
    rw [height_estimate_transform, L.matrix_lift_one, variable_sub_one_mem cn hy, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ_comm, local_congruence_of_intertwining.coeff_natDegree,
      map_one, one_mul, Finset.sum_range] at e
    rw [add_mul, one_mul, Finset.sum_mul]
    exact (le_total _ 1).elim (fun l => (l.trans o).trans (le_add_of_nonneg_right (by positivity))) fun l =>
      le_add_of_nonneg_of_le (by positivity) ((root_abs_le_of_coeff_bound e l).trans (Finset.sum_le_sum fun i _ => (b i y hy).trans
        (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (one_le_log_norm_discr_sum y) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))) (by positivity) (abs_nonneg _))))⟩
  have := prime_quotient_substitution_relations (D := D) count_le_succ_height_mul_pi
  refine ⟨m, (((p.map (exists_residue_specialization D).rangeRestrict).roots.finite_toSet).image Subtype.val).subset ?_⟩
  rintro _ ⟨γ, g, rfl⟩
  refine ⟨(exists_residue_specialization D).rangeRestrict ⟨_, affine_pullback_transform_mem hc ce cn c g m⟩, (mem_roots (local_congruence_of_intertwining.map _).ne_zero).2
    ((eval_map_apply _ _).trans (Subtype.ext (funext fun y => ?_))), rfl⟩
  exact (eval_map_apply (ev y.1) _).symm.trans (e γ g y y.2)

omit hc ce c in
theorem duplication_height_independent {Γ : Subgroup (matrix_transformation_group D.n)} (l : ∀ γ ∈ Γ, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f x = f x) {β} (b : β ∈ D.norm_kronecker_eq_mul 3)
    (h : γ * β⁻¹ ∈ Γ) (hy : y ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f y := by
  rw [← inv_mul_cancel_right γ β, ← pullback_pullback_apply cn _ b hy]
  exact congrArg (· / _) (l _ h _ (matrix_action_mem_of_maps_le (admissible_of_mem_level b) hy))

omit hc ce c in
theorem coefficient_property_of_finite_expansion (lv : F.CanonicalHeights_1) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) {r} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (b : AnalyticParametrization 3 k θ) {Γ} (le : Γ ≤ D.norm_kronecker_eq_mul 3)
    {𝒪 : Finset (matrix_transformation_group D.n)} (o : ∀ β ∈ 𝒪, β ∈ D.norm_kronecker_eq_mul 3) (u : ∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) (hy : y ∈ D.X) :
    ∃ j f, f ∈ D.affine_pullback_mem ∧ (∀ γ ∈ Γ, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) f x = f x) ∧ Set.InjOn (analytic_on_complex_ball.height_estimate_of_quartic_duplication D · (k * j) f y) 𝒪 := by
  obtain ⟨⟨_, bounded_aeval_int, -⟩, com_109, exists_valuation_comparison_family, -⟩ := b
  obtain ⟨p1, -, p2⟩ := zero_free_polydisc_iff_ring_bifiltration D Γ fun γ a => ((lv D 1).1 γ).2 ⟨admissible_of_mem_level (le a), fun _ _ => one_dvd _⟩
  have m := fun β : 𝒪 => matrix_action_mem_of_maps_le (admissible_of_mem_level (o β β.2)) hy
  choose g g1 g2 lift_compatibility_of_intertwining using fun β : 𝒪 => p2 _ (m β) ((fun δ : 𝒪 => arithmeticAction_1 δ.1 y) '' {β}ᶜ) (Set.image_subset_iff.2 fun δ _ => m δ)
    (Set.toFinite _) (by
      rintro ⟨a, b, _, ⟨δ, d, rfl⟩, e⟩
      have := Subtype.ext_iff.1 (analytic_on_complex_ball.P.exists_embedding_transcendental_image lv dvd_rfl hy ⟨_, mul_mem (inv_mem (o β β.2)) (mul_mem (le b) (o δ δ.2))⟩ (by
        rw [matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, ← e, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action]))
      exact d (Subtype.ext (u _ β.2 _ δ.2 (by rwa [inv_mul_eq_one.1 this, mul_inv_cancel_right])).symm))
  have symmetric_shear_conjugation := fun β => p1 (g1 β)
  choose w _ l _ using g1
  choose i hi using fun β => Function.ne_iff.1 (bounded_aeval_int.model.ne _ (m β))
  obtain ⟨n, hn⟩ := exists_injective_nat 𝒪
  obtain ⟨W, hW⟩ := (Set.finite_range w).bddAbove
  choose G a1 a2 a3 le_one_sub_inv_mul using show ∀ β : 𝒪, ∃ G ∈ intertwining_condition D, RationalBoxApproximation.AdicLiftingConditions D Γ (k * W) G ∧ G (arithmeticAction_1 β.1 y) ≠ 0 ∧
      ∀ δ : 𝒪, δ ≠ β → G (arithmeticAction_1 δ.1 y) = 0 from fun β => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hW ⟨β, rfl⟩)
    refine ⟨g β ^ k * (θ · (i β)) ^ d, mul_mem (pow_mem (S := intertwining_condition D) (symmetric_shear_conjugation β) k) (pow_mem (S := intertwining_condition D) (exists_valuation_comparison_family _).1 d),
      fun γ a x hx => ?_, mul_ne_zero (pow_ne_zero k (g2 β)) (pow_ne_zero d (hi β)), fun δ e =>
        mul_eq_zero_of_left (pow_eq_zero_iff com_109.ne' |>.2 (lift_compatibility_of_intertwining β _ ⟨δ, e, rfl⟩)) _⟩
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [l β γ a x hx, show θ (arithmeticAction_1 γ x) (i β) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) x ^ k * θ x (i β) from (exists_valuation_comparison_family _).2 γ (le a) x hx]
    ring
  have J := fun {γ x} (a : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) => pow_ne_zero (k * W) (valuation_subring_coordinate_criterion cn (admissible_of_mem_level a) hx).1
  let f := ∑ β : 𝒪, (n β * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D β.1) y ^ (k * W) / G β (arithmeticAction_1 β.1 y)) • G β
  have v : ∀ δ : 𝒪, analytic_on_complex_ball.height_estimate_of_quartic_duplication D δ (k * W) f y = n δ := fun δ => by
    unfold f
    rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, div_eq_iff (J (o δ δ.2) hy), Finset.sum_apply, Finset.sum_eq_single δ (fun β _ d => by
      rw [Pi.smul_apply, le_one_sub_inv_mul β δ d.symm, smul_zero]) (by simp)]
    exact div_mul_cancel₀ _ (a3 δ)
  refine ⟨W, f, sum_mem (S := intertwining_condition D) fun β _ => (intertwining_condition D).smul_mem (a1 β) _, fun γ a x hx => ?_, fun a p b q e =>
    Subtype.ext_iff.1 (hn (Nat.cast_injective (R := ℂ) ((v ⟨a, p⟩).symm.trans (e.trans (v ⟨b, q⟩)))))⟩
  unfold f
  rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, div_eq_iff (J (le a) hx), Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by rw [Pi.smul_apply, Pi.smul_apply, a2 β γ a x hx, smul_mul_assoc, mul_comm (G β x)]

omit c in
theorem function_algebra_obstruction (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) : etale_solution_power_invariance := by
  classical
  intro D _ k r θ b
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have exists_valuation_comparison_family := b.2.2.1
  refine ⟨fun j f => ⟨fun h g a => regular_function_pullback hc ce cn c lv reindex_sigma_of_admissible h a.1, fun P local_congruence_of_intertwining h e => quotient_coordinate_adjoin hc ce cn c count_le_succ_height_mul_pi h
    (local_congruence_of_intertwining.map (MvPolynomial.aeval fun i => (⟨_, (exists_valuation_comparison_family i).1⟩ : intertwining_condition D)).toRingHom) fun γ a y hy => ?_⟩, fun ι _ j f h y hy => ?_⟩
  · have := e (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k)⁻¹ _ (matrix_action_mem_of_maps_le (admissible_of_mem_level a) hy)
    rw [show _ • θ (arithmeticAction_1 γ y) = θ y from funext fun i => (congrArg _ ((exists_valuation_comparison_family i).2 γ a y hy)).trans
      (inv_mul_cancel_left₀ (pow_ne_zero k (valuation_subring_coordinate_criterion cn (admissible_of_mem_level a) hy).1) _), inv_pow, ← pow_mul, ← div_eq_inv_mul] at this
    rw [Polynomial.map_map, ← this]
    exact congrArg (fun φ => eval _ (P.map φ)) (MvPolynomial.ringHom_ext (fun _ => by simp [ev]) fun _ => by simp [ev])
  obtain ⟨Γ, le, 𝒪, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := theta_bound_of_reduced_periods (D.norm_kronecker_eq_mul 3) (fun γ i (x : D.X) => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j i) (f i) x)
    ((Set.Finite.pi' fun i => (h i).2).subset (Set.image_subset_iff.2 fun γ a i => ⟨γ, a, rfl⟩)) fun a b g p e =>
      funext₂ fun i x => (pullback_pullback_apply cn a p x.2).symm.trans ((congrArg (· / _) (congrFun₂ e i ⟨_, matrix_action_mem_of_maps_le (admissible_of_mem_level p) x.2⟩)).trans
        (pullback_pullback_apply cn b p x.2))
  have s1 : ∀ {w f x}, x ∈ D.X → analytic_on_complex_ball.height_estimate_of_quartic_duplication D 1 w f x = f x := fun hx => by rw [height_estimate_transform, L.matrix_lift_one, variable_sub_one_mem cn hx]
  replace cubic_threshold_le := fun i γ a x hx => (congrFun₂ (cubic_threshold_le γ a) i ⟨x, hx⟩).trans (s1 hx)
  obtain ⟨j₁, f₁, m, l, inj⟩ := coefficient_property_of_finite_expansion cn lv zero_free_polydisc_iff_ring_bifiltration b le ist_100 parameter_product_le_1 hy
  have mv : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ τ : Equiv.Perm 𝒪, ∀ {j f}, (∀ γ ∈ Γ, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) f x = f x) → ∀ y ∈ D.X, ∀ β : 𝒪,
      analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j) f (arithmeticAction_1 γ y) = (D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k) ^ j * analytic_on_complex_ball.height_estimate_of_quartic_duplication D (τ β) (k * j) f y := fun γ a => by
    choose τ t1 t2 using fun β : 𝒪 => matrix_criterion_of_valuation_reduction _ (mul_mem (ist_100 β β.2) a)
    refine ⟨.ofBijective (fun β => ⟨τ β, t1 β⟩) (Finite.injective_iff_bijective.1 fun β δ e => Subtype.ext (parameter_product_le_1 _ β.2 _ δ.2 (by
      simpa [show τ β = τ δ from Subtype.ext_iff.1 e, mul_assoc] using mul_mem (t2 β) (inv_mem (t2 δ))))),
      fun l y hy β => ?_⟩
    rw [← pow_mul, mul_comm (_ ^ _)]
    exact (div_eq_iff (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (admissible_of_mem_level a) hy).1)).1 ((pullback_pullback_apply cn _ a hy).trans (duplication_height_independent cn l (ist_100 _ (t1 β)) (t2 β) hy))
  let F := fun β : 𝒪 => (⟨_, affine_pullback_transform_mem (k := k * j₁) hc ce cn c (ist_100 β β.2) m⟩ : intertwining_condition D)
  have mp : ∀ s x, (nodal s F).map (ev x) = nodal s fun β : 𝒪 => analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ x := fun s x => by
    simp only [nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]; rfl
  obtain ⟨P, hP⟩ := lift b (nodal Finset.univ F) (fun n => j₁ * ((Finset.univ : Finset 𝒪).card - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    rw [mp, mp, funext (t l y hy), sc', ← pow_mul _ j₁]
    exact congrArg (_ * coeff · n) (Equiv.prod_comp τ fun β : 𝒪 => X - C (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ y))
  choose Q hQ using fun i => lift b (∑ β : 𝒪, C ⟨_, affine_pullback_transform_mem (k := k * j i) hc ce cn c (ist_100 β β.2) (h i).1⟩ *
    nodal (Finset.univ.erase β) F) (fun n => j i + j₁ * ((Finset.univ : Finset 𝒪).card - 1 - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
    refine Fintype.sum_equiv τ _ _ fun β => ?_
    rw [funext (t l y hy), sc', show ev (arithmeticAction_1 γ y) _ = _ from t (cubic_threshold_le i) y hy β, Finset.card_erase_of_mem (Finset.mem_univ β),
      pow_add, pow_mul _ j₁, mul_mul_mul_comm]
    exact congrArg (fun p => _ * (_ * coeff p n)) (Finset.prod_equiv τ (by simp) fun _ _ => rfl)
  choose d a a1 a2 using fun i => exists_monic_relation_on_set hc ce cn c (h i)
  choose R r1 r2 using fun i n => b.2.2.2.2 _ _ (mul_assoc k (j i) _ ▸ a1 i n)
  refine ⟨j₁, f₁, 𝒪, P, Q, fun i => X ^ d i + ∑ n, C (R i n) * X ^ (n : ℕ), ⟨m, (𝒪.finite_toSet.image _).subset
    (Set.image_subset_iff.2 fun γ a => (matrix_criterion_of_valuation_reduction γ a).imp fun β p => ⟨p.1, funext fun x => (duplication_height_independent cn l (ist_100 β p.1) p.2 x.2).symm⟩)⟩,
    def_101, ist_100, inj, fun γ a => (matrix_criterion_of_valuation_reduction γ a).imp fun β p => ⟨p.1, fun x hx => ⟨duplication_height_independent cn l (ist_100 β p.1) p.2 hx, fun i =>
      duplication_height_independent cn (cubic_threshold_le i) (ist_100 β p.1) p.2 hx⟩⟩, fun i => monic_X_pow_add (degree_sum_fin_lt _), fun s x hx => ?_⟩
  have e : P.map (MvPolynomial.eval (s • θ x)) = nodal Finset.univ fun β : 𝒪 => s ^ j₁ * analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ x :=
    Polynomial.ext fun n => by rw [hP s x hx, mp, sc', pow_mul]
  refine ⟨e.trans (Finset.prod_coe_sort 𝒪 fun β => X - C (s ^ j₁ * analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ x)), fun i => ⟨?_, ?_⟩⟩
  · simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_add,
      eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, ev_algebra_map_mul (r1 i _), ← r2 i _ x hx]
    refine .trans ?_ (mul_eq_zero_of_right ((s ^ j i) ^ d i) (a2 i x hx))
    rw [mul_add, Finset.mul_sum, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [mul_pow, mul_mul_mul_comm, pow_mul, pow_sub_mul_pow _ n.2.le]
  · rw [← derivative_map, e, show (Q i).map _ = ∑ β : 𝒪, C (s ^ j i * analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j i) (f i) x) * nodal
      (Finset.univ.erase β) fun β : 𝒪 => s ^ j₁ * analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ x from Polynomial.ext fun n => by
        simp only [hQ i s x hx, Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul,
          Finset.mul_sum, sc', Finset.card_erase_of_mem (Finset.mem_univ _), pow_add, pow_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _]
    exact polynomial_growth_and_local_extension (fun β : 𝒪 => s ^ j i * analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j i) (f i) x) _ ⟨1, def_101⟩ (congrArg _ (s1 hx)) (congrArg _ (s1 hx))

end finite_scale_index.analytic_matrix_data.K
