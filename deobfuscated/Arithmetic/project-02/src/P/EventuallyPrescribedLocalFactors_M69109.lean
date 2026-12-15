import P.Curves_M28213

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open w_arith.PolynomialLinearAlgebra_1.Order FiniteGroupBounds BoxMeasureSpace

private lemma is_clopen_of_locally_constant_mem {X : Type} [TopologicalSpace X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s)) : IsClopen s := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact fun uniform_points_of_torsion_orbit_sum => hx (hy.1 uniform_points_of_torsion_orbit_sum)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact hy.2 hx

section PrescribedLocalFactors

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma prescribed_local_factors_refl (hC : polynomial_atlas_index_condition) (ε : Fin (d + 2) → Sym2 V) : PrescribedLocalFactors 1 ε ε :=
  (hC _ _ ε).1

private lemma PrescribedLocalFactors.inv' (hC : polynomial_atlas_index_condition) {ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.DirectionalValuationData (d + 2))}
    (h : PrescribedLocalFactors φ ε ε') : PrescribedLocalFactors φ⁻¹ ε' ε :=
  ((hC _ _ ε).2.1 φ ε' h).1

private lemma PrescribedLocalFactors.trans' (hC : polynomial_atlas_index_condition) {ε ε' ε'' : Fin (d + 2) → Sym2 V}
    {φ ψ : MulAut (Order.DirectionalValuationData (d + 2))} (h : PrescribedLocalFactors φ ε ε') (h' : PrescribedLocalFactors ψ ε' ε'') :
    PrescribedLocalFactors (ψ * φ) ε ε'' :=
  ((hC _ _ ε).2.1 φ ε' h).2.1 ψ ε'' h'

end PrescribedLocalFactors

variable {k d n : ℕ}

private def approximation_neighborhood (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n) : Set (InvariantPairApproximation k (d + 2) n) := {x | ∃ β, PrescribedLocalFactors β (Q.ε' x) (Q.ε' u)}

private lemma eventually_prescribed_local_factors (hE : endpoint_local_factors_of_germ) (Q : ExtendedRootCoordinates k d n) (x : InvariantPairApproximation k (d + 2) n) :
    ∀ᶠ y in 𝓝 x, PrescribedLocalFactors (Q.R'.K (Q.all x) (Q.all y)) (Q.ε' x) (Q.ε' y) :=
  (hE k d n Q).1 x

private lemma is_clopen_approximation_neighborhood (hC : polynomial_atlas_index_condition) (hE : endpoint_local_factors_of_germ) (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n) :
    IsClopen (approximation_neighborhood Q u) := by
  refine is_clopen_of_locally_constant_mem fun x => ?_
  filter_upwards [eventually_prescribed_local_factors hE Q x] with y hy
  simp only [approximation_neighborhood, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R'.K (Q.all x) (Q.all y), PrescribedLocalFactors.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R'.K (Q.all x) (Q.all y))⁻¹, PrescribedLocalFactors.trans' hC (PrescribedLocalFactors.inv' hC hy) hβ⟩

private def residual_pair_element (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n) (v : Fin k) (P : ResidualGroupTower (Q.ε' u) v) (x y : InvariantPairApproximation k (d + 2) n) : P.G :=
  open Classical in
  if x ∈ approximation_neighborhood Q u ∧ y ∈ approximation_neighborhood Q u then P.κ (Q.ε' x) (Q.R'.K (Q.all x) (Q.all y)) (Q.ε' y) else 1

private lemma kernel_continuity_of_tower (hC : polynomial_atlas_index_condition) (hE : endpoint_local_factors_of_germ) (Q : ExtendedRootCoordinates k d n) (szp_100 : Continuous Q.all)
    (u : InvariantPairApproximation k (d + 2) n) (v : Fin k) (P : ResidualGroupTower (Q.ε' u) v) : kernel_continuity_condition (residual_pair_element Q u v P) := by
  have h_mem_2487 := is_clopen_approximation_neighborhood hC hE Q u
  have hK := Q.R'.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold residual_pair_element
    split_ifs with h
    · rw [hK.1 (Q.all x)]
      exact ((P.exists_bihomogeneous_coordinates (Q.ε' x) h.1).2.1 1 (prescribed_local_factors_refl hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ approximation_neighborhood Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R'.K (Q.all x) (Q.all x'') = Q.R'.K (Q.all x') (Q.all x'') * Q.R'.K (Q.all x) (Q.all x') := by
        filter_upwards [(szp_100.tendsto x).eventually (hK.2 (Q.all x))] with x' h'
        exact (szp_100.tendsto x').eventually h'
      filter_upwards [h_mem_2487.isOpen.mem_nhds hx, eventually_prescribed_local_factors hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [h_mem_2487.isOpen.mem_nhds hx', eventually_prescribed_local_factors hE Q x', hk] with x'' hx'' nor_101 valuation_condition_of_analytic_hypotheses
      simp only [residual_pair_element, hx, hx', hx'', and_self, ite_true]
      rw [valuation_condition_of_analytic_hypotheses]
      exact ((P.exists_bihomogeneous_coordinates (Q.ε' x) hx).1 _ _ hc1).1 _ _ nor_101
    · have hO := h_mem_2487.isClosed.isOpen_compl
      filter_upwards [hO.mem_nhds hx] with x' hx'
      filter_upwards [hO.mem_nhds hx'] with x'' hx''
      rw [Set.mem_compl_iff] at hx' hx''
      simp only [residual_pair_element, hx, hx', hx'', and_false, ite_false, mul_one]

@[reducible] private def right_factor_action (B G : Type) [Group G] : MulAction G (B × G) where
  smul g z := (z.1, z.2 * g⁻¹)
  one_smul z := by
    show (z.1, z.2 * (1 : G)⁻¹) = z
    simp
  mul_smul g h z := by
    show (z.1, z.2 * (g * h)⁻¹) = (z.1, z.2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

private lemma local_transport_topology {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hcov : @IsCoveringMap (B × G) B t _ Prod.fst)
    (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)) :
    letI := t; letI := right_factor_action B G; IsInvariantCoveringOn G (Prod.fst : B × G → B) univ := by
  let _ : TopologicalSpace (B × G) := t
  let _ : MulAction G (B × G) := right_factor_action B G
  refine ⟨hcov.isCoveringMapOn, fun g => ?_, fun g z => rfl, fun x _ => ⟨(x, 1), rfl⟩, fun z z' _ hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨x, f⟩ := z
    show Tendsto (fun z : B × G => (z.1, z.2 * g⁻¹)) (𝓝 (x, f)) (𝓝 (x, f * g⁻¹))
    rw [hn, hn, tendsto_map'_iff]
    have e : ((fun z : B × G => (z.1, z.2 * g⁻¹)) ∘ fun x' => (x', K x x' • f)) =
        fun x' => (x', K x x' • (f * g⁻¹)) := by
      funext x'
      simp [smul_eq_mul, mul_assoc]
    rw [e]
    exact tendsto_map
  · obtain ⟨x, f⟩ := z
    obtain ⟨x', f'⟩ := z'
    have hx : x' = x := hz
    subst hx
    refine ⟨f'⁻¹ * f, ?_, fun g hg => ?_⟩
    · show (x', f * (f'⁻¹ * f)⁻¹) = (x', f')
      simp
    · have h2 : f * g⁻¹ = f' := congrArg Prod.snd (hg : (x', f * g⁻¹) = (x', f'))
      rw [← h2]
      group

private lemma eventually_curve_transport {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x))
    (γ : ℝ → B × G) (hγ : @Continuous _ _ _ t γ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = K (γ θ).1 (γ θ').1 * (γ θ).2 := by
  have hmem : range (fun x' => (x', K (γ θ).1 x' • (γ θ).2)) ∈ @nhds _ t (γ θ) := by
    have e := hn (γ θ).1 (γ θ).2
    rw [Prod.mk.eta] at e
    rw [e]
    exact mem_map.2 (univ_mem' fun x' => mem_range_self x')
  filter_upwards [(@Continuous.tendsto _ _ _ t γ hγ θ).eventually_mem hmem] with θ' h_loc_10794
  obtain ⟨x', hx'⟩ := h_loc_10794
  rw [← hx']
  simp [smul_eq_mul]

private lemma eq_of_local_transport {G : Type} [Group G] (L : ℝ → ℝ → G) (F F' : ℝ → G)
    (hF : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F θ' = L θ θ' * F θ) (hF' : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F' θ' = L θ θ' * F' θ)
    (h0 : F 0 = F' 0) (θ : ℝ) : F θ = F' θ := by
  have hs : IsClopen {θ | F θ = F' θ} := is_clopen_of_locally_constant_mem fun θ => by
    filter_upwards [hF θ, hF' θ] with θ' h1 h2
    simp only [h1, h2, mul_left_cancel_iff]
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | F θ = F' θ} := by
    rw [h]
    exact mem_univ θ
  exact hθ

private lemma continuous_automorphism_path_condition (hC : polynomial_atlas_index_condition) (hE : endpoint_local_factors_of_germ) (Q : ExtendedRootCoordinates k d n) (x : ℝ → InvariantPairApproximation k (d + 2) n)
    (hx : Continuous x) (f : ℝ → MulAut (Order.DirectionalValuationData (d + n + 2))) (hf : kernel_compatibility Q.R'.K (Q.all ∘ x) f)
    (eq_zero_of_rat_mul_integral : f 0 = 1) (θ : ℝ) : PrescribedLocalFactors (f θ) (Q.ε' (x 0)) (Q.ε' (x θ)) := by
  have hs : IsClopen {θ | PrescribedLocalFactors (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := is_clopen_of_locally_constant_mem fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_prescribed_local_factors hE Q (x θ))] with θ' h1 h2
    show PrescribedLocalFactors (f θ') _ _ ↔ PrescribedLocalFactors (f θ) _ _
    simp only [Function.comp_apply] at h1
    rw [h1]
    constructor
    · intro h
      have h3 := PrescribedLocalFactors.trans' hC h (PrescribedLocalFactors.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact PrescribedLocalFactors.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | PrescribedLocalFactors (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := by
    show PrescribedLocalFactors (f 0) _ _
    rw [eq_zero_of_rat_mul_integral]
    exact prescribed_local_factors_refl hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | PrescribedLocalFactors (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem continuity_finite_type_condition : curve_core_property := by
  intro exists_bounded_integral_vectors finite_filter_laws blo_104 hE k d n Q u v
  have hP := exists_bounded_integral_vectors.group_bound_data
  have h_loc_12429 := exists_bounded_integral_vectors.group_condition_2
  have hC := hP.carry
  have h_loc_10616 := blo_104 k d n Q
  obtain ⟨P⟩ := finite_filter_laws.finite_norm_bound_11 (d + n) (Fin k) (Q.ε' u) v (h_loc_10616.2 u).1 ((h_loc_10616.2 u).2.1 v).2
  have h_loc_5481 : IsClopen (approximation_neighborhood Q u) := is_clopen_approximation_neighborhood hC hE Q u
  obtain ⟨t, hcov, hn⟩ := h_loc_12429 (InvariantPairApproximation k (d + 2) n) P.G P.G (residual_pair_element Q u v P)
    (kernel_continuity_of_tower hC hE Q h_loc_10616.1 u v P)
  refine ⟨{
      G := P.G
      Z := InvariantPairApproximation k (d + 2) n × P.G
      top := t
      act := right_factor_action _ _
      π := Prod.fst
      principal := local_transport_topology _ t hcov hn
      N := P.N
      residual := P.residual
      anti := P.anti
      free := P.free
      T := P.T
      exists_universal_polynomial_system := P.act
      t₀ := P.pt (Q.ε' u) 1
      c := P.c
      norm_data := P.norm_data
      map_int_smul := P.map_int_smul }, approximation_neighborhood Q u, ⟨1, prescribed_local_factors_refl hC _⟩, h_loc_5481, ?_⟩
  intro x φ g hx hx0 hφ hg
  obtain ⟨f, hf, eq_zero_of_rat_mul_integral, hf2⟩ := hφ
  obtain ⟨γ, h_loc_1431, h_mem_16, h_loc_22332⟩ := hg
  have h_mem_1366 : ∀ θ, x θ ∈ approximation_neighborhood Q u := by
    have h := (h_loc_5481.preimage hx).eq_univ ⟨0, hx0⟩
    intro θ
    have : θ ∈ x ⁻¹' approximation_neighborhood Q u := h ▸ mem_univ θ
    exact this
  have h_loc_3012 := continuous_automorphism_path_condition hC hE Q x hx f hf eq_zero_of_rat_mul_integral
  have h_loc_11455 := P.exists_bihomogeneous_coordinates (Q.ε' (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε' (x 0)) (f θ) (Q.ε' (x θ)) with h_arg_13479
  have h_loc_19838 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = residual_pair_element Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_prescribed_local_factors hE Q (x θ))] with θ' h1 h2
    simp only [E, residual_pair_element, h_mem_1366 θ, h_mem_1366 θ', and_self, ite_true]
    rw [h1]
    exact (h_loc_11455.1 (f θ) (Q.ε' (x θ)) (h_loc_3012 θ)).1 _ _ h2
  have h_loc_4727 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = residual_pair_element Q u v P (x θ) (x θ') * (γ θ).2 := by
    intro θ
    filter_upwards [eventually_curve_transport _ t hn γ h_loc_1431 θ] with θ' h
    have e1 : (γ θ).1 = x θ := h_mem_16 θ
    have e2 : (γ θ').1 = x θ' := h_mem_16 θ'
    rwa [e1, e2] at h
  have h_loc_1940 : E 0 = 1 := by
    simp only [E, eq_zero_of_rat_mul_integral]
    exact (h_loc_11455.2.1 1 (prescribed_local_factors_refl hC _)).2 fun _ _ => rfl
  have hFE : ∀ θ, (γ θ).2 = E θ * (γ 0).2 := fun θ =>
    eq_of_local_transport (fun a b => residual_pair_element Q u v P (x a) (x b)) (fun θ => (γ θ).2) (fun θ => E θ * (γ 0).2) h_loc_4727
      (fun θ => (h_loc_19838 θ).mono fun θ' h => by rw [h, mul_assoc]) (by simp [h_loc_1940]) θ
  have h2 : γ (2 * Real.pi) = ((γ 0).1, (γ 0).2 * g⁻¹) := h_loc_22332
  have hx2 : x (2 * Real.pi) = x 0 := by
    rw [← h_mem_16 (2 * Real.pi), ← h_mem_16 0]
    show (γ (2 * Real.pi)).1 = (γ 0).1
    rw [h2]
  have hφc : PrescribedLocalFactors φ (Q.ε' (x 0)) (Q.ε' (x 0)) := by
    have := h_loc_3012 (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε' (x 0)) φ (Q.ε' (x 0)) * (γ 0).2 * g) := by
          group
      _ = _ := by rw [← h]; group
  refine ⟨?_, ?_⟩
  · rw [← (h_loc_11455.2.1 φ hφc), hg']
    constructor
    · intro h
      have := congrArg (fun y => (γ 0).2 * y * (γ 0).2⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      simp [h]
  · intro w n hw hφw
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε' (x 0)) (φ w), fun s => ?_⟩
    have h1 := (h_loc_11455.1 φ (Q.ε' (x 0)) hφc).2 w hw
    have h3 := h_loc_11455.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.map_int_smul (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring
end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
