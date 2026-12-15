import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open w_arith.PolynomialLinearAlgebra_1.Order FiniteGroupBounds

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

variable {k d : ℕ}

private lemma continuous_window_root : Continuous (Num_100.exists_integral_polynomial_simple_root : Num_100 k d → Isn_100 d) :=
  ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def approximation_neighborhood (Q : NormalLevelSubgroup k d) (u : Num_100 k d) : Set (Num_100 k d) := {x | ∃ β, PrescribedLocalFactors β (Q.ε x) (Q.ε u)}

private lemma eventually_prescribed_local_factors (hE : analytic_differential_condition_1) (Q : NormalLevelSubgroup k (d + 2)) (x : Num_100 k (d + 2)) :
    ∀ᶠ y in 𝓝 x, PrescribedLocalFactors (Q.R.K x.exists_integral_polynomial_simple_root y.exists_integral_polynomial_simple_root) (Q.ε x) (Q.ε y) :=
  (hE k d Q).1 x

private lemma is_clopen_approximation_neighborhood (hC : polynomial_atlas_index_condition) (hE : analytic_differential_condition_1) (Q : NormalLevelSubgroup k (d + 2)) (u : Num_100 k (d + 2)) :
    IsClopen (approximation_neighborhood Q u) := by
  refine is_clopen_of_locally_constant_mem fun x => ?_
  filter_upwards [eventually_prescribed_local_factors hE Q x] with y hy
  simp only [approximation_neighborhood, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R.K x.exists_integral_polynomial_simple_root y.exists_integral_polynomial_simple_root, PrescribedLocalFactors.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R.K x.exists_integral_polynomial_simple_root y.exists_integral_polynomial_simple_root)⁻¹, PrescribedLocalFactors.trans' hC (PrescribedLocalFactors.inv' hC hy) hβ⟩

private lemma not_closed_of_not_closed (hW : finite_norm_bound_2) (hF : card_eq_iff_closed) (Q : NormalLevelSubgroup k (d + 2)) (u : Num_100 k (d + 2)) (v : Fin k) :
    ¬Closed_1 (Q.ε u) .univ v := by
  intro wed_100
  have h_loc_4060 : edge_family_condition (Q.ε u) := (Q.edges u).1
  have szp_100 : ∀ w, Closed_1 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_loc_4060.2 v w
    obtain ⟨n, hn, hn1⟩ := wed_100
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_loc_13220 : paired_branch_step (Q.ε u) v (card_le_of_derivative_lower_bound .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (card_le_of_derivative_lower_bound .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (card_le_of_derivative_lower_bound .univ ^ n)).1 (card_le_of_derivative_lower_bound .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (card_le_of_derivative_lower_bound .univ ^ m)).1 (card_le_of_derivative_lower_bound .univ ^ n)).2
    rw [h_loc_13220, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_loc_4060.1).2 szp_100
  have hc : 0 < selected_edge_count (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold selected_edge_count
    have : Nonempty (Quot fun v w => paired_branch_step (Q.ε u) v (card_le_of_derivative_lower_bound (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.prime_matrix_condition_of_siegel_geometry
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private def residual_pair_element (Q : NormalLevelSubgroup k d) (u : Num_100 k d) (v : Fin k) (P : ResidualGroupTower (Q.ε u) v) (x y : Num_100 k d) : P.G :=
  open Classical in
  if x ∈ approximation_neighborhood Q u ∧ y ∈ approximation_neighborhood Q u then P.κ (Q.ε x) (Q.R.K x.exists_integral_polynomial_simple_root y.exists_integral_polynomial_simple_root) (Q.ε y) else 1

private lemma kernel_continuity_of_tower (hC : polynomial_atlas_index_condition) (hE : analytic_differential_condition_1) (Q : NormalLevelSubgroup k (d + 2)) (u : Num_100 k (d + 2))
    (v : Fin k) (P : ResidualGroupTower (Q.ε u) v) : kernel_continuity_condition (residual_pair_element Q u v P) := by
  have h_mem_2487 := is_clopen_approximation_neighborhood hC hE Q u
  have hK := Q.R.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold residual_pair_element
    split_ifs with h
    · rw [hK.1 x.exists_integral_polynomial_simple_root]
      exact ((P.exists_bihomogeneous_coordinates (Q.ε x) h.1).2.1 1 (prescribed_local_factors_refl hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ approximation_neighborhood Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R.K x.exists_integral_polynomial_simple_root x''.exists_integral_polynomial_simple_root = Q.R.K x'.exists_integral_polynomial_simple_root x''.exists_integral_polynomial_simple_root * Q.R.K x.exists_integral_polynomial_simple_root x'.exists_integral_polynomial_simple_root := by
        filter_upwards [(continuous_window_root.tendsto x).eventually (hK.2 x.exists_integral_polynomial_simple_root)] with x' h'
        exact (continuous_window_root.tendsto x').eventually h'
      filter_upwards [h_mem_2487.isOpen.mem_nhds hx, eventually_prescribed_local_factors hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [h_mem_2487.isOpen.mem_nhds hx', eventually_prescribed_local_factors hE Q x', hk] with x'' hx'' nor_101 valuation_condition_of_analytic_hypotheses
      simp only [residual_pair_element, hx, hx', hx'', and_self, ite_true]
      rw [valuation_condition_of_analytic_hypotheses]
      exact ((P.exists_bihomogeneous_coordinates (Q.ε x) hx).1 _ _ hc1).1 _ _ nor_101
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

private lemma continuous_automorphism_path_condition (hC : polynomial_atlas_index_condition) (hE : analytic_differential_condition_1) (Q : NormalLevelSubgroup k (d + 2)) (x : ℝ → Num_100 k (d + 2))
    (hx : Continuous x) (f : ℝ → MulAut (Order.DirectionalValuationData (d + 2))) (hf : kernel_compatibility Q.R.K (fun θ => (x θ).exists_integral_polynomial_simple_root) f)
    (eq_zero_of_rat_mul_integral : f 0 = 1) (θ : ℝ) : PrescribedLocalFactors (f θ) (Q.ε (x 0)) (Q.ε (x θ)) := by
  have hs : IsClopen {θ | PrescribedLocalFactors (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := is_clopen_of_locally_constant_mem fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_prescribed_local_factors hE Q (x θ))] with θ' h1 h2
    show PrescribedLocalFactors (f θ') _ _ ↔ PrescribedLocalFactors (f θ) _ _
    rw [h1]
    constructor
    · intro h
      have h3 := PrescribedLocalFactors.trans' hC h (PrescribedLocalFactors.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact PrescribedLocalFactors.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | PrescribedLocalFactors (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    show PrescribedLocalFactors (f 0) _ _
    rw [eq_zero_of_rat_mul_integral]
    exact prescribed_local_factors_refl hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | PrescribedLocalFactors (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem continuous_finite_set_condition : scale_hierarchy_condition := by
  intro hP h_loc_12429 hE k d Q u v
  have hC := hP.carry
  obtain ⟨P⟩ := hP.group d (Fin k) (Q.ε u) v (Q.edges u).1 (not_closed_of_not_closed hP.translation_bound_of_steps hP.system_condition Q u v)
  have h_loc_5481 : IsClopen (approximation_neighborhood Q u) := is_clopen_approximation_neighborhood hC hE Q u
  obtain ⟨t, hcov, hn⟩ := h_loc_12429 (Num_100 k (d + 2)) P.G P.G (residual_pair_element Q u v P)
    (kernel_continuity_of_tower hC hE Q u v P)
  refine ⟨{
      G := P.G
      Z := Num_100 k (d + 2) × P.G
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
      t₀ := P.pt (Q.ε u) 1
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
  have h_loc_11455 := P.exists_bihomogeneous_coordinates (Q.ε (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε (x 0)) (f θ) (Q.ε (x θ)) with h_arg_13479
  have h_loc_19838 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = residual_pair_element Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (eventually_prescribed_local_factors hE Q (x θ))] with θ' h1 h2
    simp only [E, residual_pair_element, h_mem_1366 θ, h_mem_1366 θ', and_self, ite_true]
    rw [h1]
    exact (h_loc_11455.1 (f θ) (Q.ε (x θ)) (h_loc_3012 θ)).1 _ _ h2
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
  have hφc : PrescribedLocalFactors φ (Q.ε (x 0)) (Q.ε (x 0)) := by
    have := h_loc_3012 (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2 * g) := by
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
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε (x 0)) (φ w), fun s => ?_⟩
    have h1 := (h_loc_11455.1 φ (Q.ε (x 0)) hφc).2 w hw
    have h3 := h_loc_11455.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.map_int_smul (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
