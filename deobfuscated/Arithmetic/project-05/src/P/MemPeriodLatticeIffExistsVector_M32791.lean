import P.LocalHolomorphicRepresentatives_M26766
import P.ExistsIntegralPolynomialRelation_M20645
import P.ExistsPreimageOfAlgebraic_M84228
import P.ThetaPeriodValueNeZero_M94179
import P.MatrixBoundOfSplitMap_M98138

section

open ExplicitBounds_1.sequence_relation_property ExplicitBounds_1.AnalyticDifferentials_1
namespace ExplicitBounds_1.SchemeDifferential_1

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def complex_chart_term (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem complex_chart_term_smul_smul (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : complex_chart_term d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * complex_chart_term d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [complex_chart_term, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem differentiable_on_finset_prod {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem differentiable_local_expression {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => complex_chart_term d β (τ z) (y z) (b z)) V :=
  ((differentiable_on_finset_prod _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure HolomorphicCoordinateData (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  exists_finite_valuation_neighborhood : IsOpen A
  exists_finite_valuation_cover_2 : IsCompact D
  differentiable_on : DifferentiableOn ℂ τ A
  exists_gl_of_dyadic_inverse : Differentiable ℂ y
  local_orbit_comparison : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  eve_101 : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def auxiliary_form_value (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * complex_chart_term d β (τ z) (y z) 1

theorem HolomorphicCoordinateData.exists_local_exponential_bound (h : HolomorphicCoordinateData A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖auxiliary_form_value τ y d c z‖ ≤ C ^ d * ‖auxiliary_form_value τ y d c w‖ := by
  choose V b p half_support_integral paired_coordinate_map_2 evr_100 p1 blm_100 def_100 using h.loc
  choose K N K1 exists_symplectic_action_with_shift K2 prime_level_subgroup_1 using fun x => exists_compact_nonvanishing_control (half_support_integral x) (paired_coordinate_map_2 x) (evr_100 x)
    (blm_100 x x (paired_coordinate_map_2 x))
  obtain ⟨T, -, hT⟩ := h.exists_finite_valuation_cover_2.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (exists_symplectic_action_with_shift x)) ((half_support_integral x).mem_nhds (paired_coordinate_map_2 x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (def_100 x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := h.local_orbit_comparison z
  obtain ⟨γ, h_mem_1711, h_loc_19751⟩ := h.eve_101 l l1
  obtain ⟨x, x1, deformed_anticommutator⟩ := Set.mem_iUnion₂.1 (hT exists_square_decomposition_of_quartic)
  obtain ⟨K', N', shifted_commutator_sandwich_eq_zero, n1, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ :=
    exists_compact_nonvanishing_control ((isOpen_interior.inter (half_support_integral x)).inter h.exists_finite_valuation_neighborhood)
    ⟨deformed_anticommutator, (h_loc_19751 _).1.1 (by simpa using hz)⟩ ((evr_100 x).mono fun _ h => h.1.2) (blm_100 x _ deformed_anticommutator.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((evr_100 x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := shifted_commutator_sandwich_eq_zero.exists_bound_of_continuousOn (((evr_100 x).continuousOn.mono
    fun w hw => (mul_106 w hw).1.1.2).inv₀ fun w hw => (mul_106 w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (h_mem_1711.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have differentiable_on := h.differentiable_on
  have dp := p1 x
  have exists_gl_of_dyadic_inverse := h.exists_gl_of_dyadic_inverse
  have pulled_back_operator_condition := evr_100 x
  obtain ⟨w, tez_100, twm_100⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection (auxiliary_form_value τ y d c) (DifferentiableOn.mono (by
    unfold auxiliary_form_value
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', analytic_tensor_entry, invariant_period_coefficient⟩ := prime_level_subgroup_1 x (fun z => ∑ β, c β * complex_chart_term d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (mul_106 w tez_100).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * complex_chart_term d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * auxiliary_form_value τ y d c w := fun w a a' => by
    rw [(def_100 x w a a').2, auxiliary_form_value, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := complex_chart_term_smul_smul d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : auxiliary_form_value τ y d c z' = γ (z' - l) ^ d * auxiliary_form_value τ y d c (z' - l) := by
    rw [auxiliary_form_value, auxiliary_form_value, Finset.mul_sum, ← sub_add_cancel z' l, (h_loc_19751 _).2.1,
      (h_loc_19751 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := complex_chart_term_smul_smul d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 analytic_tensor_entry, ?_⟩
  rw [e w (mul_106 w tez_100).1.1.2 (mul_106 w tez_100).2, e w' (K2 x w' analytic_tensor_entry).1 (K2 x w' analytic_tensor_entry).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (mul_106 w tez_100).2) _), ← inv_pow,
    ← norm_inv] at invariant_period_coefficient
  have a1 := hM w' analytic_tensor_entry
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w tez_100
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have le_one_sub_inv_mul := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (twm_100.trans (invariant_period_coefficient.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem HolomorphicCoordinateData.vanishes_of_high_order_decay (h : HolomorphicCoordinateData A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => auxiliary_form_value τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, auxiliary_form_value τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h.exists_local_exponential_bound
  obtain ⟨δ, δ0, hδ⟩ := shifted_commutator_sandwich_eq_zero.exists_cthickening_subset_open h.exists_finite_valuation_neighborhood mul_106
  obtain ⟨S, a1, a2, a3⟩ := shifted_commutator_sandwich_eq_zero.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖auxiliary_form_value τ y d c z‖ ≤ 2 ^ (L * d) * ‖auxiliary_form_value τ y d c w‖ := by
    choose! N exists_symplectic_action_with_shift C hC using ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    obtain ⟨T, t1, t2⟩ := (shifted_commutator_sandwich_eq_zero.cthickening (r := δ)).elim_nhds_subcover N fun x hx => exists_symplectic_action_with_shift x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, deformed_anticommutator⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z deformed_anticommutator).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans mul_106, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have transfer_definable_iff_from_distinguished_model : DifferentiableOn ℂ (auxiliary_form_value τ y d c) A := by
    have differentiable_on := h.differentiable_on
    have exists_gl_of_dyadic_inverse := h.exists_gl_of_dyadic_inverse
    unfold auxiliary_form_value
    fun_prop
  replace hL := hL d c
  clear hC
  generalize auxiliary_form_value τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := shifted_commutator_sandwich_eq_zero.exists_isMaxOn ⟨k, hk⟩ (transfer_definable_iff_from_distinguished_model.continuousOn.mono mul_106).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 map_zeta_ratio_inv_action)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have symmetric_shear_conjugation : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (transfer_definable_iff_from_distinguished_model.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [symmetric_shear_conjugation, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (determinant_product_equations_of_fintype hk) (by positivity)))
    (by
      simp only [symmetric_shear_conjugation, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [symmetric_shear_conjugation, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := determinant_product_equations_of_fintype hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem HolomorphicCoordinateData.exists_coordinate_ratio_relation (h : HolomorphicCoordinateData A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.vanishes_of_high_order_decay
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => exists_jet_constraints_for_vanishing (fun β x =>
    complex_chart_term k β (τ x) (y x) 1) (a := a)
    (fun β => analytic_on_nhd_of_differentiable_on_2 h.exists_finite_valuation_neighborhood (by
      have differentiable_on := h.differentiable_on
      have exists_gl_of_dyadic_inverse := h.exists_gl_of_dyadic_inverse
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have embed_doubled_index : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu frame_residual => ?_⟩
  · simpa [coeff_sum, coeff_monomial, embed_doubled_index.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k frame_residual) ?_
  rw [mul_zero, ← this, auxiliary_form_value, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, complex_chart_term, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ frame_residual (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end ExplicitBounds_1.SchemeDifferential_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}

theorem mem_period_lattice_iff_exists_vector {x : period_coordinate_space (Fin g)} :
    x ∈ period_lattice_1 g ↔ ∃ l, x = period_lattice_vector l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [period_lattice_vector]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [period_lattice_vector]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [period_lattice_vector]⟩

def period_coordinate_hom (g : ℕ) : matrix_parameter_space (Fin g) →+ period_coordinate_space (Fin g) :=
  AddMonoidHom.mk' geometric_differential fun a b => by ext <;> simp [geometric_differential]

theorem smul_differential_mem_lattice_iff {n : ℕ} {a : matrix_parameter_space (Fin g)} :
    n • geometric_differential a ∈ period_lattice_1 g ↔ n • a ∈ prime_matrix_lattice _ := by
  rw [mem_period_kernel_iff, ← mem_period_lattice_iff_exists_vector]
  exact iff_of_eq (congrArg _ (map_nsmul (period_coordinate_hom g) n a).symm)

theorem differential_mem_period_lattice_iff {a : matrix_parameter_space (Fin g)} :
    geometric_differential a ∈ period_lattice_1 g ↔ a ∈ prime_matrix_lattice _ := by
      simpa using smul_differential_mem_lattice_iff (n := 1)

theorem exists_preimage_of_multiple_mem_lattice {n : ℕ} (hn : n ≠ 0) {x : period_coordinate_space (Fin g)}
    (h : n • x ∈ period_lattice_1 g) : ∃ a, geometric_differential a = x := by
  obtain ⟨l, hl⟩ := mem_period_lattice_iff_exists_vector.1 h
  exact exists_differential_of_admissible_periods ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_lattice_preserving_map {U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space
    (Fin g)} (h : ∀ l ∈ period_lattice_1 g, U l ∈ period_lattice_1 g) :
    ∃ U' : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g),
      (∀ a, geometric_differential (U' a) = U (geometric_differential a)) ∧ ∀ l ∈ prime_matrix_lattice _,
      U' l ∈ prime_matrix_lattice _ := by
  choose f hf using fun a : matrix_parameter_space (Fin g) => show ∃ b, period_coordinate_hom g b = U (period_coordinate_hom g a) by
    obtain ⟨m, m0, hm⟩ := exists_nonzero_smul_mem_matrix_set a
    exact exists_preimage_of_multiple_mem_lattice m0 (map_nsmul U m _ ▸ h _
      (smul_differential_mem_lattice_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => geometric_differential_injective (show period_coordinate_hom g _ = period_coordinate_hom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => differential_mem_period_lattice_iff.1 ?_⟩
  exact (congrArg (· ∈ period_lattice_1 g) (hf l)).mpr (h _ (differential_mem_period_lattice_iff.2 hl))

theorem theta_value_of_lattice_multiple (h : is_period_matrix Ω) {n : ℕ} (hn : n ≠ 0)
    {U : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ prime_matrix_lattice _ → U a - a ∈ prime_matrix_lattice _)
      {a : matrix_parameter_space (Fin g)} (ha : n • a ∈ prime_matrix_lattice _) :
    theta_value_1 Ω (geometric_differential (U a)) = theta_value_1 Ω (geometric_differential a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := lattice_pairings_integral ha hμ
  have := (even_theta_relations h one_ne_zero).eve_101 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + matrix_parameter_pairing a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [matrix_parameter_pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, complex_phase_eq_of_even_shift_1 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), complex_phase_zero, one_mul]

end ExplicitBounds_1.SchemeDifferential_1

end

section

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : period_coordinate_space (Fin g)} {n : ℕ}

theorem mem_period_lattice_iff_exists_vector_1 : a ∈ period_lattice_1 g ↔ ∃ l, period_lattice_vector l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' period_lattice_vector fun _ _ =>
    period_lattice_vector_add _ _).range.closure_eq a :)

noncomputable def genus_differential_data (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem genus_differential_mem_period_lattice (i) : genus_differential_data g i ∈ period_lattice_1 g := by
  rcases i with i | i
  · exact mem_period_lattice_iff_exists_vector_1.2 ⟨(Pi.single i 1, 0), by
      rw [period_lattice_vector_single]; ext j <;> simp [genus_differential_data]⟩
  · exact mem_period_lattice_iff_exists_vector_1.2 ⟨(0, Pi.single i 1), by
      rw [period_lattice_vector_single_1]; ext j <;> simp [genus_differential_data]⟩

theorem period_lattice_le_of_generators {G : AddSubgroup (period_coordinate_space (Fin g))} (h : ∀ i,
    genus_differential_data g i ∈ G) : period_lattice_1 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_period_lattice_iff_exists_vector_1.1 ha
  rw [← (genus_differential_data g).sum_repr (period_lattice_vector l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [genus_differential_data, period_lattice_vector, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [genus_differential_data, period_lattice_vector, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem period_relation_iff_base_change (hσ : ∀ z ∈ M, σ (e z) = e z) :
    period_map_condition_1 j σ a a' ↔ variety_base_change.map_abelian_variety_points B _ (aut_comp_base_embedding hσ) (j a) = j a' :=
  ⟨fun k => variety_base_change.ext k, fun k => congrArg variety_base_change.point_morphism k⟩

noncomputable def period_pairing_2 (g : ℕ) : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * real_pairing a b) (fun _ _ _ => by
    rw [real_pairing_add_left, mul_add])
    (fun _ _ _ => by rw [real_pairing_smul_left_1, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [real_pairing_add_right_1, mul_add])
    fun _ _ _ => by rw [real_pairing_smul_right_2, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (period_coordinate_space (Fin g))}

theorem genus_matrix_unique {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • genus_differential_data g i) (m • genus_differential_data g i') = A' (m • genus_differential_data g i)
      (m • genus_differential_data g i')) : A = A' :=
  LinearMap.ext_basis (genus_differential_data g) (genus_differential_data g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end ExplicitBounds_1.SchemeDifferential_1

end

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}

theorem exists_period_vector_of_mem_lattice {a : period_coordinate_space (Fin g)} (h : a ∈ period_lattice_1 g) :
    ∃ l, period_lattice_vector l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, period_lattice_vector_zero⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, period_lattice_vector_add l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [period_lattice_vector]⟩

theorem period_lattice_image_condition (A : period_coordinate_space (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    is_full_lattice ((period_lattice_1 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := exists_period_vector_of_mem_lattice ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (period_lattice_vector l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (period_lattice_vector l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, pair_eq_code_of_equality, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := linear_map_eq_zero_of_vanish_on_periods (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact pair_eq_code_of_equality (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem exists_continuous_theta_multiplier (h : is_period_matrix Ω) {l : period_coordinate_space (Fin g)}
    (hl : l ∈ period_lattice_1 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, theta_term 4 Ω (z + period_vector Ω l) = c z • theta_term 4 Ω z := by
  obtain ⟨l, rfl⟩ := exists_period_vector_of_mem_lattice hl
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  refine ⟨fun z =>
    (complex_phase (((4 : ℕ) : ℂ) ^ 2 * (complexify_vector_1 (P.symm z + period_lattice_vector l).1 ⬝ᵥ P
      (P.symm z + period_lattice_vector l))))⁻¹ *
    (complex_phase (((4 : ℕ) : ℂ) ^ 2 * real_pairing (P.symm z) (period_lattice_vector l)) *
      complex_phase (((4 : ℕ) : ℂ) ^ 2 * (complexify_vector_1 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := differentiable_complex_phase.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => complex_phase_ne_zero _) ?_ <;>
      simp only [real_pairing, complexify_vector_1, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.theta_period_value_translate (m := 4) (by decide) a l
    rw [h.theta_eq_phase_smul,
      h.theta_eq_phase_smul, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (complex_phase_ne_zero _)]

theorem projective_addition_law_conjugate {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : ProjectiveAdditionLaw 2 x) (σ : RingAut ℂ) :
    ProjectiveAdditionLaw 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end ExplicitBounds_1.SchemeDifferential_1

end

end
