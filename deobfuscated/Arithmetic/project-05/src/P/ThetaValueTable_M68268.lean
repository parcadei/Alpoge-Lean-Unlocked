import P.CompatiblePolynomialPresentation_M27302
import P.ExistsBoundAfterMatrixMap_M97574
import P.Eval2PderivSumSmulMap_M87860
import P.ExistsCommonNumberField_M89450
import P.ResidueMatrixBound_M91796

section

open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.AnalyticDifferentials_1 ExplicitBounds_1.SchemeModel
namespace NumberFieldEmbeddings_1

open Filter Topology MvPolynomial

theorem com_107 {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K,
      z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have sta_101 {P Q : D → E} {w} (coordinate_field_const : ContinuousAt P w) (differential_coefficient_eval : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w,
    G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (coordinate_field_const.sub differential_coefficient_eval).tendsto).eventually discrete] with z
      z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P relation_witness_weight hP using lift
  have mab_100 (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(relation_witness_weight w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact sta_101 (relation_witness_weight z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (relation_witness_weight w).fderiv.differentiableAt.congr_of_eventuallyEq (mab_100 w)
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (sta_101 (relation_witness_weight w).continuousAt ((relation_witness_weight _).continuousAt.comp c) (hP w) ?_).trans
      (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by
      simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ :=
      Metric.eventually_nhds_iff_ball.1 ((relation_witness_weight w).eventually_analyticAt.and (mab_100 w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x =>
      P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt,
          (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : rational_alg_closure →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

private theorem conjugate_coordinate_iff_sub_mem_lattice (h : NonvanishingHolomorphicLift e Λ f) {z z' w : Fin g →
    ℂ} (a : conjugate_coordinate_condition f σ z w) : conjugate_coordinate_condition f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := projective_scalar_ne_zero_2 h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem exists_analytic_addition_chart (h : NonvanishingHolomorphicLift e Λ f) {Z W : (Fin g → ℂ) → Fin g →
    ℂ} (int_109 : ∀ w, conjugate_coordinate_condition f σ (Z w) w)
    (hW : ∀ z, conjugate_coordinate_condition f σ z (W z)) (y : Fin 2 → Fin g → ℂ) :
      ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ :=
    h.holomorphic_lift_relation_of_linear_map h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) :=
    eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have pri_104 : Differentiable ℂ F := differentiable_pi.2 fun i => differentiable_mv_polynomial_eval_2 _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have estimate_of_bounded_index : AnalyticAt ℂ F y :=
    analytic_on_nhd_of_differentiable_on isOpen_univ pri_104.differentiableOn y trivial
  choose c hc using int_109
  have conj (x : Fin 2 → Fin g → ℂ) (i) :
    σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (multihomogeneous_eval_smul _ (hom i) (x := fun j => f (x j)) (x' :=
      fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (prod_pow_ne_zero d fun j =>
      projective_scalar_ne_zero_2 h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, relation_witness_weight, -, -, exists_chart_for_parameter_fiber⟩ :=
    Pro_100.exists_siegel_combination_matrix ⟨h.diff, h.ne, h.scalar_eq_zero_of_tangent_relation, h.inj, h.exists_finite_valuation_cover_2⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at relation_witness_weight exists_chart_for_parameter_fiber
  refine ⟨P ∘ F, relation_witness_weight.comp estimate_of_bounded_index, ?_⟩
  filter_upwards [estimate_of_bounded_index.continuousAt.eventually exists_chart_for_parameter_fiber, estimate_of_bounded_index.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem exists_quotient_hom_of_conjugate (h : NonvanishingHolomorphicLift e Λ f) (lie_comparison_of_sequence_inclusion : ∀ z, ∃ w,
    conjugate_coordinate_condition f σ z w) (exists_theta_mem_mul_with_smul_identity : ∀ w, ∃ z, conjugate_coordinate_condition f σ z w)
    (origin : conjugate_coordinate_condition f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, quotient_equivariance f σ φ := by
  refine exists_add_hom_quotient h lie_comparison_of_sequence_inclusion (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using lie_comparison_of_sequence_inclusion
  choose Z int_109 using exists_theta_mem_mul_with_smul_identity
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : conjugate_coordinate_condition f σ z (x 0))
    (a' : conjugate_coordinate_condition f σ z' (x 1)) :
      conjugate_coordinate_condition f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine conjugate_coordinate_iff_sub_mem_lattice_1 h ((conjugate_coordinate_iff_sub_mem_lattice h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((conjugate_coordinate_iff_sub_mem_lattice h (int_109 _)).1 a) ((conjugate_coordinate_iff_sub_mem_lattice h (int_109 _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.exists_finite_valuation_cover_2
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := com_107 (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (Pro_100.eventually_zero_of_represents_zero ⟨h.diff, h.ne, h.scalar_eq_zero_of_tangent_relation, h.inj, h.exists_finite_valuation_cover_2⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v wed_100 => (law (x + v) ((conjugate_coordinate_iff_sub_mem_lattice_1 h (int_109 _)).2 (by
      simpa using wed_100 0 trivial))
      ((conjugate_coordinate_iff_sub_mem_lattice_1 h (int_109 _)).2 (by
        simpa using wed_100 1 trivial))).1 (hW _)) (exists_analytic_addition_chart h int_109 hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add,
    ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.SchemeModel
namespace NumberFieldEmbeddings_1

theorem bounded_parameter_field_condition (K : faltings_data) [NumberField K] {e : base_field →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : Pro_100 f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, is_etale_polynomial_presentation e y (f z))
    (der_100 : ∀ σ : fixing_subgroup (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AbelianVariety_2 K) (F : Com_100 A e g) (c : AffineRatioCover A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, is_etale_polynomial_presentation e y (f z) → ∃ P,
        integral_realization_type.map_abelian_variety_points A e rfl P = F.exp (T z)) ∧
        (∀ (P : faltings_model_data A) y z, integral_realization_type.map_abelian_variety_points A e rfl P = F.exp (T z) →
          (c.represents_in_ratio_cover P.point_morphism y ↔ is_etale_polynomial_presentation e y (f z))) ∧
        ∀ (P : faltings_model_data A) (y : Fin m → base_field) (s : faltings_field_data K),
          c.represents_in_ratio_cover P.point_morphism y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : NonvanishingHolomorphicLift e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.exists_surjective_chart_isomorphism K fun σ hσ => by
    let τ : fixing_subgroup (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_quotient_hom_of_conjugate tor (der_100 τ).2 (fun w => ?_) (der_100 τ).1
    obtain ⟨z, a, q⟩ := (der_100 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (projective_scalar_ne_zero_2 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : faltings_bound ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.variety_complexity_eq_finrank tor).trans (by simp)
  obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_of_abelian_exp tor (w := F.exp) ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.has_point_coordinates P.point_morphism y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.projective_point_algebraic_iff z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).represents_iff_exists_unit_smul.1 (AffineCoordinateCover.has_point_coordinates.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      AffineCoordinateCover.has_point_coordinates.ten_variable_degree_induction c (algebraMap K base_field) e (P := (u z).point_morphism_1)
      ((hu.co z).represents_iff_exists_unit_smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      base_change_points_apply B e ((variety_base_change.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.has_point_coordinates (s • P).point_morphism fun i => s.1 (y i) :=
      AffineCoordinateCover.has_point_coordinates.map c (s.1 : base_field →+* base_field) k
    refine ⟨fun q i j => ?_, fun q => AffineCoordinateCover.has_point_coordinates.ext c (P := (s • P).point_morphism_1)
      (Q := P.point_morphism_1) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.represents_iff_exists_unit_smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.represents_iff_exists_unit_smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero),
        funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix NumberField IntermediateField

def valuation_compatible_subalgebra (n : ℕ) (u : base_field) (v : Set base_field) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def algebraic_label_condition_1 (n : ℕ) {g : ℕ} (y : paired_residue_indices (Fin g) 8 → base_field) : Prop :=
  ∀ a b : paired_residue_indices (Fin g) 8,
    valuation_compatible_subalgebra n (y a) (y '' {b' | ∃ t, integer_series_to_laurent b' = integer_series_to_laurent b + 2 • t})

def place_action_condition (n : ℕ) (z : base_field) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : base_field →+* PadicAlgCl p) (γ : RingAut base_field),
  n < p → padic_galois_compatibility ι 1 γ → γ z = z

def algebraic_coefficient_condition {g N M s : ℕ} (w : paired_residue_indices (Fin g) s → paired_residue_indices (Fin g) N → base_field) : Prop :=
  ∃ (e : base_field →+* ℂ) (Ω : _) (κ : ℂ),
  is_period_matrix Ω ∧ κ ≠ 0 ∧ ∀ l b, exi_109 N Ω (torsion_card_le_degree_pow M (integer_series_to_laurent l)) b = κ * e (w l b)

structure The_100 (g k m : ℕ) where
  classes : Set (paired_residue_indices (Fin g) k)
  table : paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k) → paired_residue_indices (Fin g) (16 * k) → base_field
  theta_coefficient : paired_residue_indices (Fin g) 8 → base_field
  value : Fin m → paired_residue_indices (Fin g) (16 * k * extension_degree_bound g k) → base_field
  origin : Fin m → base_field
  filtered_piece_le_homogeneous_image : List ((Fin (polynomial_level_bound g (16 * k)) → Fin m) → base_field)

namespace The_100

variable {g k m : ℕ} (c : The_100 g k m)

def invariant_moment_condition (b : paired_residue_indices (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (integer_series_to_laurent b).1 ⬝ᵥ (integer_series_to_laurent a).2 - (integer_series_to_laurent b).2 ⬝ᵥ
    (integer_series_to_laurent a).1

structure theta_value_entry_nonvanishing (K : faltings_data) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, integer_series_to_laurent a = 0
  finite_relations_of_dvd_level : algebraic_coefficient_condition (M := extension_degree_bound g k) c.table
  integral_solution_of_inverse_matrices : Submodule.span base_field (Set.range c.value) = Submodule.span base_field ((fun b l =>
    c.table l b) '' {b | c.invariant_moment_condition b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔
    v ∈ Submodule.span base_field {Q | Q ∈ c.filtered_piece_le_homogeneous_image}
  exists_bounded_rational_representation : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∀ μ, Q μ ∈ K
  zero : ∀ l, integer_series_to_laurent l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', integer_series_to_laurent b' = (2 * k) • integer_series_to_laurent b → c.table l b' = c.theta_coefficient b
  eventual_prime_sum_estimate : algebraic_label_condition_1 n c.theta_coefficient
  aeval_unramified_of_derivations_eq_zero : ∀ l, ∀ a ∈ c.classes, ∀ t,
    integer_series_to_laurent l = (4 * extension_degree_bound g k) • (integer_series_to_laurent a + k • t) →
    ∀ i j, place_action_condition n (c.value i l / c.value j l)

def projective_point_field_condition (H : ℕ) : Prop :=
  k + m + c.filtered_piece_le_homogeneous_image.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.filtered_piece_le_homogeneous_image, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
    (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def Isw_100 {K : faltings_data} (A : AbelianVariety_2 K) : Prop :=
  ∃ ch : AffineRatioCover A.X (Fin m), ch.represents_in_ratio_cover (0 : faltings_model_data A).point_morphism c.origin ∧
  ∀ y : Fin m → base_field, (∃ P : faltings_model_data A, ch.represents_in_ratio_cover P.point_morphism y) ↔ y ≠ 0 ∧
    ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end The_100

def number_field_extension_condition_59 : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K) (e : base_field →+* ℂ) g
  (F : Com_100 A e g) Ω k n
  (y : paired_residue_indices (Fin g) 8 → base_field), 2 ≤ n → k ≠ 0 → lattice_matrix_condition F.exp.ker Ω k →
    is_etale_polynomial_presentation e y (theta_coefficient 8 Ω) →
  (abelian_variety_bound g n A ↔ algebraic_label_condition_1 n y ∧
    ∀ (w : faltings_base_field K) (E : PadicPlaceEmbedding w) (s : faltings_field_data K) (P : faltings_model_data A), n < E.p →
    padic_galois_compatibility E.e 1 s.1 → 4 • P = 0 → s • P = P)

def lattice_theta_function_mem_span : Prop :=
  ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : SeparatingFormFamily g k C Γ) F, X.LatticeThetaFunction F →
  F ∈ Submodule.span ℂ (Set.range X.base_estimate_of_norm_transform)

def intermediate_number_field_condition_1 : Prop := ∀ (L : faltings_data) [NumberField L] (n : ℕ),
  (∀ z ∈ L, place_action_condition n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

end NumberFieldEmbeddings_1

end
