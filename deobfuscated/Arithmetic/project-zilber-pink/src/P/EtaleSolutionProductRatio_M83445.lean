import P.LocalCongruenceOfIntertwining_M27227

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound
open Filter Topology MvPolynomial
open Polynomial (monomial)
variable {Y : Type} {N : ℕ} (A : GradedAnalyticSystem Y N)

theorem witt_lift_of_coordinate_congruence : Submodule.span ℂ (Set.range A.t) ≤ A.R 1 := Submodule.span_le.2 (Set.range_subset_iff.2 A.one.2)

theorem exists_adjoint_grading {m : ℕ} {η : Fin m → Y → ℂ} (h : ∀ i, η i ∈ Submodule.span ℂ (Set.range A.t))
    [Algebra (MvPolynomial (Fin m) ℂ) (ring A)] [IsNoetherian (MvPolynomial (Fin m) ℂ) (ring A)]
    (a : ∀ P, algebraMap (MvPolynomial (Fin m) ℂ) (ring A) P = aeval (fun i => local_congruence_of_intertwining (witt_lift_of_coordinate_congruence A (h i))) P)
    {M : ℕ → Submodule ℂ (Y → ℂ)} (le : ∀ j, M j ≤ A.R j) (mu : ∀ j, ∀ f ∈ A.R 1, ∀ g ∈ M j, f * g ∈ M (1 + j)) :
    ∃ e, ∀ j, e ≤ j → M (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * M j := by
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨fun e => Submodule.span _
    {p : ring A | ∃ d ≤ e, ∃ g ∈ M d, p.1 = monomial d g}, fun _ _ l => Submodule.span_mono fun _ ⟨d, a, b⟩ => ⟨d, a.trans l, b⟩⟩
  let V := fun p : ring A => (∀ d, p.1.coeff d ∈ M d) ∧
    ∀ j, e ≤ j → p.1.coeff (j + 1) ∈ Submodule.span ℂ (Set.range A.t) * M j
  have ad : ∀ p q, V p → V q → V (p + q) := fun p q a b => ⟨fun d => p.1.coeff_add q.1 d ▸ add_mem (a.1 d) (b.1 d),
    fun j l => p.1.coeff_add q.1 _ ▸ add_mem (a.2 j l) (b.2 j l)⟩
  refine ⟨e, fun j l g hg => ?_⟩
  have : V (local_congruence_of_intertwining (le _ hg)) := Submodule.span_induction (R := MvPolynomial (Fin m) ℂ)
    (s := {p : ring A | ∃ d ≤ e, ∃ g ∈ M d, p.1 = monomial d g}) (p := fun p _ => V p) (fun p ⟨d, a, g, b, c⟩ => by
      simp only [V, c, Polynomial.coeff_monomial]
      exact ⟨fun k => by split_ifs with e; exacts [e ▸ b, zero_mem _], fun k l => by
        rw [if_neg (by omega)]; exact zero_mem _⟩) ⟨fun _ => zero_mem _, fun _ _ => zero_mem _⟩ (fun p q _ _ => ad p q)
    (fun P p _ v => by
      rw [Algebra.smul_def, a]
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C, ← Algebra.smul_def]
        exact ⟨fun d => Submodule.smul_mem _ c (v.1 d), fun j l => Submodule.smul_mem _ c (v.2 j l)⟩
      | add P Q a b => rw [map_add, add_mul]; exact ad _ _ a b
      | mul_X P i v =>
        rw [map_mul, aeval_X, mul_right_comm]
        generalize aeval _ P * p = q at v
        have k : ∀ j, (q * local_congruence_of_intertwining (witt_lift_of_coordinate_congruence A (h i))).1.coeff (j + 1) = η i * q.1.coeff j := fun j =>
          (q.1.coeff_mul_monomial 1 j _).trans (mul_comm _ _)
        refine ⟨fun d => ?_, fun j _ => k j ▸ Submodule.mul_mem_mul (h i) (v.1 j)⟩
        obtain _ | d := d
        · simp [local_congruence_of_intertwining, Polynomial.coeff_monomial]
        · exact k d ▸ add_comm 1 d ▸ mu d _ (witt_lift_of_coordinate_congruence A (h i)) _ (v.1 d))
    ((he (j + 1) (by omega)).ge (Submodule.subset_span ⟨_, le_rfl, g, hg, rfl⟩))
  simpa [local_congruence_of_intertwining] using this.2 j l

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
theorem algebra_tower_comparison {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [CharZero R] [CommRing S]
    [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S] {n : ℕ} (h : Module.rank R S ≤ n) :
    IsNoetherian R S := by
  have : FiniteDimensional (FractionRing R) (FractionRing S) := Module.rank_lt_aleph0_iff.1
    (((Algebra.IsAlgebraic.rank_fractionRing R S).trans_le h).trans_lt Cardinal.natCast_lt_aleph0)
  have := IsIntegralClosure.isNoetherian R (FractionRing R) (FractionRing S) (integralClosure R (FractionRing S))
  exact isNoetherian_of_injective ((IsScalarTower.toAlgHom R S (FractionRing S)).codRestrict (integralClosure R _)
    fun x => (Algebra.IsIntegral.isIntegral x).map _).toLinearMap fun a b e =>
      IsFractionRing.injective S (FractionRing S) (Subtype.ext_iff.1 e)

theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {σ : Type} {η : σ → Y → ℂ} {e} (h : ∀ i, η i ∈ A.R e) (e0 : 0 < e) {P : MvPolynomial σ ℂ}
    (p : aeval (fun i => local_congruence_of_intertwining (h i)) P = 0) (k) : aeval η (homogeneousComponent k P) = 0 := by
  have := congrArg (ring A).val p
  rw [comp_aeval_apply, map_zero] at this
  exact aeval_homogeneous_component_eq_zero e0 this k

theorem graded_polynomial_eq_sum_components (p : ring A) : p = ∑ k ∈ p.1.support, local_congruence_of_intertwining (p.2 k) :=
  Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact p.1.as_sum_support)

theorem norm_power_le_of_coordinate_bounds {ι : Type} [Fintype ι] {t : ι → ℂ} {j : ℕ} (eventually_eq_of_equal_invariants : 0 < j) {B : ℝ} (constantZero_1 : 0 ≤ B) (h : ∀ i, ‖t i ^ j‖ ≤ B) :
    ‖t‖ ^ j ≤ B := by
  obtain z | ⟨i, -, z⟩ := Finset.univ.eq_empty_or_nonempty.imp_right (Finset.exists_max_image _ fun i => ‖t i‖)
  · rw [Pi.norm_def, z]; simpa [eventually_eq_of_equal_invariants.ne'] using constantZero_1
  · exact (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l =>
      z l (Finset.mem_univ _)) j).trans ((norm_pow _ _).ge.trans (h i))

theorem is_algebraic_of_forall_valuation_subrings (sp : SiegelGeometry.F.special_locus_height_condition) {m : ℕ} {κ : Type} [Fintype κ] {b : κ → ℕ} {u : κ → Y → ℂ} (hu : ∀ l, u l ∈ A.R (b l))
    (n : Fin m → κ) [Algebra (MvPolynomial (Fin m) ℂ) (ring A)] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) (ring A)]
    (inj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) (ring A)))
    (a : ∀ i, algebraMap (MvPolynomial (Fin m) ℂ) (ring A) (X i) = local_congruence_of_intertwining (hu (n i))) (evr_100 : ∀ i, b (n i) = 1) {c k : κ}
    (c0 : u c ≠ 0) {B : ℝ} (hB : ∀ x, ‖u k x‖ ≤ B * ‖fun i => u (n i) x‖ ^ b k)
    (co : ∀ z : κ → ℂ, (∀ P : MvPolynomial κ ℂ, aeval (fun k => local_congruence_of_intertwining (hu k)) P = 0 → aeval z P = 0) → z c ≠ 0 →
      ∃ (s : ℂ) (x : Y), z = fun k => s ^ b k * u k x) : IsIntegral (MvPolynomial (Fin m) ℂ) (local_congruence_of_intertwining (hu k)) := by
  obtain ⟨S, _, U, hU⟩ : ∃ S : Subalgebra (MvPolynomial (Fin m) ℂ) (ring A),
      Algebra.FiniteType (MvPolynomial (Fin m) ℂ) S ∧ ∃ U : κ → S, ∀ l, S.val (U l) = local_congruence_of_intertwining (hu l) :=
    ⟨_, .adjoin_of_finite (Set.finite_range _), fun l => ⟨local_congruence_of_intertwining (hu l), Algebra.subset_adjoin ⟨l, rfl⟩⟩, fun _ => rfl⟩
  refine hU k ▸ (finite_type_special_locus_estimate sp (fun _ _ e => inj (congrArg S.val e)) (h := U c) (fun e => c0 ((Polynomial.monomial_eq_zero_iff
    _ _).1 (congrArg Subtype.val ((hU c).symm.trans ((congrArg S.val e).trans (map_zero _))))))
      (β := fun z => B * ‖z‖ ^ b k) (by fun_prop) fun ψ z p q => ?_).map S.val
  obtain ⟨s, x, r⟩ := co (fun l => ψ (U l)) (fun P e => by
    have : aeval U P = 0 := Subtype.val_injective ((comp_aeval_apply U (S.val.restrictScalars ℂ) P).trans
      ((congrArg (aeval · P) (funext hU)).trans e))
    exact (comp_aeval_apply U ⟨ψ, fun c => (congrArg ψ (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin m) ℂ) S
      c)).trans ((p _).trans (eval_C c))⟩ P).symm.trans (by rw [this, map_zero])) q
  rw [show z = s • fun i => u (n i) x from funext fun i => (eval_X i).symm.trans ((p _).symm.trans ((congrArg ψ
    (Subtype.val_injective ((a i).trans (hU _).symm))).trans ((congrFun r (n i)).trans (by rw [evr_100, pow_one]; rfl)))),
    show ψ _ = _ from congrFun r k, norm_smul, norm_mul, norm_pow, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hB x) (by positivity)

theorem differential_condition_of_modular_data (fl : SiegelGeometry.zilber_pink_height_bound_1) (sp : SiegelGeometry.F.special_locus_height_condition) (hierarchy_le_of_domain_vector : SiegelGeometry.object_condition) (d : graded_system_analytic_polynomial_condition) : analytic_differential_condition_3 := fun Y N A => by
  have := A.ne
  obtain ⟨m, η, C, C0, h1, h2, h3⟩ := exists_controlled_spanning_family A.r A.t
  have h := fun i => witt_lift_of_coordinate_congruence A (h1 i)
  obtain ⟨_, ha⟩ : ∃ _ : Algebra (MvPolynomial (Fin m) ℂ) (ring A),
      ∀ P, algebraMap (MvPolynomial (Fin m) ℂ) (ring A) P = aeval (fun i => local_congruence_of_intertwining (h i)) P :=
    ⟨(aeval fun i => local_congruence_of_intertwining (h i) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ring A).toAlgebra, fun _ => rfl⟩
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) (ring A) :=
    .of_algebraMap_eq fun c => ((ha _).trans (AlgHom.commutes _ c)).symm
  have inj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) (ring A)) := (injective_iff_map_eq_zero _).2
    fun P e => (sum_homogeneousComponent P).symm.trans (Finset.sum_eq_zero fun k _ => h3 k _
      (homogeneousComponent_isHomogeneous k P) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A h one_pos ((ha P).symm.trans e) k))
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  obtain ⟨x₀⟩ := A.ne
  obtain ⟨⟨a, χ, c1, c2⟩, j, f, eventually_eq_of_equal_invariants, f1, f2⟩ := A.pt x₀
  obtain ⟨e, w, tez_100, twm_100⟩ := A.wr j f f1
  obtain ⟨i₀, t0⟩ := frame_coeff_ne_zero_of_not_translated (A := A) x₀
  have hc := ((A.mul _ a).2 _ (((A.mul e 1).2 w tez_100).1 _ (A.one.2 i₀)).1).2 χ c1
  have it : ∀ k g (hg : g ∈ A.R k), IsIntegral (MvPolynomial (Fin m) ℂ) (local_congruence_of_intertwining hg) := fun k g hg => by
    obtain ⟨B, hB⟩ := ((d Y N A.toGradedFunctionSpaceData).choose_spec k).2.2 g hg
    let b : (Fin m ⊕ Fin (N + 1)) ⊕ Fin m ⊕ Bool → ℕ := Sum.elim (fun _ => j) (Sum.elim (fun _ => 1) (cond · k (e + 1 + a)))
    let u := Sum.elim (Sum.elim (η · ^ j) f) (Sum.elim η (cond · g (w * A.t i₀ * χ)))
    have hu : ∀ l, u l ∈ A.R (b l) := Sum.forall.2 ⟨Sum.forall.2 ⟨fun i => (congrArg A.R (one_mul j)).le (pow_mem_witt_evaluation_submodule (h i) j), f1⟩,
      Sum.forall.2 ⟨h, Bool.forall_bool.2 ⟨(A.mul 0 _).1 hc, hg⟩⟩⟩
    exact is_algebraic_of_forall_valuation_subrings A sp hu (fun i => .inr (.inl i)) inj (fun i => (ha _).trans (aeval_X _ i)) (fun _ => rfl)
      (c := .inr (.inr false))
      (k := .inr (.inr true)) (Function.ne_iff.2 ⟨x₀, mul_ne_zero (mul_ne_zero ((twm_100 x₀).2 f2) t0) c2⟩) (B := |B| * C ^ k)
      (fun x => ((hB x).trans (mul_le_mul (le_abs_self B) (pow_le_pow_left₀ (norm_nonneg _) (h2 x) k) (by positivity)
        (abs_nonneg B))).trans_eq (by rw [mul_pow, ← mul_assoc]; rfl)) fun z => positive_weight_section_estimate fl d hu (c := Sum.inr (Sum.inr false)) hc
      (show 0 < e + 1 + a by omega) eventually_eq_of_equal_invariants (i := Sum.inl) (fun _ => rfl) (C := C ^ j) (fun x => (pow_le_pow_left₀
        (norm_nonneg _) (h2 x) j).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left (norm_power_le_of_coordinate_bounds eventually_eq_of_equal_invariants (norm_nonneg _)
          fun i => norm_le_pi_norm (fun l => u (.inl l) x) (.inl i)) (pow_nonneg C0 j))))
      fun x n => (coordinate_condition_iff_derivative_injective (j := j) fun l => hu (.inl l)).2 fun a v e => (coordinate_condition_iff_derivative_injective f1).1 ((twm_100 x).1
        (left_ne_zero_of_mul (left_ne_zero_of_mul n))) a v fun l => e (.inr l)
  have : Algebra.IsIntegral (MvPolynomial (Fin m) ℂ) (ring A) := ⟨fun p =>
    (congrArg _ (graded_polynomial_eq_sum_components A p)).mpr (.sum _ fun k _ => it _ _ _)⟩
  have index_mem : N + 1 ≤ m := by
    obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := exists_ball_differentiable_scaled_chart (b := fun _ => j) f1 1 (fun _ => 1) x₀
    simp only [one_mul, pow_one] at hr
    obtain ⟨l, hl⟩ := hierarchy_le_of_domain_vector _ _ _ r tendsto_inv_pow_at_top_zero hr f2
    have := (algebraicIndependent_iff.2 fun P e => hl P fun v _ => by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 + v 0) eventually_eq_of_equal_invariants
      exact hs ▸ (weighted_vanishing_iff (b := fun _ => j) (fun i => f1 (l i)) P).1 e s _).cardinalMk_le_trdeg
    rw [← trdeg_add_eq ℂ (MvPolynomial (Fin m) ℂ), trdeg_eq_zero (A := ring A), MvPolynomial.trdeg_of_isDomain, add_zero,
      Cardinal.lift_id, Cardinal.mk_fin, Cardinal.mk_fin] at this
    exact Nat.cast_le.1 this
  obtain ⟨B, H⟩ := lie_102 A d
  have := algebra_tower_comparison (R := MvPolynomial (Fin m) ℂ) (S := ring A) (rank_le fun s i => by
    obtain ⟨L, hL⟩ := (Set.finite_range fun p : s => p.1.1.natDegree).bddAbove
    exact (Fintype.card_coe s).ge.trans (Nat.le_of_mul_le_mul_right ((H m 1 L s (fun i => local_congruence_of_intertwining (h i)) _ (fun _ =>
      Polynomial.natDegree_monomial_le _) (fun p => hL ⟨p, rfl⟩) fun c e => Fintype.linearIndependent_iff.1 i c (by
        simpa only [Algebra.smul_def, ha] using e)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right L.succ_pos index_mem))) (by positivity)))
  obtain ⟨e1, g1⟩ := exists_adjoint_grading A h1 ha (fun _ => le_rfl) fun j f a g b => (((A.mul 1 j).2 f a).1 g b).1
  obtain ⟨e2, g2⟩ := exists_adjoint_grading A h1 ha (fun j => (A.mul 0 j).1) fun j f a => ((A.mul 1 j).2 f a).2
  exact ⟨max e1 e2, fun j l => ⟨g1 j (le_of_max_le_left l), g2 j (le_of_max_le_right l)⟩⟩

theorem adjoint_degree_zero (d : graded_system_analytic_polynomial_condition) : A.R 0 = 1 := by
  have := ((d Y N A.toGradedFunctionSpaceData).choose_spec 0).1
  obtain ⟨x⟩ := A.ne
  refine le_antisymm (fun f h => Submodule.mem_one.2 ⟨f x, by_contra fun n => ?_⟩) (Submodule.one_le.2 A.one.1)
  have m := ((A.mul 0 0).2 _ (sub_mem (Submodule.smul_mem _ (f x) A.one.1) h)).1
  obtain ⟨g, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℂ (f x • 1 - f)).restrict fun g a => (m g a).1)
    ((injective_iff_map_eq_zero _).2 fun g e => Subtype.ext (((m g g.2).2 (Subtype.ext_iff.1 e)).resolve_left fun z =>
      n ((Algebra.algebraMap_eq_smul_one _).trans (sub_eq_zero.1 z)))) ⟨1, A.one.1⟩
  simpa using congrFun (show (f x • 1 - f) * g.1 = 1 from Subtype.ext_iff.1 e) x

def eta_100 (φ : (Fin N → ℂ) → Y) (v : Fin N → ℂ) (a : ℂ) : Submodule ℂ (Y → ℂ) where
  carrier := {f | HasDerivAt (fun t : ℂ => f (φ (t • v))) (-a * f (φ ((0 : ℂ) • v))) 0}
  zero_mem' := by simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  add_mem' a b := (HasDerivAt.add a b).congr_deriv (mul_add _ _ _).symm
  smul_mem' c _ a := (HasDerivAt.const_mul c a).congr_deriv (mul_left_comm _ _ _)

theorem matrix_bounds_of_pow (φ : (Fin N → ℂ) → Y) (v a) (n : ℕ) : eta_100 φ v a ^ n ≤ eta_100 φ v (n * a) := by
  induction n with
  | zero => exact (pow_zero _).trans_le (Submodule.one_le.2 (by simpa [eta_100] using hasDerivAt_const (0 : ℂ) (1 : ℂ)))
  | succ n ih => exact (pow_succ _ _).trans_le (Submodule.mul_le.2 fun f p g q =>
    (HasDerivAt.mul (ih p) q).congr_deriv (by rw [Pi.mul_apply]; push_cast; ring))

theorem deriv_zero_iff_mem {j f x} (h : f ∈ A.R j) {v a} :
    a * f x + fderiv ℂ (fun v => f (A.φ x v)) 0 v = 0 ↔ f ∈ eta_100 (A.φ x) v a := by
  have : HasDerivAt (fun t : ℂ => f (A.φ x (0 + t • v))) _ 0 :=
    ((A.loc x).2 j f h).differentiableAt.hasFDerivAt.hasLineDerivAt v
  simp only [zero_add] at this
  change _ ↔ HasDerivAt _ (-a * f _) _
  rw [zero_smul, (A.loc x).1, neg_mul, add_eq_zero_iff_neg_eq]
  exact ⟨fun e => e ▸ this, fun e => e.unique this⟩

def exists_projective_image_coordinates : Prop := ∀ X N (A : GradedAnalyticSystem X N) m, 0 < m → ∃ (e r : ℕ) (θ : X → Fin r → ℂ) (𝒯 : Finset (Finset (Fin r))),
  (m ∣ e ∧ LinearIndependent ℂ fun i x => θ x i) ∧ 0 < e ∧
  (∀ j f, f ∈ A.R (e * j) ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ x, f x = eval (θ x) P) ∧
  SiegelGeometry.F.ProjectiveImageCriterion Set.univ θ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ i, T = {i} ∧ (fun x => θ x i) ∈ A.J e) ∧ ∀ x, parametrized_analytic_family_condition (A.φ x) fun i y => θ y i

theorem polynomial_bound_of_lie_action (fl : SiegelGeometry.zilber_pink_height_bound_1) (d : graded_system_analytic_polynomial_condition) (group_action_of_lie_data : analytic_differential_condition_3) : exists_projective_image_coordinates := fun Y N A m m0 => by
  classical
  obtain ⟨e₀, he⟩ := group_action_of_lie_data Y N A
  obtain ⟨e, e0, l, mul_idempotent_both⟩ : ∃ e, 0 < e ∧ e₀ ≤ e ∧ m ∣ e :=
    ⟨_, mul_pos m0 e₀.succ_pos, e₀.le_succ.trans (Nat.le_mul_of_pos_left _ m0), dvd_mul_right _ _⟩
  obtain ⟨s₀, hs⟩ := Module.Finite.iff_fg.1 ((d Y N A.toGradedFunctionSpaceData).choose_spec e).1
  obtain ⟨s', s0, hs', determinant_product_equations_of_pos⟩ := exists_linearIndependent ℂ (A.J e : Set (Y → ℂ))
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_linearIndepOn_id_extension determinant_product_equations_of_pos (t := A.R e) fun _ a => (A.mul 0 e).1 (s0 a)
  rw [Submodule.span_eq] at hs'
  have := LinearIndependent.finite_of_le_span_finite _ determinant_product_equations_of_pos s₀ (Set.range_subset_iff.2 fun a => hs.ge (s1 a.2))
  obtain ⟨r, θ, hθ, li⟩ : ∃ (r : ℕ) (θ : Fin r → Y → ℂ), Set.range θ = s ∧ LinearIndependent ℂ θ :=
    ⟨_, Subtype.val ∘ (Finite.equivFin s).symm, ((Equiv.surjective _).range_comp _).trans Subtype.range_coe,
      LinearIndependent.comp determinant_product_equations_of_pos _ (Equiv.injective _)⟩
  have sp : Submodule.span ℂ (Set.range θ) = A.R e := hθ ▸ le_antisymm (Submodule.span_le.2 s1) mul_vec_eq_zero_of_det_ne_zero
  have h : ∀ i, θ i ∈ A.R e := fun i => sp.le (Submodule.subset_span ⟨i, rfl⟩)
  have mu : ∀ i j, A.R i * A.R j ≤ A.R (i + j) := fun i j => Submodule.mul_le.2 fun f a g b => (((A.mul i j).2 f a).1 g b).1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i n, A.R i ^ n ≤ A.R (i * n) := fun i n => n.rec ((pow_zero _).trans (adjoint_degree_zero A d).symm).le fun n ih =>
    (pow_succ _ _).trans_le ((mul_le_mul' ih le_rfl).trans (mu _ _))
  have up : ∀ n, A.R (e + n) ≤ A.R 1 ^ n * A.R e ∧ A.J (e + n) ≤ A.R 1 ^ n * A.J e := fun n => n.rec (by simp)
    fun n ih => by
      rw [pow_succ', mul_assoc, mul_assoc]
      exact (he _ (l.trans le_self_add)).imp (·.trans (mul_le_mul' (witt_lift_of_coordinate_congruence A) ih.1))
        (·.trans (mul_le_mul' (witt_lift_of_coordinate_congruence A) ih.2))
  have eq : ∀ j, A.R (e * j) = A.R e ^ j := fun j => le_antisymm (j.casesOn ((adjoint_degree_zero A d).trans (pow_zero _).symm).le
    fun j => by
      rw [Nat.mul_succ, add_comm, pow_succ]
      exact (up _).1.trans (mul_le_mul' ((pow_mul _ _ _).trans_le (pow_le_pow_left' (by simpa using exists_uniform_valuation_bound_of_is_algebraic 1 e) j)) le_rfl))
    (exists_uniform_valuation_bound_of_is_algebraic e j)
  have z : ∀ {x} {S : Set (Y → ℂ)}, (∀ f ∈ S, f x = 0) → ∀ f ∈ Submodule.span ℂ S, f x = 0 := fun {x S} a f b =>
    (Submodule.span_le (p := LinearMap.ker (LinearMap.proj x))).2 a b
  have cartan_sum_bracket_generators : ∀ i, A.t i ^ e ∈ A.R e := fun i => by simpa using pow_mem_witt_evaluation_submodule (A.one.2 i) e
  have ne : ∀ x, ¬∀ i, θ i x = 0 := fun x a => (frame_coeff_ne_zero_of_not_translated (A := A) x).elim fun i n =>
    pow_ne_zero e n (z (Set.forall_mem_range.2 a) _ (sp.ge (cartan_sum_bracket_generators i)))
  have im : ∀ x, parametrized_analytic_family_condition (A.φ x) θ := fun x => (coordinate_condition_iff_derivative_injective h).2 fun a v k => by
    obtain ⟨-, j, f, -, f1, f2⟩ := A.pt x
    obtain ⟨i, n⟩ := frame_coeff_ne_zero_of_not_translated (A := A) x
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero e0.ne'
    have g := pow_mem_witt_evaluation_submodule (A.one.2 i) (e * j)
    have symmetric_shear_conjugation : (A.t i ^ (e * j)) x ≠ 0 := pow_ne_zero _ n
    obtain ⟨b, g1⟩ : ∃ b, _ ∈ eta_100 (A.φ x) v b :=
      ⟨_, (deriv_zero_iff_mem A g (x := x) (v := v) (a := -_ / _)).1 (by rw [div_mul_cancel₀ _ symmetric_shear_conjugation, neg_add_cancel])⟩
    rw [← (A.loc x).1, ← zero_smul ℂ v] at symmetric_shear_conjugation
    obtain rfl := ((coordinate_condition_iff_derivative_injective f1).1 f2 _ v fun l => (deriv_zero_iff_mem A (f1 l) (a := j * a - b)).2 (((HasDerivAt.div (matrix_bounds_of_pow _ v a j
      (pow_le_pow_left' (sp.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (deriv_zero_iff_mem A (h i)).1 (k i)))) j
        ((eq j).le (by simpa only [one_mul, Nat.succ_mul] using mu _ _ (Submodule.mul_mem_mul g (f1 l)))))) g1 symmetric_shear_conjugation
          ).congr_of_eventuallyEq ((HasDerivAt.continuousAt g1).eventually_ne symmetric_shear_conjugation |>.mono fun t n =>
            (mul_div_cancel_left₀ _ n).symm)).congr_deriv (by
              rw [Pi.mul_apply, div_eq_iff (pow_ne_zero 2 symmetric_shear_conjugation)]
              ring))).2
    exact ⟨by_contra fun n => ne x fun i => by simpa [n] using k i, rfl⟩
  refine ⟨e, r, fun x i => θ i x, (Finset.univ.filter (θ · ∈ A.J e)).image ({·}), ⟨mul_idempotent_both, li⟩, e0, fun j f => ?_,
    ⟨fun x _ a => ne x (congrFun a), fun x _ => by_contra fun n => ?_, fun y frame_residual ⟨_, a, b⟩ c => ?_⟩,
    Finset.forall_mem_image.2 fun i a => ⟨i, rfl, (Finset.mem_filter.1 a).2⟩, im⟩
  · rw [eq, ← sp, ← map_homogeneous_eq_span_pow]
    exact exists_congr fun P => and_congr_right fun _ => eq_comm.trans (funext_iff.trans
      (forall_congr' fun x => Eq.congr_right (aeval_function_apply_eq_eval_1 θ P x)))
  · obtain ⟨⟨j, χ, c1, c2⟩, -⟩ := A.pt x
    obtain ⟨i, t0⟩ := frame_coeff_ne_zero_of_not_translated (A := A) x
    refine mul_ne_zero (pow_ne_zero e t0) c2 ((Submodule.mul_le (P := LinearMap.ker (LinearMap.proj x))).2
      (fun f _ g a => mul_eq_zero_of_right _ (z (fun f b => by_contra fun c => ?_) g (hs'.ge a)))
        ((up j).2 (((A.mul e j).2 _ (cartan_sum_bracket_generators i)).2 χ c1)))
    obtain ⟨i, rfl⟩ := hθ.ge (s2 b)
    exact n ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hs'.le (Submodule.subset_span b)⟩),
      by simpa using c⟩
  · obtain ⟨i, a', rfl⟩ := Finset.mem_image.1 a
    choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (cartan_sum_bracket_generators i))
    obtain ⟨s, x, rfl⟩ := positive_weight_section_estimate fl d (b := fun _ => e) h (Finset.mem_filter.1 a').2 e0 e0 (i := id) (fun _ => rfl)
      (C := r * ‖q‖) (fun x => norm_power_le_of_coordinate_bounds e0 (by positivity) fun k => by
        rw [← Pi.pow_apply, ← hq, Finset.sum_apply, mul_assoc]
        exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans (mul_le_mul
          ((norm_le_pi_norm _ l).trans (norm_le_pi_norm q k)) (norm_le_pi_norm (fun k => θ k x) l) (norm_nonneg _)
            (norm_nonneg _))).trans_eq (by simp))) (fun x _ => im x) (z := y) (fun P p => by
        rw [← sum_homogeneousComponent P, map_sum]
        exact Finset.sum_eq_zero fun k _ => c k _ (homogeneousComponent_isHomogeneous k P) fun x _ =>
          (aeval_function_apply_eq_eval_1 θ _ x).symm.trans (congrFun (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A h e0 p k) x)) (by simpa using b)
    exact ⟨x, trivial, s ^ e, fun n => frame_residual (funext fun k => mul_eq_zero_of_left n _), rfl⟩

theorem polynomial_condition_of_integrality (h : exists_projective_image_coordinates) : analytic_polynomial_extension_condition := fun Y N A => (h Y N A 1 one_pos).imp fun _ => Exists₃.imp fun _ _ _ => And.right

end finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound
