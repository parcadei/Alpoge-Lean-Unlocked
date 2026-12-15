import P.ExistsFiniteValuationCover_M96737
import P.ExistsMultipleOfEigenvalueMem_M60058
import P.ExistsGeneratorsWithCoordinateRatios_M60748

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.T
open MvPolynomial Filter Topology Set SiegelGeometry.F
open SiegelGeometry (HomogeneousEliminationData)
open ArithmeticMatrix.T (saturation_of_divisor_data mem_closed_of_equivalent)
open ArithmeticMatrix.M (elimination_on_chart_overlap)
open ArithmeticMatrix.observable_filtration_of_binary_height_bound (polarization_symm right_coordinate_ne_zero div_eq_of_homogeneous_elimination_1 projective_ratio_map mem_vanishing_ideal_of_homogeneous)
variable {A A' κ κ' : Type}

def subalgebra_compatibility : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
  zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}
theorem den (sp : special_locus_height_condition) (exi_145 : subalgebra_compatibility) [Fintype κ] {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (φ : MvPolynomial κ ℂ →ₐ[ℂ] R) {h : R} (h0 : h ≠ 0) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure {y | ∃ ψ : R →+* ℂ, ψ h ≠ 0 ∧ ∀ f, ψ (φ f) = eval y f} := by
  have : Algebra.FiniteType φ.range R := .of_restrictScalars_finiteType ℂ _ _
  obtain ⟨⟨_, d, rfl⟩, d0, hd⟩ := sp φ.range R Subtype.val_injective h h0
  refine (exi_145 κ _ d (RingHom.ker_isPrime φ) fun z => d0 (Subtype.ext z)).trans (closure_mono fun y ⟨u, v⟩ => ?_)
  obtain ⟨χ, e⟩ : ∃ χ : φ.range →+* ℂ, ∀ f, χ (φ.rangeRestrict f) = eval y f :=
    ⟨φ.rangeRestrict.toRingHom.liftOfSurjective φ.rangeRestrict_surjective ⟨eval y, fun f z => u f (congrArg Subtype.val z)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  obtain ⟨ψ, a, b⟩ := hd ℂ χ ((e d).trans_ne v)
  exact ⟨ψ, a, fun f => (b (φ.rangeRestrict f)).trans (e f)⟩
theorem exists_chart_for_parameter_fiber (sp : special_locus_height_condition) (exi_145 : subalgebra_compatibility) [Fintype κ] [Fintype κ'] {P : Ideal (MvPolynomial κ' ℂ)} (pr : P.IsPrime) (Q : κ → MvPolynomial κ' ℂ) {g h}
    (symmetric_shear_conjugation : g ∉ P) (h0 : h ∉ P) {y : κ → ℂ}
    (hy : ∀ f, (∀ x ∈ zeroLocus ℂ P, eval x g ≠ 0 → eval (fun i => eval x (Q i) / eval x g) f = 0) → eval y f = 0) :
    y ∈ closure {y | ∃ x ∈ zeroLocus ℂ P, eval x g ≠ 0 ∧ eval x h ≠ 0 ∧ y = fun i => eval x (Q i) / eval x g} := by
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors (x := Ideal.Quotient.mk P g) (mt Ideal.Quotient.eq_zero_iff_mem.1 symmetric_shear_conjugation)
  let R := Localization.Away (Ideal.Quotient.mk P g)
  have : IsDomain R := IsLocalization.isDomain_localization le
  have : Algebra.FiniteType ℂ R := .trans (S := MvPolynomial κ' ℂ ⧸ P) inferInstance inferInstance
  let ι : MvPolynomial κ' ℂ →+* R := (algebraMap _ R).comp (Ideal.Quotient.mk P)
  obtain ⟨v, exists_uniform_adjoint_residual_bound⟩ : ∃ v, ι g * v = 1 := ⟨_, IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk P g)⟩
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] R := aeval fun i => ι (Q i) * v
  have cc : ∀ z, φ (C z) = ι (C z) := fun z => (algHom_C φ z).trans (IsScalarTower.algebraMap_apply ℂ (MvPolynomial κ' ℂ ⧸ P) R z)
  have key : ∀ (ψ : R →+* ℂ) x, (∀ G, ψ (ι G) = eval x G) → eval x g ≠ 0 ∧ ∀ i, ψ (φ (X i)) = eval x (Q i) / eval x g := fun ψ x e => by
    have := congrArg ψ exists_uniform_adjoint_residual_bound
    rw [map_mul, map_one, e] at this
    exact ⟨left_ne_zero_of_mul_eq_one this, fun i => by rw [aeval_X, map_mul, e, eq_inv_of_mul_eq_one_right this, div_eq_mul_inv]⟩
  refine closure_mono ?_ (den sp exi_145 φ (h := ι h) (fun z => h0 (Ideal.Quotient.eq_zero_iff_mem.1 (IsLocalization.injective R le
    (z.trans (map_zero _).symm)))) fun f z => hy f fun x u w => ?_)
  · rintro y ⟨ψ, a, b⟩
    have e : ∀ G, ψ (ι G) = eval (fun i => ψ (ι (X i))) G := RingHom.congr_fun (f := ψ.comp ι)
      (ringHom_ext (fun z => ((congrArg ψ (cc z)).symm.trans (b _)).trans ((eval_C z).trans (eval_C z).symm)) fun i => by rw [eval_X]; rfl)
    refine ⟨_, fun G m => (e G).symm.trans ?_, (key ψ _ e).1, e h ▸ a, funext fun i => ((b _).trans (eval_X i)).symm.trans ((key ψ _ e).2 i)⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero]
  · obtain ⟨ψ, e⟩ : ∃ ψ : R →+* ℂ, ∀ G, ψ (ι G) = eval x G :=
      ⟨IsLocalization.Away.lift (Ideal.Quotient.mk P g) (g := Ideal.Quotient.lift P (eval x) u) (Ne.isUnit w),
        fun G => IsLocalization.Away.lift_eq _ _ _⟩
    refine (RingHom.congr_fun (f := ψ.comp φ) (ringHom_ext (fun z => ((congrArg ψ (cc z)).trans (e _)).trans
      ((eval_C z).trans (eval_C z).symm)) fun i => ((key ψ x e).2 i).trans (by rw [eval_X])) f).symm.trans ?_
    exact (congrArg ψ z).trans (map_zero _)
theorem homogeneous_elimination_refl_1 (v : κ → ℂ) : HomogeneousEliminationData v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem hyp (X : Set A) (Θ : A → κ → ℂ) {n : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous n) :
    Closed_1 X (exists_valuation_comparison_family Θ) {p ∈ X | eval (Θ p) P = 0} :=
  saturation_of_divisor_data.2 ⟨fun _ u => u.1, fun _ a b => ⟨n, P, h, fun _ u => u.2, fun z => b ⟨a, z⟩⟩⟩

variable (X : Set A) (X' : Set A') (Θ : A → κ → ℂ) (scale_eq_1 : A' → κ' → ℂ) (J : A → A')
def up (Z : Set A) : Set A' := {w ∈ X' | ∃ p ∈ Z, HomogeneousEliminationData (scale_eq_1 (J p)) (scale_eq_1 w)}
def iterated_directional_deriv (W : Set A') : Set A := {q ∈ X | ∃ p ∈ X, HomogeneousEliminationData (Θ p) (Θ q) ∧ J p ∈ W}
variable [TopologicalSpace A]
structure IterateGrowthBounds : Prop where
  local_congruence_of_intertwining : ∃ 𝒯, ProjectiveImageCriterion X Θ 𝒯
  exists_projective_image_data : ∃ 𝒯, ProjectiveImageCriterion X' scale_eq_1 𝒯
  mem : MapsTo J X X'
  cl : Closed_1 X' (exists_valuation_comparison_family scale_eq_1) (up X' scale_eq_1 J X)
  reg : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (scale_eq_1 (J q)) Q = μ q * Θ q i
  fin : ∀ W, Closed_1 X' (exists_valuation_comparison_family scale_eq_1) W → ∃ 𝒞 : Set (Set A'), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, Closed_1 X' (exists_valuation_comparison_family scale_eq_1) Y ∧ dim X' (exists_valuation_comparison_family scale_eq_1) Y = dim X' (exists_valuation_comparison_family scale_eq_1) W) ∧ ∀ q ∈ X, q ∈ iterated_directional_deriv X Θ J W ↔ J q ∈ ⋃₀ 𝒞
  matrix_reduction_of_auxiliary_bounds : (∀ c, ContinuousOn (Θ · c) X) ∧ ∀ c, ContinuousOn (fun p => scale_eq_1 (J p) c) X
  homogeneous_dehomogenization_bound : ∀ p ∈ X, ∀ c, Θ p c ≠ 0 → ∃ K ⊆ X, IsCompact K ∧
    ∀ᶠ u in 𝓝 (exists_intermediate_field_with_indep_generators Θ c p), ∀ z ∈ X, Θ z c ≠ 0 → exists_intermediate_field_with_indep_generators Θ c z = u → ∃ q ∈ K, HomogeneousEliminationData (Θ q) (Θ z)
variable {X X' Θ scale_eq_1 J} (h : IterateGrowthBounds X X' Θ scale_eq_1 J) {V Z : Set A} {W W' : Set A'}
include h
theorem IterateGrowthBounds.exists_bounded_integral_realization {p q : A} (a : p ∈ X) (b : q ∈ X) : HomogeneousEliminationData (scale_eq_1 (J p)) (scale_eq_1 (J q)) → HomogeneousEliminationData (Θ p) (Θ q) := by
  rintro ⟨s, s0, e⟩
  obtain ⟨m, μ, m0, k⟩ := h.reg p a
  have w : ∀ i, μ q * Θ q i = s ^ m * μ p * Θ p i := fun i => by
    obtain ⟨Q, u, v⟩ := k i
    rw [← v q b, e, finite_scale_index.BoundedIntegralSolution.homogeneous_ideal_vanishes_smul u, v p a, mul_assoc]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (h.local_congruence_of_intertwining.choose_spec.ne p a)
  have z := mul_ne_zero (pow_ne_zero m s0) m0
  have q0 : μ q ≠ 0 := left_ne_zero_of_mul ((w i).trans_ne (mul_ne_zero z n))
  exact ⟨s ^ m * μ p / μ q, div_ne_zero z q0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← w, mul_div_cancel_left₀ _ q0]⟩
theorem IterateGrowthBounds.closed_lifted_family (c : Closed_1 X (exists_valuation_comparison_family Θ) Z) : Closed_1 X' (exists_valuation_comparison_family scale_eq_1) (up X' scale_eq_1 J Z) := saturation_of_divisor_data.2 ⟨fun _ u => u.1, fun w a n => by
  by_cases y : w ∈ up X' scale_eq_1 J X
  · obtain ⟨-, p, u, v⟩ := y
    obtain ⟨k, P, hP, z, z0⟩ := (saturation_of_divisor_data.1 (ArithmeticMatrix.T.lift (φ' := fun q => scale_eq_1 (J q)) c h.reg)).2 p u fun m => n ⟨a, p, m, v⟩
    exact ⟨k, P, hP, fun q ⟨_, t, m, e⟩ => (elimination_on_chart_overlap hP e).2 (z t m), mt (elimination_on_chart_overlap hP v).1 z0⟩
  · obtain ⟨k, P, hP, z, z0⟩ := (saturation_of_divisor_data.1 h.cl).2 w a y
    exact ⟨k, P, hP, fun q ⟨o, t, m, e⟩ => z q ⟨o, t, (saturation_of_divisor_data.1 c).1 m, e⟩, z0⟩⟩
theorem IterateGrowthBounds.ex (c : Closed_1 X' (exists_valuation_comparison_family scale_eq_1) W) (s : W ⊆ up X' scale_eq_1 J X) {w} (m : w ∈ W) :
    ∃ p ∈ iterated_directional_deriv X Θ J W, J p ∈ W ∧ HomogeneousEliminationData (scale_eq_1 (J p)) (scale_eq_1 w) :=
  let ⟨_, p, u, v⟩ := s m
  have t := mem_closed_of_equivalent c m (h.mem u) (polarization_symm v)
  ⟨p, ⟨u, p, u, homogeneous_elimination_refl_1 _, t⟩, t, v⟩
theorem IterateGrowthBounds.directional_deriv_subset (c : Closed_1 X (exists_valuation_comparison_family Θ) Z) (s : W ⊆ up X' scale_eq_1 J Z) : iterated_directional_deriv X Θ J W ⊆ Z := fun _ ⟨a, _, b, e, m⟩ =>
  let ⟨_, _, u, v⟩ := s m
  mem_closed_of_equivalent c (mem_closed_of_equivalent c u b (h.exists_bounded_integral_realization ((saturation_of_divisor_data.1 c).1 u) b v)) a e
variable [Fintype κ] [Fintype κ'] [T2Space A] (G : is_admissible_matrix.ValuationGrowthHypotheses)
include G
omit [Fintype κ] in
theorem IterateGrowthBounds.exists_finite_valuation_cover_2 (c : Closed_1 X' (exists_valuation_comparison_family scale_eq_1) W) {K : Set A} (s : K ⊆ X) (k : IsCompact K) : IsCompact (K ∩ iterated_directional_deriv X Θ J W) := by
  obtain ⟨𝒞, f, a, b⟩ := h.fin W c
  obtain ⟨T, t, e⟩ := ((G.f.symplectic_shift _ _ _ (G.f.siegel_finiteness _ _ _ _ _ h.exists_projective_image_data.choose_spec).1).2.2.1 𝒞 f fun Y u => (a Y u).1).1
  convert k.inter_right (isClosed_biInter (s := T) (f := fun F => K ∩ (fun p => F (J p)) ⁻¹' {0}) fun F u => ?_) using 1
  · exact Set.ext fun q => and_congr_right fun m => (b q (s m)).trans (by
      rw [e]; exact ⟨fun u => mem_biInter fun F v => ⟨m, u.2 F v⟩, fun u => ⟨h.mem (s m), fun F v => (mem_iInter₂.1 u F v).2⟩⟩)
  · obtain ⟨_, P, -, -, rfl⟩ := t u
    exact ((P.continuous_eval.comp_continuousOn (continuousOn_pi.2 h.matrix_reduction_of_auxiliary_bounds.2)).mono s).preimage_isClosed_of_isClosed k.isClosed
      isClosed_singleton
variable (exi_145 : subalgebra_compatibility)
include exi_145
theorem IterateGrowthBounds.iterated_deriv_mem_closed_family (o : matrix_domain_condition X' (exists_valuation_comparison_family scale_eq_1) W) (s : W ⊆ up X' scale_eq_1 J X) : Closed_1 X (exists_valuation_comparison_family Θ) (iterated_directional_deriv X Θ J W) :=
    saturation_of_divisor_data.2 ⟨fun _ u => u.1, fun p a n => by_contra fun z => n (by
  have z : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ q ∈ iterated_directional_deriv X Θ J W, eval (Θ q) P = 0) → eval (Θ p) P = 0 :=
    fun k P u v => by_contra fun w => z ⟨k, P, u, v, w⟩
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.local_congruence_of_intertwining
  obtain ⟨h_arg_14064, exists_projective_image_data⟩ := h.exists_projective_image_data
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne p a)
  obtain ⟨q₀, b, q0, wei_121⟩ : ∃ q ∈ X, Θ q c ≠ 0 ∧ J q ∈ W := by_contra fun y => c0 ((eval_X c).symm.trans (z 1 _ (isHomogeneous_X ℂ c)
    fun q ⟨_, t, u, e, m⟩ => (eval_X c).trans (by_contra fun x => y ⟨t, u, right_coordinate_ne_zero e x, m⟩)))
  obtain ⟨m, μ, m0, k⟩ := h.reg q₀ b
  choose Q hQ complex_auxiliary_function_1 using k
  obtain ⟨c', c1⟩ := Function.ne_iff.1 (exists_projective_image_data.ne _ (h.mem b))
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := (G.f.siegel_field _ _ X' scale_eq_1 h_arg_14064 exists_projective_image_data).2 c'
  obtain ⟨pr, hW, T, t, χ⟩ := shifted_commutator_sandwich_eq_zero W o ⟨_, wei_121, c1⟩
  have ev : ∀ q ∈ X, ∀ i, eval (exists_intermediate_field_with_indep_generators scale_eq_1 c' (J q)) (Q i) = (scale_eq_1 (J q) c')⁻¹ ^ m * μ q * Θ q i := fun q u i => by
    rw [mul_assoc, ← complex_auxiliary_function_1 i q u, ← finite_scale_index.BoundedIntegralSolution.homogeneous_ideal_vanishes_smul (hQ i)]
    exact congrArg (eval · _) (funext fun _ => div_eq_inv_mul _ _)
  have definable_coordinate_bounds : ∀ q ∈ X, eval (exists_intermediate_field_with_indep_generators scale_eq_1 c' (J q)) (Q c) ≠ 0 → Θ q c ≠ 0 ∧
      (fun i => eval (exists_intermediate_field_with_indep_generators scale_eq_1 c' (J q)) (Q i) / eval (exists_intermediate_field_with_indep_generators scale_eq_1 c' (J q)) (Q c)) = exists_intermediate_field_with_indep_generators Θ c q := fun q u v => by
    simp only [ev q u] at v ⊢
    exact ⟨right_ne_zero_of_mul v, funext fun i => mul_div_mul_left _ _ (left_ne_zero_of_mul v)⟩
  have nz : ∀ q ∈ X, eval (scale_eq_1 (J q)) (.X c' * Q c) ≠ 0 → scale_eq_1 (J q) c' ≠ 0 ∧ eval (exists_intermediate_field_with_indep_generators scale_eq_1 c' (J q)) (Q c) ≠ 0 := fun q u v => by
    rw [map_mul, eval_X, complex_auxiliary_function_1 c q u, mul_ne_zero_iff] at v
    exact ⟨v.1, by rw [ev q u, mul_assoc]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero v.1)) v.2⟩
  have n0 : eval (scale_eq_1 (J q₀)) (.X c' * Q c) ≠ 0 := by rw [map_mul, eval_X, complex_auxiliary_function_1 c _ b]; exact mul_ne_zero c1 (mul_ne_zero m0 q0)
  have hc := (isHomogeneous_X ℂ c').mul (hQ c)
  suffices cl : exists_intermediate_field_with_indep_generators Θ c p ∈ closure (exists_intermediate_field_with_indep_generators Θ c '' {z ∈ iterated_directional_deriv X Θ J W | Θ z c ≠ 0}) by
    obtain ⟨K, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := h.homogeneous_dehomogenization_bound p a c c0
    obtain ⟨q, ⟨u, -, q', u', e', v⟩, w, e⟩ := ArithmeticMatrix.observable_filtration_of_binary_height_bound.exists_multiple_of_eigenvalue_mem (W := iterated_directional_deriv X Θ J W) (h.exists_finite_valuation_cover_2 G o.1 s1 s2) (fun x u => local_congruence_of_intertwining.ne x (s1 u.1))
      (fun c => (h.matrix_reduction_of_auxiliary_bounds.1 c).mono fun x u => s1 u.1) (mul_vec_eq_zero_of_det_ne_zero.mono fun y u x ⟨v, t, t1, t2, matrix_submodule_bound_combined⟩ w e => let ⟨q, k, l⟩ := u x v w e
        ⟨q, ⟨k, s1 k, t, t1, div_eq_of_homogeneous_elimination_1 t2 (polarization_symm l), matrix_submodule_bound_combined⟩, l⟩) cl
    exact ⟨a, q', u', div_eq_of_homogeneous_elimination_1 e' (projective_ratio_map w c0 e), v⟩
  refine closure_mono ?_ (exists_chart_for_parameter_fiber G.f.siegel_field_condition exi_145 pr Q (fun x => (nz _ b n0).2 (mem_vanishing_ideal_of_homogeneous.1 x _ wei_121 c1)) χ fun f y => ?_)
  · rintro _ ⟨x, u, v, w, rfl⟩
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, -, rfl⟩ := (mul_106 _ fun f u => mem_vanishing_ideal_of_homogeneous.2 fun y v => mem_vanishing_ideal_of_homogeneous.1 u y ((saturation_of_divisor_data.1 o.1).1 v)).1 x u ⟨T, t, by
      simpa only [map_prod, eval_X] using w⟩
    obtain ⟨q, bracket_quadratic_form_le, -, eva_104⟩ := h.ex o.1 s (hW.le mixed_anticommutator_eq_scaled_delta)
    rw [show exists_intermediate_field_with_indep_generators scale_eq_1 c' y = exists_intermediate_field_with_indep_generators scale_eq_1 c' (J q) from funext (is_admissible_matrix.C.homogeneous_coordinate_ratios eva_104 c')] at v ⊢
    exact ⟨q, ⟨bracket_quadratic_form_le, (definable_coordinate_bounds q bracket_quadratic_form_le.1 v).1⟩, (definable_coordinate_bounds q bracket_quadratic_form_le.1 v).2.symm⟩
  · obtain ⟨n, F, f1, f2⟩ := is_admissible_matrix.C.exists_homogeneous_polynomial_chart f c
    refine (f2 _).1 (z n F f1 fun q u => (h.directional_deriv_subset (hyp X Θ f1) ((o.2.2 _ _ (h.closed_lifted_family (hyp X Θ f1)) (hyp X' scale_eq_1 hc) fun w v =>
      or_iff_not_imp_right.2 fun x => ?_).resolve_right fun x => n0 (x wei_121).2) u).2) c0
    obtain ⟨t, ⟨t1, -⟩, t2, matrix_submodule_bound_combined⟩ := h.ex o.1 s v
    obtain ⟨r1, r2⟩ := nz t t1 fun e => x ⟨(s v).1, (elimination_on_chart_overlap hc matrix_submodule_bound_combined).2 e⟩
    exact ⟨(s v).1, t, ⟨t1, (f2 _).2 fun _ => (congrArg (eval · f) (definable_coordinate_bounds t t1 r2).2).symm.trans
      (y _ (fun P u => mem_vanishing_ideal_of_homogeneous.1 u _ t2 r1) r2)⟩, matrix_submodule_bound_combined⟩)⟩
theorem IterateGrowthBounds.directional_deriv_dimension_bound (o : matrix_domain_condition X' (exists_valuation_comparison_family scale_eq_1) W) (s : W ⊆ up X' scale_eq_1 J X) : matrix_domain_condition X (exists_valuation_comparison_family Θ) (iterated_directional_deriv X Θ J W) :=
  ⟨h.iterated_deriv_mem_closed_family G exi_145 o s, let ⟨_, m⟩ := o.2.1; (h.ex o.1 s m).imp fun _ u => u.1, fun _ _ y z t =>
    (o.2.2 _ _ (h.closed_lifted_family y) (h.closed_lifted_family z) fun _ m => let ⟨p, u, _, v⟩ := h.ex o.1 s m
      (t u).imp (fun k => ⟨(s m).1, p, k, v⟩) fun k => ⟨(s m).1, p, k, v⟩).imp (h.directional_deriv_subset y) (h.directional_deriv_subset z)⟩
theorem IterateGrowthBounds.dim_eq_of_directional_deriv (o : matrix_domain_condition X' (exists_valuation_comparison_family scale_eq_1) W) (s : W ⊆ up X' scale_eq_1 J X) : dim X (exists_valuation_comparison_family Θ) (iterated_directional_deriv X Θ J W) = dim X' (exists_valuation_comparison_family scale_eq_1) W := by
  obtain ⟨-, -, polynomial_bound_by_sixth_power, -, mixed_sum_le_cube⟩ := G.f.symplectic_shift _ _ _ (G.f.siegel_finiteness _ _ _ _ _ h.local_congruence_of_intertwining.choose_spec).1
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := G.f.symplectic_shift _ _ _ (G.f.siegel_finiteness _ _ _ _ _ h.exists_projective_image_data.choose_spec).1
  have mono : ∀ {Y Y' : Set A'}, Y ⊆ Y' → iterated_directional_deriv X Θ J Y ⊆ iterated_directional_deriv X Θ J Y' := fun t _ ⟨a, p, b, e, m⟩ => ⟨a, p, b, e, t m⟩
  have le : ∀ n W, matrix_domain_condition X' (exists_valuation_comparison_family scale_eq_1) W → W ⊆ up X' scale_eq_1 J X → n ∈ exists_convex_interpolation_data X (exists_valuation_comparison_family Θ) (iterated_directional_deriv X Θ J W) → n ≤ dim X' (exists_valuation_comparison_family scale_eq_1) W := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ n ih =>
      rintro W o s ⟨c, c1, c2⟩
      obtain ⟨v, t⟩ := c2 (Fin.last n).castSucc
      obtain ⟨f, e⟩ := dot_product_singleton_words _ (m1 _ _ o.1 (h.closed_lifted_family v.1))
      obtain ⟨_, ⟨Y, ⟨⟨mixed_anticommutator_eq_scaled_delta, y2⟩, -⟩, rfl⟩, y⟩ := (polynomial_bound_by_sixth_power _ (f.image (iterated_directional_deriv X Θ J)) (forall_mem_image.2 fun Y y =>
        h.iterated_deriv_mem_closed_family G exi_145 y.1.1 fun w m => s (y.1.2 m).1)).2 _ v fun q m => by
          obtain ⟨a, p, b, k, l⟩ := t m
          obtain ⟨Y, y, u⟩ := e.le ⟨l, h.mem b, p, mem_closed_of_equivalent v.1 m b (polarization_symm k), homogeneous_elimination_refl_1 _⟩
          exact ⟨_, ⟨Y, y, rfl⟩, a, p, b, k, u⟩
      refine (ih Y mixed_anticommutator_eq_scaled_delta (fun w m => s (y2 m).1) ⟨fun i => c i.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
        ⟨(c2 _).1, Subset.trans (c1.monotone (Fin.castSucc_le_castSucc_iff.2 i.le_last)) y⟩⟩).trans_lt ((core_condition_22 Y mixed_anticommutator_eq_scaled_delta).2 W o
        ⟨fun w m => (y2 m).1, fun k => (c1 (Fin.castSucc_lt_last _)).2 ((c2 _).2.trans (h.directional_deriv_subset v.1 fun w m => (y2 (k m)).2))⟩)
  refine le_antisymm (le _ W o s (mixed_sum_le_cube _ (h.directional_deriv_dimension_bound G exi_145 o s)).1.1) ((mixed_sum_le_cube _ (h.directional_deriv_dimension_bound G exi_145 o s)).1.2 ?_)
  obtain ⟨c, c1, c2⟩ := (core_condition_22 W o).1.1
  refine ⟨fun i => iterated_directional_deriv X Θ J (c i), fun i k l => ⟨mono (c1 l).1, fun t => ?_⟩, fun i =>
    ⟨h.directional_deriv_dimension_bound G exi_145 (c2 i).1 ((c2 i).2.trans s), mono (c2 i).2⟩⟩
  obtain ⟨𝒞, f, a, b⟩ := h.fin _ (c2 i).1.1
  obtain ⟨Y, y, u⟩ := (ad_cube_apply_eq_ad_apply 𝒞 f fun Y u => (a Y u).1).2 _ (c2 k).1 fun w m => by
    obtain ⟨p, u, -, v⟩ := h.ex (c2 k).1.1 ((c2 k).2.trans s) m
    obtain ⟨Y, y, z⟩ := (b p u.1).1 (t u)
    exact ⟨Y, y, mem_closed_of_equivalent (a Y y).1 z (s ((c2 k).2 m)).1 v⟩
  exact ((core_condition_22 _ (c2 i).1).2 _ (c2 k).1 (c1 l)).not_ge ((number_field_polynomial_data_2 _ _ u).trans_eq (a Y y).2)
end ArithmeticAlgebra.T
