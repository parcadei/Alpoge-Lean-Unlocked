import Mathlib
import P.ExistsIntegralCommutatorExpansion_M20025

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open MvPolynomial Classical
open indexed_polynomial_row (is_weight_form Sig_100)

section h_arg_14393
variable {D : IsHypersurfacePresentation}

theorem differentiable_point_germ_add {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f + g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem differentiable_point_germ_mul_3 {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) : D.DifferentiablePointGerm (f * g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem differentiable_germ_const (c : ℂ) : D.DifferentiablePointGerm (fun _ => c) := ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem differentiable_point_germ_congr {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (h : Set.EqOn f g D.X) : D.DifferentiablePointGerm g := by
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨φ, hφ, fun y hy => (h hy).symm.trans (e y hy)⟩

theorem pullback_mem_of_eq_on {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : f ∈ D.affine_pullback_mem) (h : Set.EqOn f g D.X) : g ∈ D.affine_pullback_mem := by
  obtain ⟨h1, C, k, b⟩ := hf
  exact ⟨differentiable_point_germ_congr h1 h, C, k, fun y hy => by rw [← h hy]; exact b y hy⟩

theorem const_mem_affine_pullback (c : ℂ) : (fun _ => c : complex_coordinate_condition D.n ℝ → ℂ) ∈ D.affine_pullback_mem :=
  ⟨differentiable_germ_const c, ‖c‖, 0, fun y _ => by simp⟩

theorem pullback_add_mem {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : f ∈ D.affine_pullback_mem) (hg : g ∈ D.affine_pullback_mem) : f + g ∈ D.affine_pullback_mem := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨differentiable_point_germ_add h1 h2, |C| + |C'|, k + k', fun y hy => ?_⟩
  have one : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have p1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have p2 : (1 + ‖y‖) ^ k' ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have bracket_quadratic_form_le : 0 ≤ (1 + ‖y‖) ^ k := by positivity
  have definable_formula_exists_arrays : 0 ≤ (1 + ‖y‖) ^ k' := by positivity
  calc ‖(f + g) y‖ = ‖f y + g y‖ := rfl
    _ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ k + C' * (1 + ‖y‖) ^ k' := add_le_add (b y hy) (b' y hy)
    _ ≤ |C| * (1 + ‖y‖) ^ (k + k') + |C'| * (1 + ‖y‖) ^ (k + k') :=
        add_le_add (mul_le_mul (le_abs_self C) p1 bracket_quadratic_form_le (abs_nonneg C)) (mul_le_mul (le_abs_self C') p2 definable_formula_exists_arrays (abs_nonneg C'))
    _ = (|C| + |C'|) * (1 + ‖y‖) ^ (k + k') := by ring

theorem affine_pullback_mul_mem {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : f ∈ D.affine_pullback_mem) (hg : g ∈ D.affine_pullback_mem) : f * g ∈ D.affine_pullback_mem := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨differentiable_point_germ_mul_3 h1 h2, |C| * |C'|, k + k', fun y hy => ?_⟩
  have bracket_quadratic_form_le : 0 ≤ (1 + ‖y‖) ^ k := by have := norm_nonneg y; positivity
  have definable_formula_exists_arrays : 0 ≤ (1 + ‖y‖) ^ k' := by have := norm_nonneg y; positivity
  have c1 : 0 ≤ C * (1 + ‖y‖) ^ k := (norm_nonneg _).trans (b y hy)
  calc ‖(f * g) y‖ = ‖f y‖ * ‖g y‖ := by simp
    _ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') := mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) c1
    _ ≤ (|C| * (1 + ‖y‖) ^ k) * (|C'| * (1 + ‖y‖) ^ k') :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) bracket_quadratic_form_le) (mul_le_mul_of_nonneg_right (le_abs_self C') definable_formula_exists_arrays)
          ((norm_nonneg _).trans (b' y hy)) (by positivity)
    _ = |C| * |C'| * (1 + ‖y‖) ^ (k + k') := by ring

theorem sum_mem_affine_pullback {ι : Type} (s : Finset ι) (g : ι → complex_coordinate_condition D.n ℝ → ℂ) (h : ∀ i, g i ∈ D.affine_pullback_mem) :
    (fun y => ∑ i ∈ s, g i y) ∈ D.affine_pullback_mem := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const_mem_affine_pullback 0
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact pullback_add_mem (h a) ih

variable (Γ : Subgroup (matrix_transformation_group D.n))

theorem weight_form_zero (k : ℕ) : is_weight_form D Γ k 0 :=
  ⟨const_mem_affine_pullback 0, fun _ _ _ _ => by simp⟩

theorem is_weight_form_one : is_weight_form D Γ 0 (fun _ => 1) := ⟨const_mem_affine_pullback 1, fun _ _ _ _ => by simp⟩

theorem weight_form_add {k : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : is_weight_form D Γ k f) (hg : is_weight_form D Γ k g) : is_weight_form D Γ k (f + g) :=
  ⟨pullback_add_mem hf.1 hg.1, fun γ hγ y hy => by simp [hf.2 γ hγ y hy, hg.2 γ hγ y hy, mul_add]⟩

theorem weight_form_smul {k : ℕ} (c : ℂ) {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : is_weight_form D Γ k f) : is_weight_form D Γ k (c • f) := by
  refine ⟨?_, fun γ hγ y hy => by rw [Pi.smul_apply, Pi.smul_apply, hf.2 γ hγ y hy, smul_eq_mul, smul_eq_mul]; ring⟩
  have : c • f = (fun _ => c) * f := by funext y; simp
  rw [this]; exact affine_pullback_mul_mem (const_mem_affine_pullback c) hf.1

theorem weight_form_mul {a b : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : is_weight_form D Γ a f) (hg : is_weight_form D Γ b g) : is_weight_form D Γ (a + b) (f * g) :=
  ⟨affine_pullback_mul_mem hf.1 hg.1, fun γ hγ y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ hγ y hy, hg.2 γ hγ y hy, pow_add]; ring⟩

theorem is_weight_form_mono {Γ' : Subgroup (matrix_transformation_group D.n)} (hΓ : Γ' ≤ Γ) {k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : is_weight_form D Γ k f) :
    is_weight_form D Γ' k f := ⟨hf.1, fun γ hγ => hf.2 γ (hΓ hγ)⟩

theorem decomposition_iff_weight_form {M k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} : D.OrthogonalTripotentDecomposition M k f ↔ is_weight_form D (D.norm_kronecker_eq_mul M) k f := Iff.rfl

theorem arithmetic_action_one_3 (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (1 : matrix_transformation_group D.n) y = y := by
  simp [arithmeticAction_1]

theorem arithmetic_action_mul_3 (a b : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (a * b) y = arithmeticAction_1 a (arithmeticAction_1 b y) := by
  simp only [arithmeticAction_1, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem arithmetic_action_image_eq {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : arithmeticAction_1 γ '' D.X = D.X := by
  unfold IsHypersurfacePresentation.norm_kronecker_eq_mul at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1.2
  | one => ext y; simp [arithmetic_action_one_3]
  | mul a b _ _ ha hb =>
    rw [show arithmeticAction_1 (a * b) = arithmeticAction_1 a ∘ arithmeticAction_1 b from funext (arithmetic_action_mul_3 a b), Set.image_comp, hb, ha]
  | inv a _ ha =>
    calc arithmeticAction_1 a⁻¹ '' D.X = arithmeticAction_1 a⁻¹ '' (arithmeticAction_1 a '' D.X) := by rw [ha]
      _ = D.X := by
        rw [Set.image_image]
        simp [← arithmetic_action_mul_3, arithmetic_action_one_3]

theorem arithmetic_action_mem_1 {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X := by
  rw [← arithmetic_action_image_eq h]; exact ⟨y, hy, rfl⟩

end h_arg_14393

section h_arg_7000
variable {D : IsHypersurfacePresentation} {M w : ℕ}

def complex_slice_value (F : D.X × ℂ → ℂ) (t : ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ := if h : y ∈ D.X then F (⟨y, h⟩, t) else 0

theorem finite_family_bound_eq_slice (r : BoundedProductRing D M w) : fif_100 r = complex_slice_value r.1 1 := rfl

def fiberwise_analytic_condition (D : IsHypersurfacePresentation) (F : D.X × ℂ → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (g : ι → complex_coordinate_condition D.n ℝ → ℂ),
  (∀ i, g i ∈ D.affine_pullback_mem) ∧ ∀ p, F p = ∑ i, p.2 ^ e i * g i p.1

theorem bounded_product_mem {F : D.X × ℂ → ℂ} (hF : F ∈ BoundedProductRing D M w) : fiberwise_analytic_condition D F := by
  unfold BoundedProductRing at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => k, fun _ => f, fun _ => hf.1, fun p => by simp [hat]⟩
  | algebraMap c =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => c, fun _ => const_mem_affine_pullback c, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim g g', by rintro (i | i) <;> simp [hg, hg'],
      fun p => by simp [hx, hy, Fintype.sum_sum_type]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    refine ⟨ι × ι', inferInstance, fun q => e q.1 + e' q.2, fun q => g q.1 * g' q.2,
      fun q => affine_pullback_mul_mem (hg _) (hg' _), fun p => ?_⟩
    rw [Pi.mul_apply, hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, pow_add]; ring

theorem slice_mem_affine_pullback {F : D.X × ℂ → ℂ} (h : fiberwise_analytic_condition D F) (t : ℂ) : complex_slice_value F t ∈ D.affine_pullback_mem := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  have hs : (fun y => ∑ i ∈ Finset.univ, (fun i y => t ^ e i * g i y) i y) ∈ D.affine_pullback_mem :=
    sum_mem_affine_pullback _ _ fun i => (affine_pullback_mul_mem (const_mem_affine_pullback (t ^ e i)) (hg i) :)
  exact pullback_mem_of_eq_on hs fun y hy => by simp [complex_slice_value, hy, hF]

theorem eq_zero_of_infinite_fibers {F : D.X × ℂ → ℂ} (h : fiberwise_analytic_condition D F) (A : Set ℂ) (hA : A.Infinite)
    (hz : ∀ t ∈ A, ∀ y, F (y, t) = 0) : F = 0 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  funext p
  let P : Polynomial ℂ := ∑ i, Polynomial.C (g i p.1) * Polynomial.X ^ e i
  have ev : ∀ t, P.eval t = F (p.1, t) := fun t => by
    rw [hF]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have P0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hA.mono fun t ht => by
    show P.IsRoot t
    rw [Polynomial.IsRoot.def, ev]; exact hz t ht p.1)
  have e2 := ev p.2
  rw [P0, Polynomial.eval_zero] at e2
  simpa using e2.symm

theorem bounded_product_is_domain (hI : D.root_algebra_compatibility D.X) : IsDomain (BoundedProductRing D M w) := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  haveI : Nontrivial (BoundedProductRing D M w) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun r : BoundedProductRing D M w => r.1 (⟨D.y₀, hy0⟩, 0)) h
    simp at this⟩⟩
  haveI : NoZeroDivisors (BoundedProductRing D M w) := ⟨fun {a b} hab => by
    have ha := bounded_product_mem a.2
    have hb := bounded_product_mem b.2
    have key : ∀ t : ℂ, (∀ y : D.X, a.1 (y, t) = 0) ∨ ∀ y : D.X, b.1 (y, t) = 0 := fun t => by
      have hh := hI _ _ (slice_mem_affine_pullback ha t).1 (slice_mem_affine_pullback hb t).1 (fun y hy => by
        have := congrArg (fun r : BoundedProductRing D M w => r.1 (⟨y, hy⟩, t)) hab
        simpa [complex_slice_value, hy] using this)
      rcases hh with h | h
      · exact Or.inl fun y => by simpa [complex_slice_value, y.2] using h y.1 y.2
      · exact Or.inr fun y => by simpa [complex_slice_value, y.2] using h y.1 y.2
    have hu : {t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0} = Set.univ :=
      Set.eq_univ_of_forall key
    have hinf : ({t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0}).Infinite := by
      rw [hu]; exact Set.infinite_univ
    rcases Set.infinite_union.1 hinf with h | h
    · exact Or.inl (Subtype.ext ((eq_zero_of_infinite_fibers ha _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))
    · exact Or.inr (Subtype.ext ((eq_zero_of_infinite_fibers hb _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

theorem residue_set_top (n : ℕ) : derivation_residue_set (⊤ : RootCorootAxioms n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j; simp only [cartier_operator_of_perfect_field]; split_ifs <;> simp

theorem root_algebra_compatibility_of_nondegeneracy (h5 : F.lie_trace_nondegeneracy) (D : IsHypersurfacePresentation) : D.root_algebra_compatibility D.X := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have exists_spanning_field_generators : D.lie_subspace_compatible ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, fun _ _ => by
    rw [residue_set_top]; exact Submodule.mem_top⟩
  have h := (h5 D ⊤ D.y₀ exists_spanning_field_generators).2.2.2.2.2.2.2.1
  have ws : D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X := by
    ext y; simp [IsHypersurfacePresentation.analytic_sequence_of_auxiliary_hypotheses, residue_set_top]
  rwa [ws] at h

theorem mem_invariant_forms_iff {Γ : Subgroup (matrix_transformation_group D.n)} {k : ℕ} {r : BoundedProductRing D M w} :
    r ∈ invariant_forms_submodule M w Γ k ↔ ∃ f, is_weight_form D Γ (w * k) f ∧ r.1 = hat D k f := by
  constructor
  · intro h
    unfold invariant_forms_submodule at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, weight_form_zero Γ _, by funext p; simp [hat]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, ex⟩ := hx
      obtain ⟨g, hg, specialize_coefficients⟩ := hy
      exact ⟨f + g, weight_form_add Γ hf hg, by funext p; simp [ex, specialize_coefficients, hat, mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, ex⟩ := hx
      exact ⟨c • f, weight_form_smul Γ c hf, by funext p; simp [ex, hat]; try ring⟩
  · intro h; exact Submodule.subset_span h

theorem invariant_forms_mul_mem {Γ : Subgroup (matrix_transformation_group D.n)} {j k : ℕ} {a b : BoundedProductRing D M w} (ha : a ∈ invariant_forms_submodule M w Γ j)
    (hb : b ∈ invariant_forms_submodule M w Γ k) : a * b ∈ invariant_forms_submodule M w Γ (j + k) := by
  obtain ⟨f, hf, complex_linear_part_basis⟩ := mem_invariant_forms_iff.1 ha
  obtain ⟨g, hg, antilinear_part_eq⟩ := mem_invariant_forms_iff.1 hb
  refine mem_invariant_forms_iff.2 ⟨f * g, by rw [mul_add]; exact weight_form_mul Γ hf hg, ?_⟩
  funext p; simp [complex_linear_part_basis, antilinear_part_eq, hat, pow_add]; try ring

theorem one_mem_invariant_forms (Γ : Subgroup (matrix_transformation_group D.n)) : (1 : BoundedProductRing D M w) ∈ invariant_forms_submodule M w Γ 0 :=
  mem_invariant_forms_iff.2 ⟨fun _ => 1, by rw [mul_zero]; exact is_weight_form_one Γ, by funext p; simp [hat]⟩

theorem hat_mem_bounded_product {k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.OrthogonalTripotentDecomposition M (w * k) f) : hat D k f ∈ BoundedProductRing D M w :=
  Algebra.subset_adjoin ⟨k, f, hf, rfl⟩

theorem isup_invariant_forms_eq_top : ⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k = ⊤ := by
  have mul : ∀ a b : BoundedProductRing D M w, a ∈ ⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k → b ∈ ⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k →
      a * b ∈ ⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k := by
    intro a b ha hb
    rw [Submodule.iSup_eq_span] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j + k, invariant_forms_mul_mem hj hk⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ BoundedProductRing D M w), (⟨F, hF⟩ : BoundedProductRing D M w) ∈ ⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k := by
    intro F hF
    unfold BoundedProductRing at hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, f, hf, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem k (mem_invariant_forms_iff.2 ⟨f, hf, rfl⟩)
    | algebraMap c =>
      convert Submodule.smul_mem (⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k) c
        (Submodule.mem_iSup_of_mem 0 (one_mem_invariant_forms (M := M) (w := w) (D.norm_kronecker_eq_mul M))) using 1
      apply Subtype.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul _ _ hx hy
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  exact key F hF

theorem invariant_components_eq_zero {Γ : Subgroup (matrix_transformation_group D.n)} (s : Finset ℕ) (v : ℕ → BoundedProductRing D M w) (wed_100 : ∀ k, v k ∈ invariant_forms_submodule M w Γ k)
    (h0 : ∑ k ∈ s, v k = 0) : ∀ k ∈ s, v k = 0 := by
  choose f hf lie_generators_eq_smul using fun k => mem_invariant_forms_iff.1 (wed_100 k)
  intro k hk
  apply Subtype.ext
  rw [lie_generators_eq_smul k, ZeroMemClass.coe_zero]
  funext p
  have hp : ∀ t : ℂ, ∑ j ∈ s, t ^ j * f j p.1 = 0 := fun t => by
    have := congrArg (fun r : BoundedProductRing D M w => r.1 (p.1, t)) h0
    simpa [lie_generators_eq_smul, hat, Finset.sum_apply] using this
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (f j p.1) * Polynomial.X ^ j
  have P0 : P = 0 := Polynomial.funext fun t => by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hp t]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff k) P0
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] at hc
  simp [hat, hc]

theorem exists_weight_form_representation {Γ : Subgroup (matrix_transformation_group D.n)} (hΓ : Γ ≤ D.norm_kronecker_eq_mul 3) (k : ℕ) (r : BoundedProductRing D M w) :
    r ∈ invariant_forms_submodule M w Γ k ↔ is_weight_form D Γ (w * k) (fif_100 r) ∧ r.1 = hat D k (fif_100 r) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := mem_invariant_forms_iff.1 h
    have gradient_eq_fderiv_sum : ∀ y ∈ D.X, fif_100 r y = f y := fun y hy => by simp [fif_100, hy, e, hat]
    refine ⟨⟨pullback_mem_of_eq_on hf.1 fun y hy => (gradient_eq_fderiv_sum y hy).symm, fun γ hγ y hy => ?_⟩, ?_⟩
    · rw [gradient_eq_fderiv_sum _ (arithmetic_action_mem_1 (hΓ hγ) hy), gradient_eq_fderiv_sum y hy, hf.2 γ hγ y hy]
    · rw [e]; funext p; simp [hat, gradient_eq_fderiv_sum p.1 p.1.2]
  · rintro ⟨h1, h2⟩; exact mem_invariant_forms_iff.2 ⟨fif_100 r, h1, h2⟩

end h_arg_7000

theorem finite_set_of_trace_nondegeneracy (h5 : F.lie_trace_nondegeneracy) : multivariate_polynomial_degree_condition_1 := fun D M w =>
  ⟨bounded_product_is_domain (root_algebra_compatibility_of_nondegeneracy h5 D), fun r => slice_mem_affine_pullback (bounded_product_mem r.2) 1, isup_invariant_forms_eq_top, fun s v wed_100 h0 => invariant_components_eq_zero s v wed_100 h0,
    fun Γ hΓ k r => exists_weight_form_representation hΓ k r⟩

end finite_scale_index.IntegralFieldExtensions_4
