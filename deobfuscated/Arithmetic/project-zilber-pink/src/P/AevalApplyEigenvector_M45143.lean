import Mathlib
import P.AlgebraicRatioApproximation_M81238

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex NumberField finite_scale_index.indexed_polynomial_row
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le)
open E (Equ_100 PeriodIsogenyData complex_linear_map_of_rational)
open finite_scale_index.Lie (ProductFieldAutomorphism exists_integral_commutator_expansion)
open Polynomial

section h_arg_10655
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K]

theorem ad_add (x y : complex_coordinate_condition n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_smul_3 (c : K) (x : complex_coordinate_condition n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem coordinate_ad_zero : ad L K (0 : complex_coordinate_condition n K) = 0 := by simp [ad]

theorem cast_structure_commutator (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem bracket_apply_eq_double_sum (x y : complex_coordinate_condition n K) (k : Fin n) :
    exists_integral_commutator_expansion L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [exists_integral_commutator_expansion, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_mul_ad_expansion (x y : complex_coordinate_condition n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem smul_matrix_mul_vec_3 (c : K) (M : transform_compatible n K) (v : complex_coordinate_condition n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem ad_bracket_eq_commutator_2 (x y : complex_coordinate_condition n K) :
    ad L K (exists_integral_commutator_expansion L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (exists_integral_commutator_expansion L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, bracket_apply_eq_double_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := ad_mul_ad_expansion L x y
  have spe_100 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [ad_mul_ad_expansion, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, spe_100, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, cast_structure_commutator]

theorem ad_bracket_leibniz (x y v : complex_coordinate_condition n K) :
    ad L K x *ᵥ exists_integral_commutator_expansion L K y v = exists_integral_commutator_expansion L K (ad L K x *ᵥ y) v + exists_integral_commutator_expansion L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (ad_bracket_eq_commutator_2 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [exists_integral_commutator_expansion] at h ⊢
  rw [h]; abel

theorem commutator_add_smul (x y v : complex_coordinate_condition n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (wed_100 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ exists_integral_commutator_expansion L K y v = (a + b) • exists_integral_commutator_expansion L K y v := by
  rw [ad_bracket_leibniz, hy, wed_100]
  simp only [exists_integral_commutator_expansion, ad_smul_3, smul_matrix_mul_vec_3, Matrix.mulVec_smul, add_smul]

theorem bracket_add_left (y y' v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K (y + y') v = exists_integral_commutator_expansion L K y v + exists_integral_commutator_expansion L K y' v := by
  simp [exists_integral_commutator_expansion, ad_add, Matrix.add_mulVec]

theorem bracket_add_right (y v v' : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K y (v + v') = exists_integral_commutator_expansion L K y v + exists_integral_commutator_expansion L K y v' := by
  simp [exists_integral_commutator_expansion, Matrix.mulVec_add]

theorem commutator_smul_left_1 (c : K) (y v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K (c • y) v = c • exists_integral_commutator_expansion L K y v := by
  simp [exists_integral_commutator_expansion, ad_smul_3, smul_matrix_mul_vec_3]

theorem bracket_smul_right_1 (c : K) (y v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K y (c • v) = c • exists_integral_commutator_expansion L K y v := by
  simp [exists_integral_commutator_expansion, Matrix.mulVec_smul]

theorem commutator_zero_left (v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K 0 v = 0 := by simp [exists_integral_commutator_expansion, coordinate_ad_zero]
theorem commutator_zero_right (v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K v 0 = 0 := by simp [exists_integral_commutator_expansion]

theorem commutator_sub_left (y y' v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K (y - y') v = exists_integral_commutator_expansion L K y v - exists_integral_commutator_expansion L K y' v := by
  have := bracket_add_left L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem commutator_sub_right (y v v' : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K y (v - v') = exists_integral_commutator_expansion L K y v - exists_integral_commutator_expansion L K y v' := by
  simp [exists_integral_commutator_expansion, Matrix.mulVec_sub]

theorem commutator_jacobi (c c' b : complex_coordinate_condition n K) :
    exists_integral_commutator_expansion L K (exists_integral_commutator_expansion L K c c') b = exists_integral_commutator_expansion L K c (exists_integral_commutator_expansion L K c' b) - exists_integral_commutator_expansion L K c' (exists_integral_commutator_expansion L K c b) := by
  have h := ad_bracket_eq_commutator_2 L c c'
  simp only [exists_integral_commutator_expansion] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_arg_10655


theorem bracket_self {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (x : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K x x = 0 := by
  ext k
  rw [bracket_apply_eq_double_sum, Pi.zero_apply]
  have h : ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt i j k]; push_cast; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def lie_bracket_space_3 {n : ℕ} (_L : IntegralLieBracket n) (K : Type) : Type := Fin n → K

section lie_bracket_space_3
variable {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K]

instance lie_bracket_space_3.lie_ring_bracket_space : LieRing (lie_bracket_space_3 L K) :=
  { (inferInstance : AddCommGroup (Fin n → K)) with
    bracket := fun x y => exists_integral_commutator_expansion L K x y
    add_lie := fun x y z => bracket_add_left L x y z
    lie_add := fun x y z => bracket_add_right L x y z
    lie_self := fun x => bracket_self L x
    leibniz_lie := fun x y z => ad_bracket_leibniz L x y z }

instance lie_bracket_space_3.lie_algebra_bracket_space : LieAlgebra K (lie_bracket_space_3 L K) :=
  { (inferInstance : Module K (Fin n → K)) with
    lie_smul := fun c x y => bracket_smul_right_1 L c x y }

instance lie_bracket_space_3.finite_dimensional_bracket_space : FiniteDimensional K (lie_bracket_space_3 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

theorem lie_eq_commutator (x y : lie_bracket_space_3 L K) : ⁅x, y⁆ = (exists_integral_commutator_expansion L K x y : lie_bracket_space_3 L K) := rfl

theorem trace_mul_vec_lin (M : transform_compatible n K) : LinearMap.trace K (Fin n → K) M.mulVecLin = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem killing_form_eq_matrix_trace (x y : lie_bracket_space_3 L K) :
    killingForm K (lie_bracket_space_3 L K) x y = (ad L K x * ad L K y).trace := by
  rw [killingForm_apply_apply, ← trace_mul_vec_lin, Matrix.mulVecLin_mul]
  rfl

theorem trace_cast_structure_mul (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast).trace = (((L.c i * L.c j).trace : ℤ) : K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem killing_det_ne_zero_of_nonempty (hp : (homogeneous_system_of_integral_extension L).Nonempty) : (scaled_mul_mem_filtration L K).det ≠ 0 := by
  obtain ⟨J, blo_104⟩ := hp
  let h_loc_1966 : transform_compatible n ℤ := Matrix.of fun i j => (L.c i * L.c j).trace
  have hk : ∀ (R : Type) [CommRing R], scaled_mul_mem_filtration L R = (Int.castRingHom R).mapMatrix h_loc_1966 := by
    intro R _; ext i j; simp [scaled_mul_mem_filtration, h_loc_1966]
  have h1 := blo_104.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul, hk ℝ, ← RingHom.map_det] at h1
  have int_109 : h_loc_1966.det ≠ 0 := by
    intro h0; apply h1; simp [h0]
  rw [hk K, ← RingHom.map_det, eq_intCast]
  exact_mod_cast int_109

theorem is_killing_of_nonempty (hp : (homogeneous_system_of_integral_extension L).Nonempty) : LieAlgebra.IsKilling K (lie_bracket_space_3 L K) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_⟩
  rw [LieIdeal.mem_killingCompl] at hx
  have wed_100 : scaled_mul_mem_filtration L K *ᵥ x = 0 := by
    ext i
    have := hx (show lie_bracket_space_3 L K from Pi.single i 1) (LieSubmodule.mem_top _)
    erw [killing_form_eq_matrix_trace, ad_mul_ad_expansion, Matrix.trace_sum] at this
    simp only [Matrix.trace_sum, Matrix.trace_smul, trace_cast_structure_mul, Pi.single_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, scaled_mul_mem_filtration, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp [ite_mul, Finset.sum_ite_eq', mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (killing_det_ne_zero_of_nonempty L K hp) wed_100
end lie_bracket_space_3

def lie_coordinates_1 {n : ℕ} {L : IntegralLieBracket n} {K : Type} (y : lie_bracket_space_3 L K) : complex_coordinate_condition n K := y

def lie_coordinate_map {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K] : lie_bracket_space_3 L K →ₗ[K] complex_coordinate_condition n K where
  toFun := lie_coordinates_1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lie_coordinates_zero {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] : lie_coordinates_1 (0 : lie_bracket_space_3 L K) = 0 := rfl
section h_arg_6897
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_apply_eigenvector {f : Module.End K V} {μ : K} {v : V} (wed_100 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨wed_100, h0⟩)

theorem eigenvalue_mem_minpoly_roots_1 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (wed_100 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨wed_100, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem induction_on_eigenspaces {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (log_height_add_le_of_finrank_le : ∀ a b, P a → P b → P (a + b)) (h_le_214 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) h_le_214 h0 log_height_add_le_of_finrank_le
end h_arg_6897


section h_arg_12557
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def eigenvalue_finset (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def spectral_polynomial (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (eigenvalue_finset f) id μ

theorem spectral_polynomial_eval_self (f : Module.End K V) {μ : K} (hμ : μ ∈ eigenvalue_finset f) : (spectral_polynomial f μ).eval μ = 1 := by
  show (Lagrange.basis (eigenvalue_finset f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := eigenvalue_finset f) (Set.injOn_id _) hμ

theorem spectral_polynomial_eval_other (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ eigenvalue_finset f) :
    (spectral_polynomial f μ).eval ν = 0 := by
  show (Lagrange.basis (eigenvalue_finset f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := eigenvalue_finset f) h hν

theorem eq_sum_spectral_projections {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ eigenvalue_finset f, aeval f (spectral_polynomial f μ) v := by
  refine induction_on_eigenspaces hD (P := fun v => v = ∑ μ ∈ eigenvalue_finset f, aeval f (spectral_polynomial f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_apply_eigenvector hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ eigenvalue_finset f := eigenvalue_mem_minpoly_roots_1 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [spectral_polynomial_eval_other f hμ hν, zero_smul])
      (fun h => absurd hν h), spectral_polynomial_eval_self f hν, one_smul]

theorem spectral_projection_mem_eigenspace_1 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (spectral_polynomial f μ) v ∈ f.eigenspace μ := by
  refine induction_on_eigenspaces hD (P := fun v => aeval f (spectral_polynomial f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_apply_eigenvector hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [spectral_polynomial_eval_other f hμν (eigenvalue_mem_minpoly_roots_1 hw h0), zero_smul]; exact zero_mem _

theorem aeval_mem_of_invariant {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem exists_nonintegral_spectral_component {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ eigenvalue_finset f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (spectral_polynomial f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [eq_sum_spectral_projections hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (spectral_projection_mem_eigenspace_1 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end h_arg_12557


section h_arg_9451
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (lie_bracket_space_3 L K)] (H : LieSubalgebra K (lie_bracket_space_3 L K)) [H.IsCartanSubalgebra]

theorem ad_weight_vector (z : H) {χ : H → K} {y : lie_bracket_space_3 L K} (hy : y ∈ rootSpace H χ) :
    ad L K (lie_coordinates_1 (z : lie_bracket_space_3 L K)) *ᵥ lie_coordinates_1 y = χ z • lie_coordinates_1 y := by
  have := lie_eq_smul_of_mem_rootSpace hy z
  rw [LieSubalgebra.coe_bracket_of_module] at this
  exact congrArg lie_coordinates_1 this

theorem sup_root_spaces_eq_top : ⨆ χ : Weight K H (lie_bracket_space_3 L K), (rootSpace H χ).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]

theorem root_space_induction {P : lie_bracket_space_3 L K → Prop} (h0 : P 0) (log_height_add_le_of_finrank_le : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (lie_bracket_space_3 L K)), ∀ y ∈ rootSpace H χ, P y) (v : lie_bracket_space_3 L K) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [sup_root_spaces_eq_top H]; exact Submodule.mem_top)
    (fun χ y hy => hm χ y hy) h0 log_height_add_le_of_finrank_le

theorem induction_on_root_spaces {P : complex_coordinate_condition n K → Prop} (h0 : P 0) (log_height_add_le_of_finrank_le : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (lie_bracket_space_3 L K)), ∀ y ∈ rootSpace H χ, P (lie_coordinates_1 y)) (v : complex_coordinate_condition n K) : P v :=
  root_space_induction H (P := fun y => P (lie_coordinates_1 y)) h0 log_height_add_le_of_finrank_le hm v

theorem projection_span_eq_top_of_integral_weights (z : H) (hz : ∀ χ : Weight K H (lie_bracket_space_3 L K), ∃ k : ℤ, χ z = k) :
    projection_sum_smul_eq_self L (lie_coordinates_1 (z : lie_bracket_space_3 L K)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine induction_on_root_spaces H (P := fun v => v ∈ projection_sum_smul_eq_self L (lie_coordinates_1 (z : lie_bracket_space_3 L K))) (zero_mem _)
    (fun a b ha hb => add_mem ha hb) ?_ v
  intro χ y hy
  obtain ⟨k, hk⟩ := hz χ
  have : lie_coordinates_1 y ∈ wt L (lie_coordinates_1 (z : lie_bracket_space_3 L K)) k := by
    show lie_coordinates_1 y ∈ Module.End.eigenspace (ad L K (lie_coordinates_1 (z : lie_bracket_space_3 L K))).mulVecLin (k : K)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ad_weight_vector H z hy, hk]
  exact (le_iSup (fun i : ℤ => wt L (lie_coordinates_1 (z : lie_bracket_space_3 L K)) i) k) this

variable {H} in
theorem root_space_mem_ideal {I : polynomial_base n K} (hI : exists_spanning_field_generators L I = ⊤) {χ : Weight K H (lie_bracket_space_3 L K)} {a : H}
    (ha : lie_coordinates_1 (a : lie_bracket_space_3 L K) ∈ I) (hχ : χ a ≠ 0) : ∀ y ∈ rootSpace H χ, lie_coordinates_1 y ∈ I := by
  intro y hy
  have hy' : ad L K (lie_coordinates_1 (a : lie_bracket_space_3 L K)) *ᵥ lie_coordinates_1 y ∈ I := by
    have h_loc_7254 : lie_coordinates_1 y ∈ exists_spanning_field_generators L I := by rw [hI]; exact Submodule.mem_top
    simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at h_loc_7254
    exact h_loc_7254 _ ha
  rw [ad_weight_vector H a hy] at hy'
  have := I.smul_mem (χ a)⁻¹ hy'
  rwa [smul_smul, inv_mul_cancel₀ hχ, one_smul] at this

def lie_weight_support (I : polynomial_base n K) : Finset (Weight K H (lie_bracket_space_3 L K)) :=
  Finset.univ.filter fun α => α.IsNonZero ∧ ∀ y ∈ rootSpace H α, lie_coordinates_1 y ∈ I

variable {H} in
theorem coroot_coordinates_mem {I : polynomial_base n K} (hI : exists_spanning_field_generators L I = ⊤) {α : Weight K H (lie_bracket_space_3 L K)} (hα : α ∈ lie_weight_support H I) :
    lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K) ∈ I := by
  have hm := (mem_corootSpace (α : H → K) (x := coroot α)).mp (coroot_mem_corootSpace α)
  have := (Submodule.span_le (p := I.comap (lie_coordinate_map L K))).mpr ?_ hm
  · exact this
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyI := (Finset.mem_filter.mp hα).2.2 y hy
  have hme_111 : lie_coordinates_1 z ∈ exists_spanning_field_generators L I := by rw [hI]; exact Submodule.mem_top
  simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hme_111
  exact hme_111 _ hyI

def weight_index (α : Weight K H (lie_bracket_space_3 L K)) : ℕ := (Fintype.equivFin (Weight K H (lie_bracket_space_3 L K)) α : ℕ)

theorem weight_coordinates_injective : Function.Injective (weight_index H) := fun a b h =>
  (Fintype.equivFin _).injective (Fin.ext h)

def cartan_integer (α χ : Weight K H (lie_bracket_space_3 L K)) : ℤ := chainBotCoeff α χ - chainTopCoeff α χ

theorem weight_coroot_eq_cast_cartan_integer (α χ : Weight K H (lie_bracket_space_3 L K)) : χ (coroot α) = (cartan_integer H α χ : K) := by
  rw [apply_coroot_eq_cast, cartan_integer]

def weight_polynomial (I : polynomial_base n K) (χ : Weight K H (lie_bracket_space_3 L K)) : ℤ[X] :=
  ∑ α ∈ lie_weight_support H I, Polynomial.C (cartan_integer H α χ) * Polynomial.X ^ weight_index H α

variable {H} in
theorem weight_polynomial_ne_zero {I : polynomial_base n K} {χ : Weight K H (lie_bracket_space_3 L K)} (hχ : χ ∈ lie_weight_support H I) : weight_polynomial H I χ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => p.coeff (weight_index H χ)) h0
  simp only [weight_polynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single χ (fun α _ hα => if_neg (fun h => hα (weight_coordinates_injective H h).symm))
    (fun h => absurd hχ h), if_pos rfl] at hc
  have h2 : χ (coroot χ) = 2 := root_apply_coroot (Finset.mem_filter.mp hχ).2.1
  rw [weight_coroot_eq_cast_cartan_integer, hc] at h2
  norm_num at h2

theorem exists_nat_avoiding_weight_roots (I : polynomial_base n K) : ∃ t : ℕ, ∀ χ ∈ lie_weight_support H I, (weight_polynomial H I χ).eval (t : ℤ) ≠ 0 := by
  have hQ : (∏ χ ∈ lie_weight_support H I, weight_polynomial H I χ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ hχ => weight_polynomial_ne_zero hχ
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : ℤ)) Nat.cast_injective fun t => ?_
  obtain ⟨χ, hχ, h0⟩ := h t
  show Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hχ h0

def integral_basis_term (I : polynomial_base n K) (t : ℕ) : H := ∑ α ∈ lie_weight_support H I, ((t : K) ^ weight_index H α) • coroot α

theorem weight_eq_polynomial_eval (I : polynomial_base n K) (t : ℕ) (χ : Weight K H (lie_bracket_space_3 L K)) :
    χ (integral_basis_term H I t) = (((weight_polynomial H I χ).eval (t : ℤ) : ℤ) : K) := by
  rw [← Weight.toLinear_apply, integral_basis_term, map_sum]
  simp only [map_smul, Weight.toLinear_apply, weight_coroot_eq_cast_cartan_integer, smul_eq_mul, weight_polynomial, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by ring

variable {H} in
theorem cartan_element_coordinates_mem {I : polynomial_base n K} (hI : exists_spanning_field_generators L I = ⊤) (t : ℕ) : lie_coordinates_1 ((integral_basis_term H I t : H) : lie_bracket_space_3 L K) ∈ I := by
  have : ((integral_basis_term H I t : H) : lie_bracket_space_3 L K) =
      ∑ α ∈ lie_weight_support H I, ((t : K) ^ weight_index H α) • ((coroot α : H) : lie_bracket_space_3 L K) := by
    simp [integral_basis_term]
  show ((integral_basis_term H I t : H) : lie_bracket_space_3 L K) ∈ I.comap (lie_coordinate_map L K)
  rw [this]
  exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (coroot_coordinates_mem hI hα)
end h_arg_9451

section h_arg_8356
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (lie_bracket_space_3 L K)] {H : LieSubalgebra K (lie_bracket_space_3 L K)} [H.IsCartanSubalgebra]

def cartan_endomorphism (H : LieSubalgebra K (lie_bracket_space_3 L K)) [H.IsCartanSubalgebra] (I : polynomial_base n K) (t : ℕ) : Module.End K (complex_coordinate_condition n K) :=
  (ad L K (lie_coordinates_1 ((integral_basis_term H I t : H) : lie_bracket_space_3 L K))).mulVecLin

theorem weight_coroot_eq_zero_of_not_mem {I : polynomial_base n K} (hI : exists_spanning_field_generators L I = ⊤) {χ β : Weight K H (lie_bracket_space_3 L K)} (hχ : χ ∈ lie_weight_support H I)
    (hβ : β.IsNonZero) (h_mem_2042 : β ∉ lie_weight_support H I) : χ (coroot β) = 0 := by
  have h1 : β (coroot χ) = 0 := by
    by_contra h
    exact h_mem_2042 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, root_space_mem_ideal hI (coroot_coordinates_mem hI hχ) h⟩)
  have h2 := LieModule.traceForm_comm K H (lie_bracket_space_3 L K) (coroot χ) (coroot β)
  rw [traceForm_coroot, traceForm_coroot, h1] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero] at h2
  have eva_108 := inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.mp hχ).2.1)
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (mul_eq_zero.mp h).resolve_left eva_108

theorem weight_apply_eq_zero_of_not_nonzero {χ : Weight K H (lie_bracket_space_3 L K)} (h : ¬ χ.IsNonZero) (a : H) : χ a = 0 := by
  have h' : χ.IsZero := by simpa [Weight.IsNonZero] using h
  exact congrFun h' a

theorem cartan_coordinates_mem_coroot_span {I : polynomial_base n K} (hI : exists_spanning_field_generators L I = ⊤) (y : H) (hy : lie_coordinates_1 (y : lie_bracket_space_3 L K) ∈ I) :
    lie_coordinates_1 (y : lie_bracket_space_3 L K) ∈ Submodule.span K
      (((lie_weight_support H I).image fun α => lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K)) : Set (complex_coordinate_condition n K)) := by
  let ι : H →ₗ[K] complex_coordinate_condition n K := (lie_coordinate_map L K).comp (H.incl : H →ₗ[K] lie_bracket_space_3 L K)
  have hι : ∀ z : H, ι z = lie_coordinates_1 (z : lie_bracket_space_3 L K) := fun _ => rfl
  have htop : ⨆ α : Weight K H (lie_bracket_space_3 L K), ⨆ (_ : α.IsNonZero), (K ∙ coroot α) = (⊤ : Submodule K H) := by
    have := congrArg LieSubmodule.toSubmodule (biSup_corootSpace_eq_top (K := K) (H := H) (L := lie_bracket_space_3 L K))
    simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule,
      coe_corootSpace_eq_span_singleton] using this
  let dedekind_valuation_condition_1 : Submodule K H := Submodule.span K ((fun α => coroot α) '' ((lie_weight_support H I : Finset _) : Set (Weight K H (lie_bracket_space_3 L K))))
  let matrix_inv_and_det_derivative_formulas : Submodule K H := Submodule.span K ((fun α => coroot α) '' {β : Weight K H (lie_bracket_space_3 L K) | β.IsNonZero ∧ β ∉ lie_weight_support H I})
  have hle : (⊤ : Submodule K H) ≤ dedekind_valuation_condition_1 ⊔ matrix_inv_and_det_derivative_formulas := by
    rw [← htop]
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases h_loc_18816 : α ∈ lie_weight_support H I
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, h_loc_18816, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, ⟨hα, h_loc_18816⟩, rfl⟩)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top : y ∈ ⊤))
  have dedekind_valuation : dedekind_valuation_condition_1 ≤ I.comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact coroot_coordinates_mem hI (Finset.mem_coe.mp hα)
  have h_mem_1563 : ι y2 ∈ I := by
    have : y2 = y - mixed_anticommutator_eq_scaled_delta := by rw [← hsum]; abel
    rw [this, map_sub]
    exact sub_mem hy (dedekind_valuation hy1)
  have hz : ∀ χ : Weight K H (lie_bracket_space_3 L K), χ y2 = 0 := by
    intro χ
    by_cases h_le_4882 : χ.IsNonZero
    · by_cases h_mem_743 : χ ∈ lie_weight_support H I
      · have double_le_scaled_pow : matrix_inv_and_det_derivative_formulas ≤ LinearMap.ker (Weight.toLinear K H (lie_bracket_space_3 L K) χ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨β, ⟨hβ, h_mem_2042⟩, rfl⟩
          show Weight.toLinear K H (lie_bracket_space_3 L K) χ (coroot β) = 0
          rw [Weight.toLinear_apply]
          exact weight_coroot_eq_zero_of_not_mem hI h_mem_743 hβ h_mem_2042
        have := double_le_scaled_pow hy2
        rwa [LinearMap.mem_ker, Weight.toLinear_apply] at this
      · by_contra h
        exact h_mem_743 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_le_4882, root_space_mem_ideal hI h_mem_1563 h⟩)
    · exact weight_apply_eq_zero_of_not_nonzero h_le_4882 y2
  have h_loc_8562 : y2 = 0 := by
    have hm : y2 ∈ ⨅ χ : Weight K H (lie_bracket_space_3 L K), χ.ker := by
      refine Submodule.mem_iInf _ |>.mpr fun χ => ?_
      simp only [Weight.ker, LinearMap.mem_ker, Weight.toLinear_apply]
      exact hz χ
    rw [iInf_ker_weight_eq_bot] at hm
    exact (Submodule.mem_bot K).mp hm
  have h_loc_7969 : y = mixed_anticommutator_eq_scaled_delta := by rw [← hsum, h_loc_8562, add_zero]
  have h_loc_13369 : dedekind_valuation_condition_1 ≤ (Submodule.span K
      (((lie_weight_support H I).image fun α => lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K)) : Set (complex_coordinate_condition n K))).comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hα)))
  rw [← hι, h_loc_7969]
  exact h_loc_13369 hy1

theorem regular_cartan_ad {I : polynomial_base n K} (hI : exists_spanning_field_generators L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ lie_weight_support H I, χ (integral_basis_term H I t) ≠ 0)
    {α : Weight K H (lie_bracket_space_3 L K)} (hα : α ∈ lie_weight_support H I) (v : complex_coordinate_condition n K) :
    ad L K (lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K)) *ᵥ aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) v = 0 := by
  refine induction_on_root_spaces H (P := fun v => ad L K (lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K)) *ᵥ
      aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) v = 0) (by simp)
    (fun a b ha hb => by rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]) ?_ v
  intro χ y hy
  have h_loc_11337 : lie_coordinates_1 y ∈ (cartan_endomorphism H I t).eigenspace (χ (integral_basis_term H I t)) := by
    rw [Module.End.mem_eigenspace_iff, cartan_endomorphism, Matrix.mulVecLin_apply, ad_weight_vector H _ hy]
  show ad L K (lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K)) *ᵥ aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) (lie_coordinates_1 y) = 0
  rw [aeval_apply_eigenvector h_loc_11337]
  by_cases hy0 : lie_coordinates_1 y = 0
  · rw [hy0, smul_zero, Matrix.mulVec_zero]
  have hS := eigenvalue_mem_minpoly_roots_1 h_loc_11337 hy0
  by_cases h_arg_443 : χ (integral_basis_term H I t) = 0
  · have h_loc_21700 : χ (coroot α) = 0 := by
      by_cases h_le_4882 : χ.IsNonZero
      · by_contra h
        exact hreg χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_le_4882, root_space_mem_ideal hI (coroot_coordinates_mem hI hα) h⟩) h_arg_443
      · exact weight_apply_eq_zero_of_not_nonzero h_le_4882 _
    rw [Matrix.mulVec_smul, ad_weight_vector H _ hy, h_loc_21700, zero_smul, smul_zero]
  · rw [spectral_polynomial_eval_other _ (Ne.symm h_arg_443) hS, zero_smul, Matrix.mulVec_zero]

theorem zero_projection_mem_span {I : polynomial_base n K} (hI : exists_spanning_field_generators L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ lie_weight_support H I, χ (integral_basis_term H I t) ≠ 0)
    (v : complex_coordinate_condition n K) (wed_100 : v ∈ I) :
    aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) v ∈ Submodule.span K
      (((lie_weight_support H I).image fun α => lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K)) : Set (complex_coordinate_condition n K)) := by
  set S := Submodule.span K
      (((lie_weight_support H I).image fun α => lie_coordinates_1 ((coroot α : H) : lie_bracket_space_3 L K)) : Set (complex_coordinate_condition n K)) with h_loc_17124
  have hnorm : ∀ m x : lie_bracket_space_3 L K, lie_coordinates_1 m ∈ I → lie_coordinates_1 ⁅m, x⁆ ∈ I := by
    intro m x hm
    have hxn : lie_coordinates_1 x ∈ exists_spanning_field_generators L I := by rw [hI]; exact Submodule.mem_top
    simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hxn
    exact hxn _ hm
  let I' : LieIdeal K (lie_bracket_space_3 L K) :=
    { toSubmodule := I.comap (lie_coordinate_map L K)
      lie_mem := fun {x m} hm => by
        show lie_coordinates_1 ⁅x, m⁆ ∈ I
        rw [← lie_skew]
        exact I.neg_mem (hnorm m x hm) }
  have h_loc_1014 := lieIdeal_eq_inf_cartan_sup_biSup_rootSpace (H := H) I'
  have hv' : (show lie_bracket_space_3 L K from v) ∈ (I'.restr H).toSubmodule := wed_100
  rw [h_loc_1014, LieSubmodule.sup_toSubmodule] at hv'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
  rw [LieSubmodule.inf_toSubmodule] at hy
  have h_loc_567 : v = lie_coordinates_1 (y + z) := hyz.symm
  change v = lie_coordinates_1 y + lie_coordinates_1 z at h_loc_567
  rw [h_loc_567, map_add]
  refine add_mem ?_ ?_
  ·
    have hyI : lie_coordinates_1 y ∈ I := (Submodule.mem_inf.mp hy).1
    have h_loc_3987 : y ∈ H := (Submodule.mem_inf.mp hy).2
    have h_loc_19016 : cartan_endomorphism H I t (lie_coordinates_1 y) = 0 := by
      have h0 : ⁅(integral_basis_term H I t : H), (⟨y, h_loc_3987⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have := congrArg (fun w : H => lie_coordinates_1 (w : lie_bracket_space_3 L K)) h0
      simp only [LieSubalgebra.coe_bracket] at this
      exact this
    have h_loc_11337 : lie_coordinates_1 y ∈ (cartan_endomorphism H I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact h_loc_19016
    rw [aeval_apply_eigenvector h_loc_11337]
    by_cases hy0 : lie_coordinates_1 y = 0
    · rw [hy0, smul_zero]; exact zero_mem _
    rw [spectral_polynomial_eval_self _ (eigenvalue_mem_minpoly_roots_1 h_loc_11337 hy0), one_smul]
    exact cartan_coordinates_mem_coroot_span hI ⟨y, h_loc_3987⟩ hyI
  ·
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) (lie_coordinates_1 z) ∈ S)
      hz (fun α z hz => ?_) (by rw [lie_coordinates_zero, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) (lie_coordinates_1 a + lie_coordinates_1 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) (lie_coordinates_1 z) ∈ S)
      hz (fun hle z hz => ?_) (by rw [lie_coordinates_zero, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (cartan_endomorphism H I t) (spectral_polynomial (cartan_endomorphism H I t) 0) (lie_coordinates_1 a + lie_coordinates_1 b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    have h_mem_2530 : α.val ∈ lie_weight_support H I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, LieSubalgebra.isNonZero_coe_root α, fun y hy => hle hy⟩
    have h_loc_11337 : lie_coordinates_1 z ∈ (cartan_endomorphism H I t).eigenspace (α.val (integral_basis_term H I t)) := by
      rw [Module.End.mem_eigenspace_iff, cartan_endomorphism, Matrix.mulVecLin_apply, ad_weight_vector H _ hz]
    rw [aeval_apply_eigenvector h_loc_11337]
    by_cases h_loc_8439 : lie_coordinates_1 z = 0
    · rw [h_loc_8439, smul_zero]; exact zero_mem _
    rw [spectral_polynomial_eval_other _ (Ne.symm (hreg _ h_mem_2530)) (eigenvalue_mem_minpoly_roots_1 h_loc_11337 h_loc_8439), zero_smul]
    exact zero_mem _
theorem finite_submodule_criterion : minimal_polynomial_condition_1 := by
  intro n L K _ _ _ I h_mem_1423 hI
  haveI := is_killing_of_nonempty L K h_mem_1423
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := lie_bracket_space_3 L K)
  haveI : (LieSubalgebra.engel K x0).IsCartanSubalgebra := hx0
  have h_loc_12790 : exists_spanning_field_generators L I = ⊤ := hI.1.2
  obtain ⟨t, ht⟩ := exists_nat_avoiding_weight_roots (LieSubalgebra.engel K x0) I
  have hreg : ∀ χ ∈ lie_weight_support (LieSubalgebra.engel K x0) I, χ (integral_basis_term (LieSubalgebra.engel K x0) I t) ≠ 0 :=
    fun χ hχ => by rw [weight_eq_polynomial_eval]; exact_mod_cast ht χ hχ
  have h_loc_8831 := projection_span_eq_top_of_integral_weights (LieSubalgebra.engel K x0) _ fun χ => ⟨_, weight_eq_polynomial_eval (LieSubalgebra.engel K x0) I t χ⟩
  have hP0 : ∀ b, exists_integral_commutator_expansion L K (lie_coordinates_1 ((integral_basis_term (LieSubalgebra.engel K x0) I t : LieSubalgebra.engel K x0) : lie_bracket_space_3 L K)) b = 0 →
      aeval (cartan_endomorphism (LieSubalgebra.engel K x0) I t) (spectral_polynomial (cartan_endomorphism (LieSubalgebra.engel K x0) I t) 0) b = b := by
    intro b hb
    have hbe : b ∈ (cartan_endomorphism (LieSubalgebra.engel K x0) I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hb
    rw [aeval_apply_eigenvector hbe]
    by_cases h0 : b = 0
    · simp [h0]
    rw [spectral_polynomial_eval_self _ (eigenvalue_mem_minpoly_roots_1 hbe h0), one_smul]
  refine ⟨_, cartan_element_coordinates_mem h_loc_12790 t, h_loc_8831, (lie_weight_support (LieSubalgebra.engel K x0) I).image fun α =>
    lie_coordinates_1 ((LieAlgebra.IsKilling.coroot α : LieSubalgebra.engel K x0) : lie_bracket_space_3 L K), ?_, ?_⟩
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨coroot_coordinates_mem h_loc_12790 hα, projection_span_eq_top_of_integral_weights _ _ fun χ => ⟨_, weight_coroot_eq_cast_cartan_integer _ α χ⟩, fun b hb => ?_⟩
    rw [← hP0 b hb]
    exact regular_cartan_ad h_loc_12790 t hreg hα b
  · intro b hb h_loc_19016
    rw [← hP0 b h_loc_19016]
    exact zero_projection_mem_span h_loc_12790 t hreg b hb
end h_arg_8356

end finite_scale_index.E7
