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

theorem adjoint_add_1 (x y : complex_coordinate_condition n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem adjoint_smul (c : K) (x : complex_coordinate_condition n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem adjoint_zero : ad L K (0 : complex_coordinate_condition n K) = 0 := by simp [ad]

theorem structure_matrix_commutator_expansion (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem lie_bracket_apply (x y : complex_coordinate_condition n K) (k : Fin n) :
    exists_integral_commutator_expansion L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [exists_integral_commutator_expansion, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_mul_ad_eq_double_sum_1 (x y : complex_coordinate_condition n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem smul_mul_vec (c : K) (M : transform_compatible n K) (v : complex_coordinate_condition n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem adjoint_lie_eq_commutator (x y : complex_coordinate_condition n K) :
    ad L K (exists_integral_commutator_expansion L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (exists_integral_commutator_expansion L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, lie_bracket_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := ad_mul_ad_eq_double_sum_1 L x y
  have spe_100 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [ad_mul_ad_eq_double_sum_1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, spe_100, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, structure_matrix_commutator_expansion]

theorem adjoint_derivation_rule (x y v : complex_coordinate_condition n K) :
    ad L K x *ᵥ exists_integral_commutator_expansion L K y v = exists_integral_commutator_expansion L K (ad L K x *ᵥ y) v + exists_integral_commutator_expansion L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (adjoint_lie_eq_commutator L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [exists_integral_commutator_expansion] at h ⊢
  rw [h]; abel

theorem lie_bracket_eigenvalue_add (x y v : complex_coordinate_condition n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (wed_100 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ exists_integral_commutator_expansion L K y v = (a + b) • exists_integral_commutator_expansion L K y v := by
  rw [adjoint_derivation_rule, hy, wed_100]
  simp only [exists_integral_commutator_expansion, adjoint_smul, smul_mul_vec, Matrix.mulVec_smul, add_smul]

theorem commutator_expansion_add_left (y y' v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K (y + y') v = exists_integral_commutator_expansion L K y v + exists_integral_commutator_expansion L K y' v := by
  simp [exists_integral_commutator_expansion, adjoint_add_1, Matrix.add_mulVec]

theorem commutator_expansion_add_right (y v v' : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K y (v + v') = exists_integral_commutator_expansion L K y v + exists_integral_commutator_expansion L K y v' := by
  simp [exists_integral_commutator_expansion, Matrix.mulVec_add]

theorem bracket_smul_left_1 (c : K) (y v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K (c • y) v = c • exists_integral_commutator_expansion L K y v := by
  simp [exists_integral_commutator_expansion, adjoint_smul, smul_mul_vec]

theorem lie_bracket_smul_right (c : K) (y v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K y (c • v) = c • exists_integral_commutator_expansion L K y v := by
  simp [exists_integral_commutator_expansion, Matrix.mulVec_smul]

theorem bracket_zero_left_1 (v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K 0 v = 0 := by simp [exists_integral_commutator_expansion, adjoint_zero]
theorem commutator_expansion_zero_right (v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K v 0 = 0 := by simp [exists_integral_commutator_expansion]

theorem lie_bracket_sub_left (y y' v : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K (y - y') v = exists_integral_commutator_expansion L K y v - exists_integral_commutator_expansion L K y' v := by
  have := commutator_expansion_add_left L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem bracket_sub_right (y v v' : complex_coordinate_condition n K) : exists_integral_commutator_expansion L K y (v - v') = exists_integral_commutator_expansion L K y v - exists_integral_commutator_expansion L K y v' := by
  simp [exists_integral_commutator_expansion, Matrix.mulVec_sub]

theorem lie_bracket_jacobi (c c' b : complex_coordinate_condition n K) :
    exists_integral_commutator_expansion L K (exists_integral_commutator_expansion L K c c') b = exists_integral_commutator_expansion L K c (exists_integral_commutator_expansion L K c' b) - exists_integral_commutator_expansion L K c' (exists_integral_commutator_expansion L K c b) := by
  have h := adjoint_lie_eq_commutator L c c'
  simp only [exists_integral_commutator_expansion] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_arg_10655

section h_arg_9724
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_apply_of_mem_eigenspace {f : Module.End K V} {μ : K} {v : V} (wed_100 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨wed_100, h0⟩)

theorem eigenvalue_mem_minpoly_roots [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (wed_100 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨wed_100, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem eigenspace_induction {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (log_height_add_le_of_finrank_le : ∀ a b, P a → P b → P (a + b)) (h_le_214 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) h_le_214 h0 log_height_add_le_of_finrank_le
end h_arg_9724

theorem aeval_matrix_mul_vec {n : ℕ} {K : Type} [Field K] (M : transform_compatible n K) (p : K[X]) (v : complex_coordinate_condition n K) :
    aeval M p *ᵥ v = aeval M.mulVecLin p v := by
  have h : (Matrix.toLinAlgEquiv' M : Module.End K (complex_coordinate_condition n K)) = M.mulVecLin :=
    LinearMap.ext fun w => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← h, Polynomial.aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]


section h_arg_6496
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def eigenvalue_set (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def eigenvalue_polynomial (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (eigenvalue_set f) id μ

theorem spectral_polynomial_eval_self_1 (f : Module.End K V) {μ : K} (hμ : μ ∈ eigenvalue_set f) : (eigenvalue_polynomial f μ).eval μ = 1 := by
  show (Lagrange.basis (eigenvalue_set f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := eigenvalue_set f) (Set.injOn_id _) hμ

theorem eval_interpolant_of_ne (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ eigenvalue_set f) :
    (eigenvalue_polynomial f μ).eval ν = 0 := by
  show (Lagrange.basis (eigenvalue_set f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := eigenvalue_set f) h hν

theorem eq_sum_spectral_components {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ eigenvalue_set f, aeval f (eigenvalue_polynomial f μ) v := by
  refine eigenspace_induction hD (P := fun v => v = ∑ μ ∈ eigenvalue_set f, aeval f (eigenvalue_polynomial f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_apply_of_mem_eigenspace hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ eigenvalue_set f := eigenvalue_mem_minpoly_roots hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [eval_interpolant_of_ne f hμ hν, zero_smul])
      (fun h => absurd hν h), spectral_polynomial_eval_self_1 f hν, one_smul]

theorem spectral_projection_mem_eigenspace_2 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (eigenvalue_polynomial f μ) v ∈ f.eigenspace μ := by
  refine eigenspace_induction hD (P := fun v => aeval f (eigenvalue_polynomial f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_apply_of_mem_eigenspace hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [eval_interpolant_of_ne f hμν (eigenvalue_mem_minpoly_roots hw h0), zero_smul]; exact zero_mem _

theorem polynomial_preserves_invariant_submodule {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem exists_nonzero_nonintegral_component {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ eigenvalue_set f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (eigenvalue_polynomial f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [eq_sum_spectral_components hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (spectral_projection_mem_eigenspace_2 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end h_arg_6496

theorem half_ne_int_cast (i : ℤ) : (1 / 2 : ℚ) ≠ i := by
  intro h
  have h2 : ((1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem exists_rational_functional_nonintegral {K : Type} [Field K] [CharZero K] (μ : K) (hμ : ∀ i : ℤ, μ ≠ i) :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ i : ℤ, φ μ ≠ i := by
  obtain ⟨base_change_morphism, hei_103⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  by_cases hq : ∃ q : ℚ, (q : K) = μ
  · obtain ⟨q, rfl⟩ := hq
    refine ⟨base_change_morphism, hei_103, fun i hi => ?_⟩
    have h_mem_332 : base_change_morphism (q : K) = q := by
      rw [← Rat.smul_one_eq_cast, map_smul, hei_103, smul_eq_mul, mul_one]
    rw [h_mem_332] at hi
    exact hμ i (by rw [hi]; push_cast; rfl)
  · have commuting_matrix_polynomial_relation : μ ∉ Submodule.span ℚ {(1 : K)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact hq ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨ψ, h_arg_5488, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem commuting_matrix_polynomial_relation inferInstance
    have h_loc_9372 : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : K)}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hψ] at this; exact (Submodule.mem_bot ℚ).mp this
    refine ⟨base_change_morphism + ((1 / 2 - base_change_morphism μ) / ψ μ) • ψ, ?_, fun i => ?_⟩
    · simp [hei_103, h_loc_9372]
    · have : (base_change_morphism + ((1 / 2 - base_change_morphism μ) / ψ μ) • ψ) μ = 1 / 2 := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]; exact half_ne_int_cast i

theorem exists_primitive_root_of_positive {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ} (hN : 0 < N) :
    ∃ ζ : K, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic N K) (degree_cyclotomic_pos N K hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem floor_denominator_product_mul {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (S : Finset K) :
    0 < ∏ μ ∈ S, (φ μ).den ∧ ∀ μ ∈ S, ((⌊((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ⌋ : ℤ) : ℚ) =
      ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ := by
  refine ⟨Finset.prod_pos fun μ _ => (φ μ).den_pos, fun μ hμ => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun ν => (φ ν).den) hμ
  have : ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ = ((m * (φ μ).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((φ μ).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((φ μ).den : ℚ), Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

section h_arg_3313
attribute [local instance] Classical.propDecidable

theorem mem_eigenspace_iff_mul_vec {n : ℕ} {K : Type} [Field K] (M : transform_compatible n K) (μ : K) (v : complex_coordinate_condition n K) :
    v ∈ Module.End.eigenspace M.mulVecLin μ ↔ M *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem matrix_ext_mul_vec {n : ℕ} {K : Type} [Field K] {A B : transform_compatible n K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h _

theorem minimal_polynomial_condition_9 : number_field_minpoly_condition_1 := by
  intro n L K _ _ _ I h_arg_2919 hI A x hxI hsep hadj hnot
  set M := ad L K x with hM
  set f : Module.End K (complex_coordinate_condition n K) := M.mulVecLin with hf
  have hsA : Module.End.IsSemisimple (A.mulVecLin : Module.End K (complex_coordinate_condition n K)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      (LinearMap.ext fun v => by rw [← aeval_matrix_mul_vec, minpoly.aeval]; simp)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj
  obtain ⟨q, tan_101⟩ := hadj
  have hq : aeval A q = M := tan_101
  have hfq : f = aeval A.mulVecLin q :=
    LinearMap.ext fun v => by rw [← aeval_matrix_mul_vec, hq, hf, Matrix.mulVecLin_apply]
  have hD : ⨆ μ, f.eigenspace μ = ⊤ := by
    rw [hfq]; exact (hsA.aeval q).iSup_eigenspace_eq_top
  have hIf : ∀ w ∈ I, f w ∈ I := by
    intro w hw
    have hw' : w ∈ exists_spanning_field_generators L I := by rw [hI.1.2]; exact Submodule.mem_top
    simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap] at hw'
    exact hw' x hxI
  obtain ⟨w, hwI, h_arg_8260⟩ := SetLike.not_le_iff_exists.mp hnot
  have h_loc_24566 : w ∉ ⨆ i : ℤ, f.eigenspace (i : K) := h_arg_8260
  obtain ⟨analytic_at_of_local_condition, h_arg_6358, h_le_7172, hw0⟩ := exists_nonzero_nonintegral_component hD h_loc_24566
  set wei_121 := aeval f (eigenvalue_polynomial f analytic_at_of_local_condition) w with h_arg_11149
  have h_mem_1804 : wei_121 ∈ I := polynomial_preserves_invariant_submodule I hIf _ w hwI
  have h_loc_25207 : wei_121 ∈ f.eigenspace analytic_at_of_local_condition := spectral_projection_mem_eigenspace_2 hD analytic_at_of_local_condition w
  obtain ⟨φ, hφ1, h_arg_12515⟩ := exists_rational_functional_nonintegral analytic_at_of_local_condition h_le_7172
  obtain ⟨h_le_1119, hNe⟩ := floor_denominator_product_mul φ (eigenvalue_set f)
  set N := ∏ μ ∈ eigenvalue_set f, (φ μ).den with hN
  obtain ⟨ζ, hζ⟩ := exists_primitive_root_of_positive (K := K) h_le_1119
  have prime_measure_eq_1 : ζ ≠ 0 := hζ.ne_zero h_le_1119.ne'
  let e : K → ℤ := fun μ => ⌊(N : ℚ) * φ μ⌋
  let c : K → K := fun μ => ζ ^ (e μ)
  have he : ∀ μ ∈ eigenvalue_set f, ((e μ : ℤ) : ℚ) = N * φ μ := hNe
  have add_int_mem : ∀ μ ν, μ ∈ eigenvalue_set f → ν ∈ eigenvalue_set f → μ + ν ∈ eigenvalue_set f → c (μ + ν) = c μ * c ν := by
    intro μ ν hμ hν hμν
    have : e (μ + ν) = e μ + e ν := by
      have h1 := he _ hμν; have h2 := he _ hμ; have h3 := he _ hν
      rw [map_add, mul_add, ← h2, ← h3] at h1
      exact_mod_cast h1
    simp only [c, this, zpow_add₀ prime_measure_eq_1]
  have h_mem_2238 : ∀ μ ∈ eigenvalue_set f, c μ ^ N = 1 := by
    intro μ _
    simp only [c]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have h_loc_14503 : ∀ i : ℤ, ((i : K)) ∈ eigenvalue_set f → c i = 1 := by
    intro i hi
    have h_loc_2392 : φ (i : K) = i := by
      have : (i : K) = (i : ℚ) • (1 : K) := by rw [Rat.smul_one_eq_cast, Rat.cast_intCast]
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    have : e i = N * i := by
      have h1 := he _ hi
      rw [h_loc_2392] at h1
      exact_mod_cast h1
    simp only [c, this]
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have h_loc_18872 : c analytic_at_of_local_condition ≠ 1 := by
    intro h1
    rw [hζ.zpow_eq_one_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    apply h_arg_12515 k
    have h2 := he _ h_arg_6358
    rw [hk] at h2
    push_cast at h2
    have lie_103 : (N : ℚ) ≠ 0 := by exact_mod_cast h_le_1119.ne'
    exact (mul_left_cancel₀ lie_103 h2).symm
  let p : K[X] := ∑ μ ∈ eigenvalue_set f, Polynomial.C (c μ) * eigenvalue_polynomial f μ
  have hp : ∀ μ ∈ eigenvalue_set f, p.eval μ = c μ := by
    intro μ hμ
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [eval_interpolant_of_ne f hν hμ, mul_zero])
      (fun h => absurd hμ h), spectral_polynomial_eval_self_1 f hμ, mul_one]
  set T : transform_compatible n K := aeval M p with hT
  have h_lt_1271 : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = p.eval μ • v := by
    intro μ v wed_100
    rw [hT, aeval_matrix_mul_vec]; exact aeval_apply_of_mem_eigenspace wed_100 p
  have h_le_5949 : T ^ N = 1 := by
    refine matrix_ext_mul_vec fun v => ?_
    rw [Matrix.one_mulVec]
    refine eigenspace_induction hD (P := fun v => T ^ N *ᵥ v = v) (by simp) (fun a b ha hb => by
      rw [Matrix.mulVec_add, ha, hb]) (fun μ v wed_100 => ?_) v
    rw [hT, ← map_pow, aeval_matrix_mul_vec, aeval_apply_of_mem_eigenspace wed_100, Polynomial.eval_pow]
    by_cases h0 : v = 0
    · simp [h0]
    rw [hp μ (eigenvalue_mem_minpoly_roots wed_100 h0), h_mem_2238 μ (eigenvalue_mem_minpoly_roots wed_100 h0), one_smul]
  have h_loc_10795 : ∀ y v, T *ᵥ exists_integral_commutator_expansion L K y v = exists_integral_commutator_expansion L K (T *ᵥ y) (T *ᵥ v) := by
    intro y
    refine eigenspace_induction hD (P := fun y => ∀ v, T *ᵥ exists_integral_commutator_expansion L K y v = exists_integral_commutator_expansion L K (T *ᵥ y) (T *ᵥ v))
      (fun v => by simp [bracket_zero_left_1]) (fun a b ha hb v => by
        rw [commutator_expansion_add_left, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, commutator_expansion_add_left]) ?_ y
    intro μ y hy v
    refine eigenspace_induction hD (P := fun v => T *ᵥ exists_integral_commutator_expansion L K y v = exists_integral_commutator_expansion L K (T *ᵥ y) (T *ᵥ v))
      (by simp [commutator_expansion_zero_right]) (fun a b ha hb => by
        rw [commutator_expansion_add_right, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, commutator_expansion_add_right]) ?_ v
    intro ν v wed_100
    have h_loc_19016 : exists_integral_commutator_expansion L K y v ∈ f.eigenspace (μ + ν) := by
      rw [mem_eigenspace_iff_mul_vec] at hy wed_100 ⊢
      exact lie_bracket_eigenvalue_add L x y v μ ν hy wed_100
    rw [h_lt_1271 _ _ h_loc_19016, h_lt_1271 _ _ hy, h_lt_1271 _ _ wed_100, bracket_smul_left_1, lie_bracket_smul_right, smul_smul]
    by_cases analytic_polynomial_condition_of_special_linear : exists_integral_commutator_expansion L K y v = 0
    · simp [analytic_polynomial_condition_of_special_linear]
    have hy0 : y ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (by rw [h, bracket_zero_left_1])
    have height_cons_one_le_sum : v ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (by rw [h, commutator_expansion_zero_right])
    have hμ := eigenvalue_mem_minpoly_roots hy hy0
    have hν := eigenvalue_mem_minpoly_roots wed_100 height_cons_one_le_sum
    have hμν := eigenvalue_mem_minpoly_roots h_loc_19016 analytic_polynomial_condition_of_special_linear
    rw [hp _ hμ, hp _ hν, hp _ hμν, add_int_mem μ ν hμ hν hμν, mul_comm]
  have h_mem_2393 : IsUnit T := IsUnit.of_pow_eq_one h_le_5949 h_le_1119.ne'
  have h_loc_20291 : ProductFieldAutomorphism L T := by
    refine ⟨h_mem_2393, fun y => matrix_ext_mul_vec fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h_loc_10795 y v
  have hsplit : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = v ∨ ∃ u, v = T *ᵥ u - u := by
    intro μ v wed_100
    by_cases h1 : p.eval μ = 1
    · left; rw [h_lt_1271 _ _ wed_100, h1, one_smul]
    · right
      refine ⟨(p.eval μ - 1)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, h_lt_1271 _ _ wed_100, smul_smul, ← sub_smul]
      have : p.eval μ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [show (p.eval μ - 1)⁻¹ * p.eval μ - (p.eval μ - 1)⁻¹ = (p.eval μ - 1)⁻¹ * (p.eval μ - 1) by ring,
        inv_mul_cancel₀ this, one_smul]
  refine ⟨T, Polynomial.aeval_mem_adjoin_singleton K M, h_loc_20291, isOfFinOrder_iff_pow_eq_one.mpr ⟨N, h_le_1119, h_le_5949⟩, ?_, ?_⟩
  · intro v wed_100
    refine Submodule.iSup_induction _ (motive := fun v => T *ᵥ v = v) wed_100 (fun i v wed_100 => ?_) (by simp)
      (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb])
    have hv' : v ∈ f.eigenspace (i : K) := wed_100
    rw [h_lt_1271 _ _ hv']
    by_cases h0 : v = 0
    · simp [h0]
    have hi := eigenvalue_mem_minpoly_roots hv' h0
    rw [hp _ hi, h_loc_14503 i hi, one_smul]
  · intro 𝔫 hsub hm
    let J : polynomial_base n K := sInf {V : polynomial_base n K | Lie.Sub L V ∧ ∀ v, T *ᵥ v - v ∈ V}
    have h_exists_25 : J ≤ 𝔫 := sInf_le ⟨hsub, hm⟩
    have h_mem_2078 : ∀ v, T *ᵥ v - v ∈ J := fun v => Submodule.mem_sInf.mpr fun V hV => hV.2 v
    have h_subset_3 : Lie.Sub L J := by
      intro a ha b hb
      exact Submodule.mem_sInf.mpr fun V hV => hV.1 a (Submodule.mem_sInf.mp ha V hV) b (Submodule.mem_sInf.mp hb V hV)
    have hfix : ∀ b, T *ᵥ b = b → ∀ c' ∈ J, exists_integral_commutator_expansion L K c' b ∈ J := by
      intro b hb
      let h_loc_23098 : complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K :=
        { toFun := fun c' => exists_integral_commutator_expansion L K c' b
          map_add' := fun _ _ => commutator_expansion_add_left L _ _ _
          map_smul' := fun _ _ => bracket_smul_left_1 L _ _ _ }
      let ScaleDominates : polynomial_base n K := J ⊓ J.comap h_loc_23098
      have h_le_2509 : J ≤ ScaleDominates := by
        refine sInf_le ⟨?_, fun v => ⟨h_mem_2078 v, ?_⟩⟩
        · rintro a ⟨haJ, h_lt_297⟩ a' ⟨h_loc_3946, h_arg_7879⟩
          refine ⟨h_subset_3 a haJ a' h_loc_3946, ?_⟩
          show exists_integral_commutator_expansion L K (exists_integral_commutator_expansion L K a a') b ∈ J
          rw [lie_bracket_jacobi]
          exact sub_mem (h_subset_3 a haJ _ h_arg_7879) (h_subset_3 a' h_loc_3946 _ h_lt_297)
        · show exists_integral_commutator_expansion L K (T *ᵥ v - v) b ∈ J
          rw [lie_bracket_sub_left, ← hb, ← h_loc_10795, hb]
          exact h_mem_2078 _
      exact fun c' hc' => (h_le_2509 hc').2
    have szp_100 : ∀ z c', c' ∈ J → exists_integral_commutator_expansion L K c' z ∈ J := by
      intro z
      refine eigenspace_induction hD (P := fun z => ∀ c', c' ∈ J → exists_integral_commutator_expansion L K c' z ∈ J)
        (fun c' _ => by rw [commutator_expansion_zero_right]; exact zero_mem _)
        (fun a b ha hb c' hc' => by rw [commutator_expansion_add_right]; exact add_mem (ha c' hc') (hb c' hc')) ?_ z
      intro μ z hz c' hc'
      rcases hsplit μ z hz with h | ⟨u, rfl⟩
      · exact hfix z h c' hc'
      · exact h_subset_3 c' hc' _ (h_mem_2078 u)
    have h_loc_11565 : exists_spanning_field_generators L (J ⊓ I) = ⊤ := by
      refine eq_top_iff.mpr fun z _ => ?_
      simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro c' hc'
      refine ⟨szp_100 z c' hc'.1, ?_⟩
      have hz : z ∈ exists_spanning_field_generators L I := by rw [hI.1.2]; exact Submodule.mem_top
      simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hz
      exact hz c' hc'.2
    have eva_108 : J ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨wei_121, ⟨?_, h_mem_1804⟩, hw0⟩
      rcases hsplit analytic_at_of_local_condition wei_121 h_loc_25207 with h | ⟨u, hu⟩
      · exfalso
        rw [h_lt_1271 _ _ h_loc_25207, hp _ h_arg_6358] at h
        have : (c analytic_at_of_local_condition - 1) • wei_121 = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact hw0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h_loc_18872))
      · rw [hu]; exact h_mem_2078 u
    exact le_trans (hI.2 ⟨eva_108, h_loc_11565⟩ inf_le_right) (le_trans inf_le_left h_exists_25)
end h_arg_3313

end finite_scale_index.E7
