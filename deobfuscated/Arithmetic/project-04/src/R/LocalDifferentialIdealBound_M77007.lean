import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.DifferentialBasisOfUnitDet_M51147
import R.OneTmulEqZeroOfMemMaximalMul_M77137
import R.ResidueTensorDifferentialMul_M66133

open scoped TensorProduct

namespace SchemeGeometry_7
namespace PolynomialGeometry

section h_arg_859

private theorem repr_of_tensor_eq_zero {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : Type*} [Fintype n]
    (map_polynomial_family_comp : Module.Basis n A M) (x : M)
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x = 0) (i : n) :
    map_polynomial_family_comp.repr x i ∈ IsLocalRing.maximalIdeal A := by
  classical
  obtain ⟨bilinear_operation_bound, h_loc_1268⟩ : ∃ bilinear_operation_bound : Module.Basis n (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ j, bilinear_operation_bound j = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] map_polynomial_family_comp j :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) map_polynomial_family_comp, fun j => by simp⟩
  have hlo_102 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have complex_derivative_eq : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, complex_derivative_eq, mul_one]
  have h_loc_17490 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x
      = ∑ j : n, IsLocalRing.residue A (map_polynomial_family_comp.repr x j) • bilinear_operation_bound j := by
    conv_lhs => rw [← map_polynomial_family_comp.sum_repr x]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hlo_102, h_loc_1268 j]
  have h2 : bilinear_operation_bound.repr ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x) i = 0 := by
    rw [h]
    simp
  rw [h_loc_17490, Module.Basis.repr_sum_self] at h2
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact h2

private theorem residue_basis_lift {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (extend_rational_matrix_algebra : Module.Basis ι A M) (G : ι → M)
    (B' : Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] M))
    (hB' : ∀ i, B' i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] G i) :
    IsLocalRing.residue A (extend_rational_matrix_algebra.det G) ≠ 0 := by
  classical
  obtain ⟨bilinear_operation_bound, h_loc_1268⟩ : ∃ bilinear_operation_bound : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ i, bilinear_operation_bound i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] extend_rational_matrix_algebra i :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) extend_rational_matrix_algebra, fun i => by simp⟩
  have hlo_102 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have complex_derivative_eq : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, complex_derivative_eq, mul_one]
  have h_loc_21243 : ∀ i j : ι, bilinear_operation_bound.repr (B' j) i = IsLocalRing.residue A (extend_rational_matrix_algebra.toMatrix G i j) := by
    intro i j
    have h_le_4151 : B' j = ∑ l : ι, IsLocalRing.residue A (extend_rational_matrix_algebra.repr (G j) l) • bilinear_operation_bound l := by
      rw [hB' j]
      conv_lhs => rw [← extend_rational_matrix_algebra.sum_repr (G j)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hlo_102, h_loc_1268 l]
    rw [h_le_4151, Module.Basis.repr_sum_self, Module.Basis.toMatrix_apply]
  have dif_105 : bilinear_operation_bound.det (⇑B') = IsLocalRing.residue A (extend_rational_matrix_algebra.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact h_loc_21243 i j
  rw [← dif_105]
  exact (bilinear_operation_bound.isUnit_det B').ne_zero

private theorem local_differential_ideal_bound (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (map_polynomial_family_comp : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_loc_8806 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] (z : A) (hz : z ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A z = 0) :
    z ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨coordinate_relation_set, h_arg_10878⟩ : ∃ coordinate_relation_set : Ideal A, coordinate_relation_set = IsLocalRing.maximalIdeal A * J := ⟨_, rfl⟩
  have h_mem_1782 : ∀ c ∈ IsLocalRing.maximalIdeal A, ∀ u ∈ J, c * u ∈ coordinate_relation_set := by
    intro c hc u hu
    rw [h_arg_10878]
    exact Ideal.mul_mem_mul hc hu
  have h_le_1981 : coordinate_relation_set ≤ J := by
    rw [h_arg_10878]
    exact Ideal.mul_le_right
  have h_loc_14185 : ∀ (c : A) (x : A ⧸ coordinate_relation_set), c • x = Ideal.Quotient.mk coordinate_relation_set c * x := by
    intro c x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have h_loc_10558 : ∀ c u : A,
      c • (Ideal.Quotient.mk coordinate_relation_set u) = Ideal.Quotient.mk coordinate_relation_set (c * u) := by
    intro c u
    rw [h_loc_14185, ← map_mul]
  have h_lt_505 : ∀ a ∈ coordinate_relation_set, (Ideal.Quotient.mkₐ A J) a = 0 := by
    intro a ha
    show Ideal.Quotient.mk J a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h_le_1981 ha)
  let h_loc_17941 : (A ⧸ coordinate_relation_set) →ₐ[A] (A ⧸ J) :=
    Ideal.Quotient.liftₐ coordinate_relation_set (Ideal.Quotient.mkₐ A J) h_lt_505
  let ρ : (A ⧸ coordinate_relation_set) →ₐ[k] (A ⧸ J) := h_loc_17941.restrictScalars k
  have h_loc_18680 : ∀ a : A, h_loc_17941 (Ideal.Quotient.mk coordinate_relation_set a) = Ideal.Quotient.mk J a := fun _ => rfl
  have h_loc_11403 : ∀ a : A, ρ (Ideal.Quotient.mk coordinate_relation_set a) = Ideal.Quotient.mk J a := fun _ => rfl
  have h_surj_21 : Function.Surjective ρ := by
    intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk coordinate_relation_set a, h_loc_11403 a⟩
  have h_loc_20508 : RingHom.ker (ρ : (A ⧸ coordinate_relation_set) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    rw [pow_two]
    refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro u hu v wed_100
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      have h1 : Ideal.Quotient.mk J a = 0 := by
        rw [← h_loc_11403 a]
        exact RingHom.mem_ker.mp hu
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hb : b ∈ J := by
      have h1 : Ideal.Quotient.mk J b = 0 := by
        rw [← h_loc_11403 b]
        exact RingHom.mem_ker.mp wed_100
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h_mem_1782 a (h_loc_8806 ha) b hb
  have height_bound_prod : ∀ u v : A ⧸ coordinate_relation_set, h_loc_17941 u = 0 → h_loc_17941 v = 0 → u * v = 0 := by
    intro u v hu wed_100
    have hmem : u * v ∈ RingHom.ker (ρ : (A ⧸ coordinate_relation_set) →+* (A ⧸ J)) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hu) (RingHom.mem_ker.mpr wed_100)
    rw [h_loc_20508] at hmem
    simpa using hmem
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ coordinate_relation_set), ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surj_21 ⟨2, h_loc_20508⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surj_21 ⟨2, h_loc_20508⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  have h_loc_8589 : ∀ c : A ⧸ J, h_loc_17941 (σ c) = c := fun c => hσ c
  have h_loc_2686 : ∀ a : A,
      h_loc_17941 (Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a)) = 0 := by
    intro a
    rw [map_sub, h_loc_18680 a, h_loc_8589 (Ideal.Quotient.mk J a), sub_self]
  have h_loc_9180 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk coordinate_relation_set (c • a) = c • Ideal.Quotient.mk coordinate_relation_set a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ coordinate_relation_set)]
  have h_loc_1446 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ J)]
  have log_height_add_le_of_finrank_le : ∀ a b : A,
      Ideal.Quotient.mk coordinate_relation_set (a + b) - σ (Ideal.Quotient.mk J (a + b))
        = (Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a))
          + (Ideal.Quotient.mk coordinate_relation_set b - σ (Ideal.Quotient.mk J b)) := by
    intro a b
    simp only [map_add]
    ring
  have h_loc_11497 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk coordinate_relation_set (c • a) - σ (Ideal.Quotient.mk J (c • a))
        = (RingHom.id k) c • (Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a)) := by
    intro c a
    show Ideal.Quotient.mk coordinate_relation_set (c • a) - σ (Ideal.Quotient.mk J (c • a))
      = c • (Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a))
    rw [h_loc_9180 c a, h_loc_1446 c a, map_smul, smul_sub]
  have h_loc_1693 : ∀ a b : A,
      Ideal.Quotient.mk coordinate_relation_set (a * b) - σ (Ideal.Quotient.mk J (a * b))
        = a • (Ideal.Quotient.mk coordinate_relation_set b - σ (Ideal.Quotient.mk J b))
          + b • (Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a)) := by
    intro a b
    have hz2 := height_bound_prod (Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a))
      (Ideal.Quotient.mk coordinate_relation_set b - σ (Ideal.Quotient.mk J b)) (h_loc_2686 a) (h_loc_2686 b)
    rw [h_loc_14185 a, h_loc_14185 b]
    simp only [map_mul]
    linear_combination -hz2
  obtain ⟨h_arg_6238, h_loc_14633⟩ : ∃ D : Derivation k A (A ⧸ coordinate_relation_set),
      ∀ a : A, D a = Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a) :=
    ⟨Derivation.mk'
      { toFun := fun a => Ideal.Quotient.mk coordinate_relation_set a - σ (Ideal.Quotient.mk J a)
        map_add' := log_height_add_le_of_finrank_le
        map_smul' := h_loc_11497 } h_loc_1693, fun _ => rfl⟩
  have h_le_986 : ∀ a : A,
      h_arg_6238.liftKaehlerDifferential (KaehlerDifferential.D k A a) = h_arg_6238 a := by
    intro a
    simp [Derivation.liftKaehlerDifferential_comp_D]
  have hcomp : ∀ ω : KaehlerDifferential k A,
      h_loc_17941 (h_arg_6238.liftKaehlerDifferential ω) = 0 := by
    have exists_det_difference_representation : (⊤ : Submodule A (KaehlerDifferential k A)) ≤
        LinearMap.ker (h_loc_17941.toLinearMap.comp h_arg_6238.liftKaehlerDifferential) := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro y ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      show h_loc_17941 (h_arg_6238.liftKaehlerDifferential (KaehlerDifferential.D k A a)) = 0
      rw [h_le_986 a, h_loc_14633 a]
      exact h_loc_2686 a
    intro ω
    have h2 := exists_det_difference_representation (Submodule.mem_top : ω ∈ ⊤)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact h2
  have h_loc_16179 : ∀ i : n,
      map_polynomial_family_comp.repr (KaehlerDifferential.D k A z) i ∈ IsLocalRing.maximalIdeal A :=
    fun i => repr_of_tensor_eq_zero map_polynomial_family_comp (KaehlerDifferential.D k A z) h0 i
  have h_ne_zero_1086 : ∀ i : n, ∃ u : A, u ∈ J ∧
      h_arg_6238.liftKaehlerDifferential (map_polynomial_family_comp i) = Ideal.Quotient.mk coordinate_relation_set u := by
    intro i
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (h_arg_6238.liftKaehlerDifferential (map_polynomial_family_comp i))
    refine ⟨u, ?_, hu.symm⟩
    have h1 : h_loc_17941 (Ideal.Quotient.mk coordinate_relation_set u) = 0 := by
      rw [hu]
      exact hcomp (map_polynomial_family_comp i)
    rw [h_loc_18680 u] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hsum : h_arg_6238.liftKaehlerDifferential (KaehlerDifferential.D k A z) = 0 := by
    conv_lhs => rw [← map_polynomial_family_comp.sum_repr (KaehlerDifferential.D k A z)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, h_mem_1419, hu⟩ := h_ne_zero_1086 i
    rw [map_smul, hu, h_loc_10558, Ideal.Quotient.eq_zero_iff_mem]
    exact h_mem_1782 _ (h_loc_16179 i) u h_mem_1419
  have h_loc_612 : Ideal.Quotient.mk coordinate_relation_set z
      = h_arg_6238.liftKaehlerDifferential (KaehlerDifferential.D k A z) := by
    rw [h_le_986 z, h_loc_14633 z, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have h_le_4222 : Ideal.Quotient.mk coordinate_relation_set z = 0 := by
    rw [h_loc_612, hsum]
  rw [← h_arg_10878]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h_le_4222

private theorem local_ideal_differential_bound (k : Type*) [CommRing k] (A : Type*) [CommRing A]
    [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (map_polynomial_family_comp : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_arg_5 : J.FG)
    (h_loc_8806 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (hlo_136 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) := by
  classical
  have h_loc_16568 : (IsLocalRing.maximalIdeal A • J : Ideal A)
      = IsLocalRing.maximalIdeal A * J := by
    rw [Ideal.smul_eq_mul]
  refine le_antisymm ?_ ?_
  · have exists_square_parameter_configuration : J ≤ Ideal.span (Set.range x) ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [h_loc_16568]
      intro y hy
      have hy' := hlo_136 y hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨c, hc⟩ := hy'
      obtain ⟨c', hc'⟩ : ∃ c' : Fin r → A, ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * x i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (x i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (x i),
          KaehlerDifferential.residue_tensor_differential_mul, hc' i]
        exact h_loc_8806 (hxJ i)
      have h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y - ∑ i, c' i * x i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have h_mem_2363 : y - ∑ i, c' i * x i ∈ J :=
        Submodule.sub_mem _ hy
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxJ i))
      have hsq := local_differential_ideal_bound k A map_polynomial_family_comp J h_loc_8806 _ h_mem_2363 h0
      have hrw : y = (y - ∑ i, c' i * x i) + ∑ i, c' i * x i := by ring
      rw [hrw]
      refine Submodule.add_mem _ (Submodule.mem_sup_right hsq) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h_loc_19171 : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have h_mem_1612 : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]; exact Submodule.mem_top
      have hz : (1 : A) = 0 := by simp at h_mem_1612
      exact one_ne_zero hz
    exact Submodule.le_of_le_smul_of_le_jacobson_bot h_arg_5
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) h_loc_19171).ge exists_square_parameter_configuration
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxJ i

private theorem localization_ideal_comparison {S : Type*} [CommRing S] {T₁ T₂ : Type*}
    [CommRing T₁] [CommRing T₂] [Algebra S T₁] [Algebra S T₂] (g₁ d : S)
    [IsLocalization (Submonoid.powers g₁) T₁]
    [IsLocalization (Submonoid.powers (g₁ * d)) T₂] (I J : Ideal S)
    (h : Ideal.map (algebraMap S T₁) I = Ideal.map (algebraMap S T₁) J) :
    Ideal.map (algebraMap S T₂) I = Ideal.map (algebraMap S T₂) J := by
  have hgu : IsUnit (algebraMap S T₂ (g₁ * d)) :=
    IsLocalization.map_units (M := Submonoid.powers (g₁ * d)) T₂
      ⟨g₁ * d, Submonoid.mem_powers _⟩
  rw [map_mul] at hgu
  have h_loc_3003 : IsUnit (algebraMap S T₂ g₁) := isUnit_of_mul_isUnit_left hgu
  have h_mem_1520 : ∀ y : Submonoid.powers g₁, IsUnit (algebraMap S T₂ (y : S)) := by
    rintro ⟨y, m, rfl⟩
    show IsUnit (algebraMap S T₂ (g₁ ^ m))
    rw [map_pow]
    exact h_loc_3003.pow m
  obtain ⟨F, hF⟩ : ∃ F : T₁ →+* T₂, F.comp (algebraMap S T₁) = algebraMap S T₂ :=
    ⟨IsLocalization.lift (M := Submonoid.powers g₁) (S := T₁) h_mem_1520,
      RingHom.ext fun x => IsLocalization.lift_eq h_mem_1520 x⟩
  calc Ideal.map (algebraMap S T₂) I
      = Ideal.map F (Ideal.map (algebraMap S T₁) I) := by rw [Ideal.map_map, hF]
    _ = Ideal.map F (Ideal.map (algebraMap S T₁) J) := by rw [h]
    _ = Ideal.map (algebraMap S T₂) J := by rw [Ideal.map_map, hF]

private theorem formally_etale_polynomial_lift (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (g : S) (T : Type*) [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers g) T]
    (w : ι → S)
    (dif_105 : IsUnit (algebraMap S T
      ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :
    @Algebra.FormallyEtale (MvPolynomial ι k) T _ _
      (RingHom.toAlgebra
        (MvPolynomial.eval₂Hom ((algebraMap S T).comp (algebraMap k S))
          (fun j : ι => algebraMap S T (w j)))) := by
  classical
  let h_loc_24739 : Algebra k T := ((algebraMap S T).comp (algebraMap k S)).toAlgebra
  let h_loc_17687 : Algebra (MvPolynomial ι k) T :=
    ((algebraMap S T).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_loc_7531 : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_6883 : IsScalarTower (MvPolynomial ι k) S T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_13020 : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S T x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_loc_16933 : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers g)
  have h_loc_14961 : Algebra.FormallyEtale (MvPolynomial ι k) T :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S T
  have h_loc_5634 : Algebra.FormallySmooth k T :=
    Algebra.FormallySmooth.comp k (MvPolynomial ι k) T
  have hdet' : IsUnit ((kaehler_differential_basis k ι T).det
      fun i : ι => KaehlerDifferential.D k T (algebraMap S T (w i))) := by
    rw [← differential_det_base_change k ι S T w]
    exact dif_105
  have h := differential_basis_of_unit_det_1 (kaehler_differential_basis k ι T)
    (fun i : ι => algebraMap S T (w i)) hdet'
  exact h

end h_arg_859

section Criterion

theorem finite_ideal_differential_basis (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra.FormallySmooth k A] (n : Type*) [Fintype n]
    (b : Module.Basis n A (KaehlerDifferential k A)) (J : Ideal A) (h_arg_5 : J.FG)
    (h_loc_8806 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (hlo_136 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) :=
  local_ideal_differential_bound k A b J h_arg_5 h_loc_8806 r x hxJ hlo_136

end Criterion

section NormalForm

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  [IsNoetherianRing S] (I q : Ideal S) [q.IsPrime]

theorem smooth_quotient_localization
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = exists_geometric_bound_of_generators k ι S i) ∧
      IsUnit (algebraMap S (Localization.Away g)
        ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))) := by
  classical
  have h_loc_23883 : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization (M := q.primeCompl)
  let h_loc_17414 : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_loc_15160 : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_2023 : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S A x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_loc_7248 : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have h_loc_237 : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  have h_le_6727 : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← h_loc_237]
    exact Ideal.map_mono hIq
  obtain ⟨transform_complex_function, htF⟩ : I.FG := IsNoetherian.noetherian I
  have h_le_2623 : Ideal.span (↑(transform_complex_function.image (algebraMap S A)) : Set A)
      = Ideal.map (algebraMap S A) I := by
    rw [Finset.coe_image, ← htF, Ideal.map_span]
  obtain ⟨h_arg_11572, h_loc_20547, h_loc_21399, h_loc_8391⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑(transform_complex_function.image (algebraMap S A)) : Set A)))
  have h_finite_27 : h_arg_11572.Finite :=
    Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) h_loc_20547
  let _ : Fintype h_arg_11572 := h_finite_27.fintype
  choose pre h_loc_6312 h_loc_18333 using fun v : h_arg_11572 => h_loc_20547 v.2
  have h_loc_15958 : ∀ v : h_arg_11572, ∃ t : S, t ∈ transform_complex_function ∧ algebraMap S A t = pre v := by
    intro v
    have wed_100 := h_loc_6312 v
    rw [Finset.mem_coe, Finset.mem_image] at wed_100
    obtain ⟨t, ht, polynomial_criterion_of_level_bounds⟩ := wed_100
    exact ⟨t, ht, polynomial_criterion_of_level_bounds⟩
  choose mem_valuation_subring_of_monic h_arg_11264 h_arg_11410 using h_loc_15958
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card h_arg_11572) → S,
      ∀ i, s i = mem_valuation_subring_of_monic ((Fintype.equivFin h_arg_11572).symm i) := ⟨_, fun _ => rfl⟩
  have h_mem_2399 : ∀ i, s i ∈ I := by
    intro i
    rw [hs i, ← htF]
    exact Submodule.subset_span (Finset.mem_coe.mpr (h_arg_11264 _))
  have h_loc_24996 : (fun i : Fin (Fintype.card h_arg_11572) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i)))
      = fun i : Fin (Fintype.card h_arg_11572) =>
        (((Fintype.equivFin h_arg_11572).symm i : h_arg_11572) :
          IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) := by
    funext i
    rw [hs i, h_arg_11410]
    exact h_loc_18333 _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card h_arg_11572) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    rw [h_loc_24996]
    exact h_loc_8391.comp _ (Fintype.equivFin h_arg_11572).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card h_arg_11572) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) = h_arg_11572 := by
    rw [h_loc_24996]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin h_arg_11572).symm i).2
    · intro wed_100
      exact ⟨(Fintype.equivFin h_arg_11572) ⟨v, wed_100⟩, by simp⟩
  have hxJ : ∀ i, algebraMap S A (s i) ∈ Ideal.map (algebraMap S A) I := fun i =>
    Ideal.mem_map_of_mem _ (h_mem_2399 i)
  have hgen : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A a) '' (↑(transform_complex_function.image (algebraMap S A)) : Set A)) := by
    intro y hy
    rw [← h_le_2623] at hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
    rw [← hf, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ham : a ∈ IsLocalRing.maximalIdeal A := by
      refine h_le_6727 ?_
      rw [← h_le_2623]
      exact Submodule.subset_span (Finset.mem_coe.mpr ha)
    have heq : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (f a • a)
        = IsLocalRing.residue A (f a) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
      rw [smul_eq_mul, mul_comm,
        KaehlerDifferential.residue_tensor_differential_mul]
      exact ham
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, Finset.mem_coe.mpr ha, rfl⟩)
  have h_mem_274 : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin (Fintype.card h_arg_11572) =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    intro y hy
    rw [hrange, h_loc_21399]
    exact hgen y hy
  have h_loc_15963 : Ideal.map (algebraMap S A) I
      = Ideal.span (Set.range fun i : Fin (Fintype.card h_arg_11572) => algebraMap S A (s i)) :=
    local_ideal_differential_bound k A (kaehler_differential_basis k ι A) (Ideal.map (algebraMap S A) I)
      (IsNoetherian.noetherian _) h_le_6727
      (Fintype.card h_arg_11572) (fun i => algebraMap S A (s i)) hxJ h_mem_274
  obtain ⟨h_arg_12424, h_loc_1268⟩ : ∃ h_arg_12424 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, h_arg_12424 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (kaehler_differential_basis k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (kaehler_differential_basis k ι A),
      fun i => by simp⟩
  obtain ⟨h_loc_10782, B, h_loc_5694, h_subset_119⟩ := exists_basis_extending_independent h_arg_12424 (Fintype.card h_arg_11572)
    (fun i : Fin (Fintype.card h_arg_11572) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) hind
  have h_le_5071 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin (Fintype.card h_arg_11572) ⊕ {j : ι // j ∈ h_loc_10782}) :=
    Module.finrank_eq_card_basis B
  have h_le_1152 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis h_arg_12424
  have h_loc_16641 : Fintype.card {j : ι // j ∈ h_loc_10782} + Fintype.card {j : ι // ¬ (j ∈ h_loc_10782)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ h_loc_10782))
  rw [Fintype.card_sum, Fintype.card_fin] at h_le_5071
  have h_le_1834 : Fintype.card {j : ι // ¬ (j ∈ h_loc_10782)} = Fintype.card h_arg_11572 := by omega
  have e : {j : ι // ¬ (j ∈ h_loc_10782)} ≃ Fin (Fintype.card h_arg_11572) := Fintype.equivFinOfCardEq h_le_1834
  obtain ⟨τ, h_loc_16258, h_loc_17938⟩ : ∃ τ : Fin (Fintype.card h_arg_11572) ⊕ {j : ι // j ∈ h_loc_10782} ≃ ι,
      (∀ l : Fin (Fintype.card h_arg_11572), τ (Sum.inl l) = ((e.symm l : ι))) ∧
      (∀ j : {j : ι // j ∈ h_loc_10782}, τ (Sum.inr j) = (j : ι)) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl {j : ι // j ∈ h_loc_10782})).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun j : ι => j ∈ h_loc_10782))),
      fun l => rfl, fun j => rfl⟩
  obtain ⟨w, h_le_8654, hwn⟩ : ∃ w : ι → S, (∀ j, j ∈ h_loc_10782 → w j = exists_geometric_bound_of_generators k ι S j) ∧
      (∀ x : {j : ι // ¬ (j ∈ h_loc_10782)}, w (x : ι) = s (e x)) := by
    refine ⟨fun j => if hj : j ∈ h_loc_10782 then exists_geometric_bound_of_generators k ι S j else s (e ⟨j, hj⟩),
      fun j hj => ?_, fun x => ?_⟩
    · exact dif_pos hj
    · exact dif_neg x.2
  have h_lt_646 : ∀ x : Fin (Fintype.card h_arg_11572) ⊕ {j : ι // j ∈ h_loc_10782},
      B x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (w (τ x))) := by
    rintro (l | j)
    · rw [h_loc_5694 l, h_loc_16258 l, hwn (e.symm l), Equiv.apply_symm_apply]
    · rw [h_subset_119 j, h_loc_17938 j, h_le_8654 (j : ι) j.2, h_loc_1268 (j : ι), kaehler_basis_eq_differential,
        algebra_map_coordinate]
  have h_loc_6258 : ∀ i : ι, (B.reindex τ) i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (w i)) := by
    intro i
    rw [Module.Basis.reindex_apply, h_lt_646 (τ.symm i), Equiv.apply_symm_apply]
  have h_loc_6136 := residue_basis_lift (kaehler_differential_basis k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) h_loc_6258
  have h_loc_3858 : algebraMap S A ((kaehler_differential_basis k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (kaehler_differential_basis k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    differential_det_base_change k ι S A w
  have h_loc_97 : ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) ∉ q := by
    intro hgq
    apply h_loc_6136
    rw [← h_loc_3858, IsLocalRing.residue_eq_zero_iff, ← h_loc_237]
    exact Ideal.mem_map_of_mem _ hgq
  have h_loc_8542 : Ideal.map (algebraMap S A) (Ideal.span (w '' (↑(h_loc_10782ᶜ) : Set ι)))
      = Ideal.map (algebraMap S A) I := by
    rw [Ideal.map_span, h_loc_15963]
    congr 1
    ext v
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : ¬ (j ∈ h_loc_10782) := Finset.mem_compl.mp (Finset.mem_coe.mp hj)
      have h_loc_4901 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
      exact ⟨e ⟨j, hj'⟩, by rw [h_loc_4901]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨w ((e.symm i : ι)), ⟨(e.symm i : ι), ?_, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (e.symm i).2)
      · have h_loc_4901 : w ((e.symm i : ι)) = s (e (e.symm i)) := hwn (e.symm i)
        rw [h_loc_4901, Equiv.apply_symm_apply]
  obtain ⟨g₁, h_arg_3335, h_arg_9142⟩ := ideal_eq_of_localization_eq q A
    (Ideal.span (w '' (↑(h_loc_10782ᶜ) : Set ι))) I
    (Submodule.fg_span (Set.Finite.image w (Finset.finite_toSet _)))
    (IsNoetherian.noetherian I) h_loc_8542
  refine ⟨g₁ * ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)), w,
    h_loc_10782ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› hmem with h1 | h2
    · exact h_arg_3335 h1
    · exact h_loc_97 h2
  · intro j hj
    have hj' : ¬ (j ∈ h_loc_10782) := Finset.mem_compl.mp hj
    have h_loc_4901 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
    rw [h_loc_4901]
    exact h_mem_2399 _
  · exact localization_ideal_comparison g₁
      ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) _ _ h_arg_9142
  · intro j hj
    have hj' : j ∈ h_loc_10782 := by
      by_contra hc
      exact hj (Finset.mem_compl.mpr hc)
    exact ⟨j, h_le_8654 j hj'⟩
  · have hu : IsUnit (algebraMap S
        (Localization.Away (g₁ *
          ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))))
        (g₁ * ((kaehler_differential_basis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :=
      IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

theorem formally_smooth_at_prime
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = exists_geometric_bound_of_generators k ι S i) ∧
      @Algebra.FormallyEtale (MvPolynomial ι k) (Localization.Away g) _ _
        (RingHom.toAlgebra
          (MvPolynomial.eval₂Hom
            ((algebraMap S (Localization.Away g)).comp (algebraMap k S))
            (fun j : ι => algebraMap S (Localization.Away g) (w j)))) := by
  classical
  obtain ⟨g, w, T, hgq, hwI, is_unit_of_matrix_base_change, h_loc_18213, dif_105⟩ :=
    smooth_quotient_localization k ι S I q A hIq
  exact ⟨g, w, T, hgq, hwI, is_unit_of_matrix_base_change, h_loc_18213,
    formally_etale_polynomial_lift k ι S g (Localization.Away g) w dif_105⟩

end NormalForm

end PolynomialGeometry
end SchemeGeometry_7
