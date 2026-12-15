import Mathlib
import P.AffineRelationSystem_M94191

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix MvPolynomial
open integral_matrix_polynomial_bound (ValuativeRankOneBounds)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : ValuativeRankOneBounds} {n N : ℕ}

theorem map_ad_comp_ring_hom (P : BoundedMatrixComparison A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : complex_coordinate_condition s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [BoundedMatrixComparison.ad, matrix_relation_combine, Matrix.sum_apply, map_sum]

theorem map_ad_6 (L : IntegralLieBracket N) (ψ : B →+* B') (x : complex_coordinate_condition N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem map_parabolic_conjugation (ψ : B →+* B') : (parabolic_conjugation_integrality s B).map ψ = parabolic_conjugation_integrality s B' := by
  ext i j; by_cases h : i = j <;> simp [parabolic_conjugation_integrality, diagonal_apply, h]

theorem ad_mul_vec_eq_sum_columns (L : IntegralLieBracket N) (g : transform_compatible N B) (x : complex_coordinate_condition N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem adjoint_single_basis_vector (P : BoundedMatrixComparison A s.N n) (φ : A →+* B) (i : Fin s.N) : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
  simp [BoundedMatrixComparison.ad, matrix_relation_combine, Pi.single_apply]

theorem integral_extension_of_commutation {P : BoundedMatrixComparison A s.N n} {φ : A →+* B} {g : transform_compatible s.N B} (hu : IsUnit g)
    (hb : ∀ i, g * (P.c i).map φ = ad s.L B (fun a => g a i) * g) (hd : g * P.ad φ (φ ∘ P.h) = parabolic_conjugation_integrality s B * g) :
    rational_matrix_algebra_extension_condition P φ g := by
  refine ⟨hu, fun x => ?_, hd⟩
  calc g * P.ad φ x = ∑ i, x i • (g * (P.c i).map φ) := by
        simp [BoundedMatrixComparison.ad, matrix_relation_combine, Matrix.mul_sum, Matrix.mul_smul]
    _ = ∑ i, x i • (ad s.L B (fun a => g a i) * g) := by simp only [hb]
    _ = ad s.L B (g *ᵥ x) * g := by rw [ad_mul_vec_eq_sum_columns, Finset.sum_mul]; simp [Matrix.smul_mul]

theorem mul_structure_matrix_eq_ad_mul {P : BoundedMatrixComparison A s.N n} {φ : A →+* B} {g : transform_compatible s.N B} (h : rational_matrix_algebra_extension_condition P φ g) (i : Fin s.N) :
    g * (P.c i).map φ = ad s.L B (fun a => g a i) * g := by
  have e := h.2.1 (Pi.single i 1)
  rw [adjoint_single_basis_vector] at e
  have h2 : g *ᵥ Pi.single i 1 = fun a => g a i := by funext a; simp [mulVec_single]
  rwa [h2] at e

variable (A N) in
abbrev mv_polynomial_data := MvPolynomial (Fin N × Fin N) A

variable (A N) in
def universal_polynomial_matrix : transform_compatible N (mv_polynomial_data A N) := Matrix.of fun i j => X (i, j)

variable (P : BoundedMatrixComparison A s.N n)

def polynomial_data_ideal : Ideal (mv_polynomial_data A s.N) := Ideal.span
  ({r | ∃ i a b, r = (universal_polynomial_matrix A s.N * (P.c i).map (algebraMap A (mv_polynomial_data A s.N)) -
      ad s.L (mv_polynomial_data A s.N) (fun a => universal_polynomial_matrix A s.N a i) * universal_polynomial_matrix A s.N) a b} ∪
    {r | ∃ a b, r = (universal_polynomial_matrix A s.N * P.ad (algebraMap A (mv_polynomial_data A s.N)) (algebraMap A _ ∘ P.h) - parabolic_conjugation_integrality s (mv_polynomial_data A s.N) * universal_polynomial_matrix A s.N) a b})

abbrev polynomial_coordinates_3 (w : mv_polynomial_data A s.N) := Localization.Away (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * w))

def polynomial_quotient_map (w : mv_polynomial_data A s.N) : mv_polynomial_data A s.N →+* polynomial_coordinates_3 P w :=
  (algebraMap (mv_polynomial_data A s.N ⧸ polynomial_data_ideal P) (polynomial_coordinates_3 P w)).comp (Ideal.Quotient.mk (polynomial_data_ideal P))

def polynomial_coordinate_map (w : mv_polynomial_data A s.N) : A →+* polynomial_coordinates_3 P w := (polynomial_quotient_map P w).comp (algebraMap A (mv_polynomial_data A s.N))

def coordinate_transform_1 (w : mv_polynomial_data A s.N) : transform_compatible s.N (polynomial_coordinates_3 P w) := (universal_polynomial_matrix A s.N).map (polynomial_quotient_map P w)

theorem mapped_universal_matrix_commutes (f : mv_polynomial_data A s.N →+* B) (i : Fin s.N) :
    (universal_polynomial_matrix A s.N * (P.c i).map (algebraMap A (mv_polynomial_data A s.N)) - ad s.L (mv_polynomial_data A s.N) (fun a => universal_polynomial_matrix A s.N a i) * universal_polynomial_matrix A s.N).map f =
      (universal_polynomial_matrix A s.N).map f * (P.c i).map (f.comp (algebraMap A (mv_polynomial_data A s.N))) -
        ad s.L B (fun a => (universal_polynomial_matrix A s.N).map f a i) * (universal_polynomial_matrix A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, map_ad_6, Matrix.map_map]
  rfl

theorem universal_matrix_intertwines_ad (f : mv_polynomial_data A s.N →+* B) :
    (universal_polynomial_matrix A s.N * P.ad (algebraMap A (mv_polynomial_data A s.N)) (algebraMap A _ ∘ P.h) - parabolic_conjugation_integrality s (mv_polynomial_data A s.N) * universal_polynomial_matrix A s.N).map f =
      (universal_polynomial_matrix A s.N).map f * P.ad (f.comp (algebraMap A (mv_polynomial_data A s.N))) (f.comp (algebraMap A (mv_polynomial_data A s.N)) ∘ P.h) -
        parabolic_conjugation_integrality s B * (universal_polynomial_matrix A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, map_ad_comp_ring_hom, map_parabolic_conjugation]
  rfl

theorem relation_ideal_le_kernel (f : mv_polynomial_data A s.N →+* B) (hf : rational_matrix_algebra_extension_condition P (f.comp (algebraMap A (mv_polynomial_data A s.N))) ((universal_polynomial_matrix A s.N).map f)) :
    polynomial_data_ideal P ≤ RingHom.ker f := by
  rw [polynomial_data_ideal, Ideal.span_le]
  rintro r (⟨i, a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · have hz := mapped_universal_matrix_commutes P f i
    rw [mul_structure_matrix_eq_ad_mul hf i, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e
  · have hz := universal_matrix_intertwines_ad P f
    rw [hf.2.2, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e

theorem polynomial_integral_extension (w : mv_polynomial_data A s.N) : rational_matrix_algebra_extension_condition P (polynomial_coordinate_map P w) (coordinate_transform_1 P w) := by
  have hq : ∀ r ∈ polynomial_data_ideal P, polynomial_quotient_map P w r = 0 := fun r hr => by
    simp only [polynomial_quotient_map, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hunit : IsUnit (polynomial_quotient_map P w ((universal_polynomial_matrix A s.N).det * w)) :=
    IsLocalization.Away.algebraMap_isUnit (S := polynomial_coordinates_3 P w) (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * w))
  refine integral_extension_of_commutation ?_ (fun i => ?_) ?_
  · rw [isUnit_iff_isUnit_det, coordinate_transform_1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [map_mul (polynomial_quotient_map P w)] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  · have e := mapped_universal_matrix_commutes P (polynomial_quotient_map P w) i
    have z : (universal_polynomial_matrix A s.N * (P.c i).map (algebraMap A (mv_polynomial_data A s.N)) - ad s.L (mv_polynomial_data A s.N) (fun a => universal_polynomial_matrix A s.N a i) * universal_polynomial_matrix A s.N).map
        (polynomial_quotient_map P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm
  · have e := universal_matrix_intertwines_ad P (polynomial_quotient_map P w)
    have z : (universal_polynomial_matrix A s.N * P.ad (algebraMap A (mv_polynomial_data A s.N)) (algebraMap A _ ∘ P.h) - parabolic_conjugation_integrality s (mv_polynomial_data A s.N) * universal_polynomial_matrix A s.N).map
        (polynomial_quotient_map P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inr ⟨a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm

theorem coordinate_hom_ext (w : mv_polynomial_data A s.N) (y₁ y₂ : polynomial_coordinates_3 P w →+* B) (h : y₁.comp (polynomial_quotient_map P w) = y₂.comp (polynomial_quotient_map P w)) : y₁ = y₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * w))) ?_
  refine Ideal.Quotient.ringHom_ext ?_
  simpa only [polynomial_quotient_map, RingHom.comp_assoc] using h

theorem hom_eq_of_polynomial_matrix_eq (w : mv_polynomial_data A s.N) (y₁ y₂ : polynomial_coordinates_3 P w →+* B) (h1 : y₁.comp (polynomial_coordinate_map P w) = y₂.comp (polynomial_coordinate_map P w))
    (h2 : (coordinate_transform_1 P w).map y₁ = (coordinate_transform_1 P w).map y₂) : y₁ = y₂ := by
  refine coordinate_hom_ext P w y₁ y₂ (MvPolynomial.ringHom_ext (fun a => ?_) (fun weighted_polynomial_degree => ?_))
  · have := congrArg (fun f : A →+* B => f a) h1
    simpa [polynomial_coordinate_map, MvPolynomial.algebraMap_eq] using this
  · have := congrFun (congrFun h2 weighted_polynomial_degree.1) weighted_polynomial_degree.2
    simpa [coordinate_transform_1, universal_polynomial_matrix] using this

theorem exists_unique_coordinate_ring_hom (w : mv_polynomial_data A s.N) (φ : A →+* B) (g : transform_compatible s.N B) (hg : rational_matrix_algebra_extension_condition P φ g)
    (hw : IsUnit (MvPolynomial.eval₂Hom φ (fun weighted_polynomial_degree : Fin s.N × Fin s.N => g weighted_polynomial_degree.1 weighted_polynomial_degree.2) w)) :
    ∃! y : polynomial_coordinates_3 P w →+* B, y.comp (polynomial_coordinate_map P w) = φ ∧ (coordinate_transform_1 P w).map y = g := by
  set ev := MvPolynomial.eval₂Hom φ (fun weighted_polynomial_degree : Fin s.N × Fin s.N => g weighted_polynomial_degree.1 weighted_polynomial_degree.2) with exi_115
  have h_mem_2534 : (universal_polynomial_matrix A s.N).map ev = g := by ext i j; simp [universal_polynomial_matrix, ev]
  have h_loc_10077 : ev.comp (algebraMap A (mv_polynomial_data A s.N)) = φ := by ext a; simp [ev, MvPolynomial.algebraMap_eq]
  have hgi : rational_matrix_algebra_extension_condition P (ev.comp (algebraMap A (mv_polynomial_data A s.N))) ((universal_polynomial_matrix A s.N).map ev) := by rw [h_mem_2534, h_loc_10077]; exact hg
  have exists_det_difference_representation := relation_ideal_le_kernel P ev hgi
  set eval_sum_eq_zero_map := Ideal.Quotient.lift (polynomial_data_ideal P) ev (fun a ha => (RingHom.mem_ker).1 (exists_det_difference_representation ha)) with h_loc_15145
  have hu : IsUnit (eval_sum_eq_zero_map (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * w))) := by
    rw [h_loc_15145, Ideal.Quotient.lift_mk, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, h_mem_2534]
    exact ((isUnit_iff_isUnit_det _).mp hg.1).mul hw
  set y := IsLocalization.Away.lift (S := polynomial_coordinates_3 P w) (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * w)) hu with hy
  have polynomial_descent_of_dehomogenization : y.comp (polynomial_quotient_map P w) = ev := by
    ext r
    · simp [y, polynomial_quotient_map, eval_sum_eq_zero_map, IsLocalization.Away.lift, IsLocalization.lift_eq]
    · simp [y, polynomial_quotient_map, eval_sum_eq_zero_map, IsLocalization.Away.lift, IsLocalization.lift_eq]
  refine ⟨y, ⟨?_, ?_⟩, fun y' ⟨h1, h2⟩ => hom_eq_of_polynomial_matrix_eq P w y' y ?_ ?_⟩
  · rw [polynomial_coordinate_map, ← RingHom.comp_assoc, polynomial_descent_of_dehomogenization, h_loc_10077]
  · rw [coordinate_transform_1, Matrix.map_map, ← RingHom.coe_comp, polynomial_descent_of_dehomogenization, h_mem_2534]
  · rw [h1, polynomial_coordinate_map, ← RingHom.comp_assoc, polynomial_descent_of_dehomogenization, h_loc_10077]
  · rw [h2, coordinate_transform_1, Matrix.map_map, ← RingHom.coe_comp, polynomial_descent_of_dehomogenization, h_mem_2534]

theorem integral_extension_condition_map {φ : A →+* B} {g : transform_compatible s.N B} (h : rational_matrix_algebra_extension_condition P φ g) (ψ : B →+* B') :
    rational_matrix_algebra_extension_condition P (ψ.comp φ) (g.map ψ) := by
  refine integral_extension_of_commutation (h.1.map (RingHom.mapMatrix ψ)) (fun i => ?_) ?_
  · have e := congrArg (fun M => M.map ψ) (mul_structure_matrix_eq_ad_mul h i)
    simp only [Matrix.map_mul, map_ad_6, Matrix.map_map] at e
    exact e
  · have e := congrArg (fun M => M.map ψ) h.2.2
    simp only [Matrix.map_mul, map_ad_comp_ring_hom, map_parabolic_conjugation] at e
    simpa [Function.comp_def] using e

theorem coordinate_hom_apply (w : mv_polynomial_data A s.N) (y : polynomial_coordinates_3 P w →+* B) (r : mv_polynomial_data A s.N) :
    MvPolynomial.eval₂Hom (y.comp (polynomial_coordinate_map P w)) (fun weighted_polynomial_degree : Fin s.N × Fin s.N => (coordinate_transform_1 P w).map y weighted_polynomial_degree.1 weighted_polynomial_degree.2) r =
      y (polynomial_quotient_map P w r) := by
  have : MvPolynomial.eval₂Hom (y.comp (polynomial_coordinate_map P w)) (fun weighted_polynomial_degree : Fin s.N × Fin s.N => (coordinate_transform_1 P w).map y weighted_polynomial_degree.1 weighted_polynomial_degree.2) =
      y.comp (polynomial_quotient_map P w) := MvPolynomial.ringHom_ext (fun a => by simp [polynomial_coordinate_map, MvPolynomial.algebraMap_eq])
    (fun weighted_polynomial_degree => by simp [coordinate_transform_1, universal_polynomial_matrix])
  exact congrArg (fun f : mv_polynomial_data A s.N →+* B => f r) this

theorem is_unit_of_square_zero_quotient (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) (h : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  obtain ⟨c', hc'⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hj : b * c - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hc', map_one]
  have h_loc_15441 : (b * c - 1) * (b * c - 1) = 0 := by
    have : (b * c - 1) * (b * c - 1) ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hj hj
    rwa [hI, Ideal.mem_bot] at this
  have h1 : b * (c * (1 - (b * c - 1))) = 1 := by linear_combination -h_loc_15441
  exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩

theorem coordinate_map_formally_smooth (hW : affine_relation_analytic_derivative_condition) (P : BoundedMatrixComparison A s.N s.m) (h_loc_2816 : P.AffineRelationSystem) (w : mv_polynomial_data A s.N) (h2 : IsUnit (2 : polynomial_coordinates_3 P w))
    (hk : IsUnit (scaled_mul_mem_filtration s.L (polynomial_coordinates_3 P w)).det) : (polynomial_coordinate_map P w).FormallySmooth := by
  letI := (polynomial_coordinate_map P w).toAlgebra
  show Algebra.FormallySmooth A (polynomial_coordinates_3 P w)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have h_loc_22119 : (f : polynomial_coordinates_3 P w →+* B ⧸ I).comp (polynomial_coordinate_map P w) = (Ideal.Quotient.mk I).comp (algebraMap A B) := by
    ext a
    have := f.commutes a
    simp only [RingHom.algebraMap_toAlgebra] at this
    simp [this, Ideal.Quotient.algebraMap_eq]
  set gb := (coordinate_transform_1 P w).map (f : polynomial_coordinates_3 P w →+* B ⧸ I) with hgb
  have h_loc_6855 : rational_matrix_algebra_extension_condition P ((Ideal.Quotient.mk I).comp (algebraMap A B)) gb := by
    rw [← h_loc_22119]; exact integral_extension_condition_map P (polynomial_integral_extension P w) _
  set g : transform_compatible s.N B := fun i j => (Ideal.Quotient.mk_surjective (gb i j)).choose with hg
  have h_loc_11062 : g.map (Ideal.Quotient.mk I) = gb := by
    ext i j; exact (Ideal.Quotient.mk_surjective (gb i j)).choose_spec
  have h_loc_23147 : PeriodIsogenyData s B := by
    constructor
    · refine is_unit_of_square_zero_quotient I hI _ ?_
      have := h2.map (f : polynomial_coordinates_3 P w →+* B ⧸ I)
      have e : (f : polynomial_coordinates_3 P w →+* B ⧸ I) 2 = Ideal.Quotient.mk I 2 := by rw [map_ofNat, map_ofNat]
      rwa [e] at this
    · refine is_unit_of_square_zero_quotient I hI _ ?_
      have := hk.map (f : polynomial_coordinates_3 P w →+* B ⧸ I)
      rw [RingHom.map_det] at this ⊢
      have e1 : (RingHom.mapMatrix (f : polynomial_coordinates_3 P w →+* B ⧸ I)) (scaled_mul_mem_filtration s.L (polynomial_coordinates_3 P w)) = scaled_mul_mem_filtration s.L (B ⧸ I) := by
        ext i j; simp [scaled_mul_mem_filtration]
      have e2 : (RingHom.mapMatrix (Ideal.Quotient.mk I)) (scaled_mul_mem_filtration s.L B) = scaled_mul_mem_filtration s.L (B ⧸ I) := by
        ext i j; simp [scaled_mul_mem_filtration]
      rwa [e1, ← e2] at this
  have h_loc_18809 : I * I = ⊥ := by rw [← pow_two]; exact hI
  obtain ⟨g', h_arg_4858, h_arg_2893⟩ := hW s A B P (algebraMap A B) h_loc_2816 h_loc_23147 I g h_loc_18809 (by rw [h_loc_11062]; exact h_loc_6855)
  have h_loc_19298 : g'.map (Ideal.Quotient.mk I) = gb := by
    rw [← h_loc_11062]; ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (h_arg_2893 i j)
  have hw : IsUnit (MvPolynomial.eval₂Hom (algebraMap A B) (fun weighted_polynomial_degree : Fin s.N × Fin s.N => g' weighted_polynomial_degree.1 weighted_polynomial_degree.2) w) := by
    refine is_unit_of_square_zero_quotient I hI _ ?_
    have e : Ideal.Quotient.mk I (MvPolynomial.eval₂Hom (algebraMap A B) (fun weighted_polynomial_degree : Fin s.N × Fin s.N => g' weighted_polynomial_degree.1 weighted_polynomial_degree.2) w) =
        (f : polynomial_coordinates_3 P w →+* B ⧸ I) (polynomial_quotient_map P w w) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, ← coordinate_hom_apply P w (f : polynomial_coordinates_3 P w →+* B ⧸ I) w,
        MvPolynomial.coe_eval₂Hom, h_loc_22119]
      congr 1
      funext weighted_polynomial_degree
      simp only [Function.comp_apply]
      rw [← hgb, ← h_loc_19298, Matrix.map_apply]
    rw [e]
    refine IsUnit.map _ ?_
    have hu := IsLocalization.Away.algebraMap_isUnit (S := polynomial_coordinates_3 P w)
      (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * w))
    have : polynomial_quotient_map P w ((universal_polynomial_matrix A s.N).det * w) = polynomial_quotient_map P w (universal_polynomial_matrix A s.N).det * polynomial_quotient_map P w w := map_mul _ _ _
    exact isUnit_of_mul_isUnit_right (this ▸ hu)
  obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := exists_unique_coordinate_ring_hom P w (algebraMap A B) g' h_arg_4858 hw
  have hcomm : ∀ a, y (algebraMap A (polynomial_coordinates_3 P w) a) = algebraMap A B a := fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun h : A →+* B => h a) hy1
  let y' : polynomial_coordinates_3 P w →ₐ[A] B := { toRingHom := y, commutes' := hcomm }
  refine ⟨y', ?_⟩
  apply AlgHom.coe_ringHom_injective
  refine hom_eq_of_polynomial_matrix_eq P w _ _ ?_ ?_
  · rw [h_loc_22119]; ext a
    have := congrArg (fun h : A →+* B => h a) hy1
    simp only [RingHom.comp_apply] at this
    show Ideal.Quotient.mk I (y (polynomial_coordinate_map P w a)) = Ideal.Quotient.mk I (algebraMap A B a)
    rw [this]
  · rw [← hgb, ← h_loc_19298, ← hy2, Matrix.map_map]
    rfl

theorem relation_ideal_finitely_generated : (polynomial_data_ideal P).FG := by
  refine Submodule.fg_span (Set.Finite.union ?_ ?_)
  · have : {r | ∃ i a b, r = (universal_polynomial_matrix A s.N * (P.c i).map (algebraMap A (mv_polynomial_data A s.N)) -
        ad s.L (mv_polynomial_data A s.N) (fun a => universal_polynomial_matrix A s.N a i) * universal_polynomial_matrix A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N × Fin s.N => (universal_polynomial_matrix A s.N * (P.c t.1).map (algebraMap A (mv_polynomial_data A s.N)) -
          ad s.L (mv_polynomial_data A s.N) (fun a => universal_polynomial_matrix A s.N a t.1) * universal_polynomial_matrix A s.N) t.2.1 t.2.2) := by
      ext r; constructor
      · rintro ⟨i, a, b, rfl⟩; exact ⟨(i, a, b), rfl⟩
      · rintro ⟨⟨i, a, b⟩, rfl⟩; exact ⟨i, a, b, rfl⟩
    rw [this]; exact Set.finite_range _
  · have : {r | ∃ a b, r = (universal_polynomial_matrix A s.N * P.ad (algebraMap A (mv_polynomial_data A s.N)) (algebraMap A (mv_polynomial_data A s.N) ∘ P.h) -
        parabolic_conjugation_integrality s (mv_polynomial_data A s.N) * universal_polynomial_matrix A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N => (universal_polynomial_matrix A s.N * P.ad (algebraMap A (mv_polynomial_data A s.N))
          (algebraMap A (mv_polynomial_data A s.N) ∘ P.h) - parabolic_conjugation_integrality s (mv_polynomial_data A s.N) * universal_polynomial_matrix A s.N) t.1 t.2) := by
      ext r; constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    rw [this]; exact Set.finite_range _

theorem coordinate_map_finite_presentation (w : mv_polynomial_data A s.N) : (polynomial_coordinate_map P w).FinitePresentation := by
  refine RingHom.FinitePresentation.comp ?_ (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine RingHom.FinitePresentation.comp ?_
    (RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact relation_ideal_finitely_generated P))
  exact RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * w)))

theorem smooth_of_scaled_parameter (hW : affine_relation_analytic_derivative_condition) (P : BoundedMatrixComparison A s.N s.m) (h_loc_2816 : P.AffineRelationSystem) (u : mv_polynomial_data A s.N) (N₀ : ℕ)
    (hN : (scaled_mul_mem_filtration s.L ℤ).det ∣ (N₀ : ℤ)) (h2 : 2 ∣ N₀) : (polynomial_coordinate_map P (C (N₀ : A) * u)).Smooth := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := polynomial_coordinates_3 P (C (N₀ : A) * u))
    (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * (C (N₀ : A) * u)))
  have e : algebraMap _ (polynomial_coordinates_3 P (C (N₀ : A) * u)) (Ideal.Quotient.mk (polynomial_data_ideal P) ((universal_polynomial_matrix A s.N).det * (C (N₀ : A) * u)))
      = polynomial_quotient_map P _ (universal_polynomial_matrix A s.N).det * ((N₀ : polynomial_coordinates_3 P (C (N₀ : A) * u)) * polynomial_quotient_map P _ u) := by
    rw [← RingHom.comp_apply, ← polynomial_quotient_map, map_mul (polynomial_quotient_map P _), map_mul (polynomial_quotient_map P _),
      map_natCast (C : A →+* mv_polynomial_data A s.N) N₀, map_natCast (polynomial_quotient_map P _) N₀]
  rw [e] at hu
  have hN' : IsUnit (N₀ : polynomial_coordinates_3 P (C (N₀ : A) * u)) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu)
  rw [RingHom.smooth_def]
  refine ⟨coordinate_map_formally_smooth hW P h_loc_2816 _ ?_ ?_, coordinate_map_finite_presentation P _⟩
  · refine isUnit_of_dvd_unit ?_ hN'
    have := Nat.cast_dvd_cast (α := polynomial_coordinates_3 P (C (N₀ : A) * u)) h2
    simpa using this
  · have prime_bound_of_valuation_reduction : scaled_mul_mem_filtration s.L (polynomial_coordinates_3 P (C (N₀ : A) * u)) = (Int.castRingHom _).mapMatrix (scaled_mul_mem_filtration s.L ℤ) := by
      ext i j; simp [scaled_mul_mem_filtration]
    rw [prime_bound_of_valuation_reduction, ← RingHom.map_det]
    refine isUnit_of_dvd_unit ?_ hN'
    have := map_dvd (Int.castRingHom (polynomial_coordinates_3 P (C (N₀ : A) * u))) hN
    simpa using this

end

theorem eq_zero_of_all_complex_images_zero {R : Type} [CommRing R] [IsReduced R] [hft : Algebra.FiniteType ℤ R]
    (htf : ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0) (r : R) (h : ∀ y : R →+* ℂ, y r = 0) : r = 0 := by
  classical
  by_contra hr
  let M : Submonoid R := Submonoid.powers r ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom R)
  have h0 : (0 : R) ∉ M := by
    intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := Submonoid.mem_sup.mp hm
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨n, hn, rfl⟩ := hb
    have e : ((n : ℤ) : R) * r ^ k = 0 := by rw [mul_comm]; simpa using hab
    exact hr (IsNilpotent.eq_zero ⟨k, htf n _ (nonZeroDivisors.ne_zero hn) e⟩)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap R T 0 = algebraMap R T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : R →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap R T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap R T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : R) : R) ∈ M := fun n hn =>
    Submonoid.mem_sup_right ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra form_nonneg_of_mem
    have hu := hunit _ (hint n (by exact_mod_cast form_nonneg_of_mem))
    have : y₀ ((n : ℤ) : R) = 0 := by simpa using hn
    exact hu.ne_zero this
  have hr' : IsUnit (y₀ r) := hunit r (Submonoid.mem_sup_left (Submonoid.mem_powers r))
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨insert (y₀ r)⁻¹ (s.image y₀), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(insert (y₀ r)⁻¹ (s.image y₀)) : Set (T ⧸ m))
    have hR : ∀ a : R, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    have hinv : (y₀ r)⁻¹ ∈ S := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨b, hb, c, hc, rfl⟩ := Submonoid.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := hb
    obtain ⟨n, hn, rfl⟩ := hc
    have form_nonneg_of_mem : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have h_loc_7254 : y₀ ((n : ℤ) : R) = ((n : ℚ) : T ⧸ m) := by simp
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) =
        y₀ a * ((y₀ r)⁻¹) ^ k * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      have hu2 : y₀ (r ^ k * Int.castRingHom R n) ≠ 0 := (hunit _ hx).ne_zero
      have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) *
          y₀ (r ^ k * Int.castRingHom R n) = y₀ a := by
        show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap R T _) = Ideal.Quotient.mk m (algebraMap R T a)
        rw [← map_mul]
        congr 1
        exact IsLocalization.mk'_spec T a ⟨_, hx⟩
      have hyr : y₀ r ≠ 0 := hr'.ne_zero
      have hlo_169 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
        have := (hunit _ (hint n form_nonneg_of_mem)).ne_zero
        simpa using this
      rw [← key]
      simp only [map_mul, map_pow, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast]
      field_simp
      rw [map_intCast, one_div, inv_pow]
      field_simp
    rw [e]
    exact S.mul_mem (S.mul_mem (hR a) (S.pow_mem hinv k)) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have := h ((ι : T ⧸ m →+* ℂ).comp y₀)
  rw [RingHom.comp_apply] at this
  exact (hr'.map (ι : T ⧸ m →+* ℂ)).ne_zero this

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : ValuativeRankOneBounds} {n N : ℕ}

def mv_polynomial_substitution_endomorphism (g : transform_compatible N B) : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B :=
  eval₂Hom (C : B →+* MvPolynomial (Fin N) B) (g.map C *ᵥ X)

theorem polynomial_action_comp_1 (a b : transform_compatible N B) (F : MvPolynomial (Fin N) B) :
    mv_polynomial_substitution_endomorphism b (mv_polynomial_substitution_endomorphism a F) = mv_polynomial_substitution_endomorphism (a * b) F := by
  have : (mv_polynomial_substitution_endomorphism b).comp (mv_polynomial_substitution_endomorphism a) = mv_polynomial_substitution_endomorphism (a * b) := by
    unfold mv_polynomial_substitution_endomorphism
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact congrArg (fun f : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B => f F) this

theorem polynomial_action_one_1 (F : MvPolynomial (Fin N) B) : mv_polynomial_substitution_endomorphism (1 : transform_compatible N B) F = F := by
  unfold mv_polynomial_substitution_endomorphism
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  have : eval₂Hom (C : B →+* MvPolynomial (Fin N) B) X = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  rw [this]; rfl

theorem map_integer_polynomial_substitution (g : transform_compatible N B) (Q : MvPolynomial (Fin N) ℤ) :
    exists_subst_hom_preserving_constant (Int.castRingHom B) g Q = mv_polynomial_substitution_endomorphism g (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold exists_subst_hom_preserving_constant mv_polynomial_substitution_endomorphism
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem map_substitution (g : transform_compatible N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (exists_subst_hom_preserving_constant (Int.castRingHom B) g Q) = exists_subst_hom_preserving_constant (Int.castRingHom B') (g.map ψ) Q := by
  unfold exists_subst_hom_preserving_constant
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem map_polynomial_matrix_action (g : transform_compatible N B) (F : MvPolynomial (Fin N) B) (ψ : B →+* B') :
    MvPolynomial.map ψ (mv_polynomial_substitution_endomorphism g F) = mv_polynomial_substitution_endomorphism (g.map ψ) (MvPolynomial.map ψ F) := by
  unfold mv_polynomial_substitution_endomorphism
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    MvPolynomial.map_comp_C]
  congr 1
  funext i; simp [mulVec, dotProduct, map_sum]

theorem map_matrix_inv_of_is_unit (g : transform_compatible N B) (hg : IsUnit g) (ψ : B →+* B') : (g⁻¹).map ψ = (g.map ψ)⁻¹ := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero ψ) (map_one ψ)]

variable (P : BoundedMatrixComparison A s.N n)

def transform_integer_polynomial (φ : A →+* B) (g : transform_compatible s.N B) (Q : MvPolynomial (Fin s.N) ℤ) : MvPolynomial (Fin s.N) B :=
  mv_polynomial_substitution_endomorphism g⁻¹ (MvPolynomial.map φ (P.τ Q)) - MvPolynomial.map (Int.castRingHom B) Q

theorem map_transform_integer_polynomial (φ : A →+* B) (g : transform_compatible s.N B) (hg : IsUnit g) (Q) (ψ : B →+* B') :
    MvPolynomial.map ψ (transform_integer_polynomial P φ g Q) = transform_integer_polynomial P (ψ.comp φ) (g.map ψ) Q := by
  rw [transform_integer_polynomial, transform_integer_polynomial, map_sub, map_polynomial_matrix_action, map_matrix_inv_of_is_unit g hg, MvPolynomial.map_map, MvPolynomial.map_map,
    show ψ.comp (Int.castRingHom B) = Int.castRingHom B' from RingHom.ext_int _ _]

theorem map_specialization {φ : A →+* B} {g : transform_compatible s.N B} (hg : IsUnit g) {Q : MvPolynomial (Fin s.N) ℤ} :
    transform_integer_polynomial P φ g Q = 0 ↔ exists_subst_hom_preserving_constant (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q) := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  rw [transform_integer_polynomial, sub_eq_zero, map_integer_polynomial_substitution]
  constructor
  · intro h
    rw [← h, polynomial_action_comp_1, nonsing_inv_mul _ hd, polynomial_action_one_1]
  · intro h
    rw [← h, polynomial_action_comp_1, mul_nonsing_inv _ hd, polynomial_action_one_1]

theorem quotient_intertwines_adjoint {φ : A →+* B} {g g' : transform_compatible s.N B} (hg : rational_matrix_algebra_extension_condition P φ g) (hg' : rational_matrix_algebra_extension_condition P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_⟩
  set v := g'⁻¹ *ᵥ y with wed_100
  have hy : y = g' *ᵥ v := by rw [wed_100, mulVec_mulVec, e2, one_mulVec]
  have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
    rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
  rw [k', ← mulVec_mulVec, ← wed_100]
  calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
    _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]

theorem substitution_polynomial_identity (a b : transform_compatible N B) (Q : MvPolynomial (Fin N) ℤ) :
    exists_subst_hom_preserving_constant (Int.castRingHom B) (a * b) Q = mv_polynomial_substitution_endomorphism b (exists_subst_hom_preserving_constant (Int.castRingHom B) a Q) := by
  rw [map_integer_polynomial_substitution, map_integer_polynomial_substitution, polynomial_action_comp_1]

def rational_matrix_substitution (δ : transform_compatible N ℚ) (Q : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℚ :=
  exists_subst_hom_preserving_constant (Int.castRingHom ℚ) δ Q - MvPolynomial.map (Int.castRingHom ℚ) Q

theorem product_automorphism_decomposition {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (hL : s.L = H.L)
    (hinv : PositiveTraceInvolution H 𝒬) (S : Finset (transform_compatible s.N ℚ))
    (hS : ∀ g, finite_scale_index.Lie.ProductFieldAutomorphism H.L g → ∃ δ ∈ S, ∃ k ∈ growth_subalgebra.G H ⊤ ⊤, g = k * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ)
    (ε : A →+* ℂ) (g : transform_compatible s.N ℂ) (hg : rational_matrix_algebra_extension_condition P ε g) (hε : ∃ g', OrderedFamilyIso P 𝒬 ε g') :
    ∃ δ ∈ S, ∀ Q ∈ 𝒬, transform_integer_polynomial P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (rational_matrix_substitution δ Q) := by
  obtain ⟨g', hg'⟩ := hε
  obtain ⟨⟨c, hc⟩, -, -⟩ := hinv
  have h_loc_17839 : growth_subalgebra.AffineRelationSystem c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos c).ne')⟩
  obtain ⟨hu, ha⟩ := quotient_intertwines_adjoint P hg'.1 hg
  obtain ⟨δ, hδ, k, hk, hak⟩ := hS (g' * g⁻¹) ⟨hu, by rw [← hL]; exact ha⟩
  obtain ⟨-, h_le_6249⟩ := (hc ℂ h_loc_17839 k).1.1 hk
  refine ⟨δ, hδ, fun Q hQ => ?_⟩
  rw [transform_integer_polynomial, ← hg'.2 Q hQ, map_integer_polynomial_substitution, polynomial_action_comp_1, ← map_integer_polynomial_substitution, hak, substitution_polynomial_identity, h_le_6249 Q hQ, ← map_integer_polynomial_substitution,
    rational_matrix_substitution, map_sub, map_substitution, MvPolynomial.map_map,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  rfl

theorem reduced_finite_type_matrix_descent {R₁ : Type} [CommRing R₁] [IsReduced R₁] [Algebra.FiniteType ℤ R₁]
    (htf : ∀ (m : ℤ) (r : R₁), m ≠ 0 → (m : R₁) * r = 0 → r = 0) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ))
    (ι : A →+* R₁) (g : transform_compatible s.N R₁) (hg : IsUnit g) (S : Finset (transform_compatible s.N ℚ))
    (com_102 : ∀ y : R₁ →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬, transform_integer_polynomial P (y.comp ι) (g.map y) Q =
      MvPolynomial.map (Rat.castHom ℂ) (rational_matrix_substitution δ Q))
    (Q : MvPolynomial (Fin s.N) ℤ) (hQ : Q ∈ 𝒬) (m : Fin s.N →₀ ℕ) :
    ∏ v ∈ S.image (fun δ => (rational_matrix_substitution δ Q).coeff m),
      ((v.den : R₁) * (transform_integer_polynomial P ι g Q).coeff m - (v.num : R₁)) = 0 := by
  refine eq_zero_of_all_complex_images_zero htf _ fun y => ?_
  obtain ⟨δ, hδ, hy⟩ := com_102 y
  have hc : y ((transform_integer_polynomial P ι g Q).coeff m) = (((rational_matrix_substitution δ Q).coeff m : ℚ) : ℂ) := by
    have e1 := congrArg (fun p => p.coeff m) (map_transform_integer_polynomial P ι g hg Q y)
    simp only [MvPolynomial.coeff_map] at e1
    rw [e1, hy Q hQ, MvPolynomial.coeff_map]
    all_goals simp
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ hδ) ?_
  rw [map_sub, map_mul, map_natCast, map_intCast, hc]
  have hd : (((rational_matrix_substitution δ Q).coeff m).den : ℂ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  rw [Rat.cast_def]
  have h3 : (((rational_matrix_substitution δ Q).coeff m).den : ℂ) * ((((rational_matrix_substitution δ Q).coeff m).num : ℂ) / (((rational_matrix_substitution δ Q).coeff m).den : ℂ)) =
      (((rational_matrix_substitution δ Q).coeff m).num : ℂ) := by field_simp
  rw [h3, sub_self]

end

section
variable {A : Type} [CommRing A] {s : ValuativeRankOneBounds}

theorem reduced_of_smooth (hR : analytic_continuation_hypothesis_3) [IsDomain A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) : IsReduced R := by
  letI := ι.toAlgebra
  exact hR A R hs

theorem finite_type_of_finite_presentation [Algebra.FiniteType ℤ A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.FinitePresentation) :
    Algebra.FiniteType ℤ R := by
  letI := ι.toAlgebra
  haveI : Algebra.FinitePresentation A R := hs
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem int_torsion_free_of_smooth [IsDomain A] [CharZero A] [IsNoetherianRing A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) :
    ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0 := by
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hs
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  intro m r hm h
  have h_le_8298 : (m : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) h_le_8298
  apply hreg
  simp only [Algebra.smul_def, map_intCast, smul_zero, mul_zero]
  exact h

theorem homogeneous_circuit_arithmetic_bound (hW : affine_relation_analytic_derivative_condition) (hR : analytic_continuation_hypothesis_3) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
    (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : BoundedMatrixComparison A s.N s.m) (sh : HomogeneousMonomialCircuit s H μ 𝒬) (ok : P.AffineRelationSystem) (hC : ∀ ε : A →+* ℂ, ∃ g, OrderedFamilyIso P 𝒬 ε g) :
    ∃ (N₁ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : transform_compatible s.N R), 0 < N₁ ∧ ι.Smooth ∧ OrderedFamilyIso P 𝒬 ι g₀ ∧
      ∀ (k : Type) [Field k] (x : A →+* k), (N₁ : k) ≠ 0 → ∀ g, OrderedFamilyIso P 𝒬 x g →
        ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨hL, h_loc_15005, -⟩ := sh.exists_uniformization_lattice
  have hinv := sh.inv
  obtain ⟨-, ⟨S, hS⟩, -⟩ := sh.inv
  have hdk : (scaled_mul_mem_filtration s.L ℤ).det ≠ 0 := by
    have h := h_loc_15005.scaled_mul_mem_filtration
    rw [← hL] at h
    intro h0; apply h
    have : scaled_mul_mem_filtration s.L ℚ = (Int.castRingHom ℚ).mapMatrix (scaled_mul_mem_filtration s.L ℤ) := by ext i j; simp [scaled_mul_mem_filtration]
    rw [this, ← RingHom.map_det, h0, map_zero]
  set W : Finset ℚ := (𝒬 ×ˢ S).biUnion (fun p => (rational_matrix_substitution p.2 p.1).coeffs) with h_loc_14994
  set N₁ : ℕ := 2 * (scaled_mul_mem_filtration s.L ℤ).det.natAbs * ∏ v ∈ W, v.num.natAbs with hN₁
  have h_loc_8593 : ∀ v ∈ W, v ≠ 0 := fun v wed_100 => by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp wed_100
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hp
    exact MvPolynomial.mem_support_iff.mp hm
  have h_lt_735 : 0 < N₁ := Nat.mul_pos (Nat.mul_pos two_pos (Int.natAbs_pos.mpr hdk))
    (Finset.prod_pos fun v wed_100 => Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (h_loc_8593 v wed_100)))
  have h_loc_5506 : (scaled_mul_mem_filtration s.L ℤ).det ∣ (N₁ : ℤ) := by
    rw [hN₁]; push_cast
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by simp : (scaled_mul_mem_filtration s.L ℤ).det ∣ |(scaled_mul_mem_filtration s.L ℤ).det|) _) _
  have h_loc_7281 : 2 ∣ N₁ := by rw [hN₁, mul_assoc]; exact Dvd.intro _ rfl
  have h_loc_14223 := smooth_of_scaled_parameter hW P ok 1 N₁ h_loc_5506 h_loc_7281
  haveI : IsReduced (polynomial_coordinates_3 P (C (N₁ : A) * 1)) := reduced_of_smooth hR _ h_loc_14223
  have h_ne_zero_900 := finite_type_of_finite_presentation _ (RingHom.smooth_def.mp h_loc_14223).2
  haveI : Algebra.FiniteType ℤ (polynomial_coordinates_3 P (C (N₁ : A) * 1)) := by
    convert h_ne_zero_900
    exact Subsingleton.elim _ _
  have htf := int_torsion_free_of_smooth _ h_loc_14223
  have hg₁ : IsUnit (coordinate_transform_1 P (C (N₁ : A) * 1)) := (polynomial_integral_extension P _).1
  have com_102 : ∀ y : polynomial_coordinates_3 P (C (N₁ : A) * 1) →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬,
      transform_integer_polynomial P (y.comp (polynomial_coordinate_map P _)) ((coordinate_transform_1 P _).map y) Q = MvPolynomial.map (Rat.castHom ℂ) (rational_matrix_substitution δ Q) :=
    fun y => product_automorphism_decomposition P H 𝒬 hL hinv S hS _ _ (integral_extension_condition_map P (polynomial_integral_extension P _) y) (hC _)
  have hF := reduced_finite_type_matrix_descent P htf 𝒬 (polynomial_coordinate_map P _) (coordinate_transform_1 P _) hg₁ S com_102
  set R₁ := polynomial_coordinates_3 P (C (N₁ : A) * 1) with hR₁
  set ι₁ := polynomial_coordinate_map P (C (N₁ : A) * 1) with hι₁
  set g₁ := coordinate_transform_1 P (C (N₁ : A) * 1) with h_arg_5871
  set U : R₁ := ∏ Q ∈ 𝒬, ∏ m ∈ (transform_integer_polynomial P ι₁ g₁ Q).support,
    ∏ v ∈ (S.image (fun δ => (rational_matrix_substitution δ Q).coeff m)).erase 0, ((v.den : R₁) * (transform_integer_polynomial P ι₁ g₁ Q).coeff m - (v.num : R₁))
    with h_arg_1752
  have hU : IsUnit (algebraMap R₁ (Localization.Away U) U) := IsLocalization.Away.algebraMap_isUnit U
  have height_ratio_le : ∀ Q ∈ 𝒬, ∀ m ∈ (transform_integer_polynomial P ι₁ g₁ Q).support, IsUnit (algebraMap R₁ (Localization.Away U)
      (∏ v ∈ (S.image (fun δ => (rational_matrix_substitution δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (transform_integer_polynomial P ι₁ g₁ Q).coeff m - (v.num : R₁)))) := fun Q hQ m hm =>
    isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem (fun m => ∏ v ∈ (S.image (fun δ => (rational_matrix_substitution δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (transform_integer_polynomial P ι₁ g₁ Q).coeff m - (v.num : R₁))) hm).trans
      (Finset.dvd_prod_of_mem (fun Q => ∏ m ∈ (transform_integer_polynomial P ι₁ g₁ Q).support,
        ∏ v ∈ (S.image (fun δ => (rational_matrix_substitution δ Q).coeff m)).erase 0,
          ((v.den : R₁) * (transform_integer_polynomial P ι₁ g₁ Q).coeff m - (v.num : R₁))) hQ))) hU
  have hc0 : ∀ Q ∈ 𝒬, ∀ m, algebraMap R₁ (Localization.Away U) ((transform_integer_polynomial P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    by_cases hm : m ∈ (transform_integer_polynomial P ι₁ g₁ Q).support
    · have h_loc_3372 := hF Q hQ m
      have hu := height_ratio_le Q hQ m hm
      by_cases h0 : (0 : ℚ) ∈ S.image (fun δ => (rational_matrix_substitution δ Q).coeff m)
      · rw [← Finset.mul_prod_erase _ _ h0] at h_loc_3372
        have e0 : (((0 : ℚ).den : R₁) * (transform_integer_polynomial P ι₁ g₁ Q).coeff m - ((0 : ℚ).num : R₁)) =
            (transform_integer_polynomial P ι₁ g₁ Q).coeff m := by simp
        rw [e0] at h_loc_3372
        have := congrArg (algebraMap R₁ (Localization.Away U)) h_loc_3372
        rw [map_mul (algebraMap R₁ (Localization.Away U)), map_zero (algebraMap R₁ (Localization.Away U))] at this
        exact hu.mul_left_eq_zero.mp this
      · rw [Finset.erase_eq_of_notMem h0] at hu
        have := congrArg (algebraMap R₁ (Localization.Away U)) h_loc_3372
        rw [map_zero (algebraMap R₁ (Localization.Away U))] at this
        rw [this] at hu
        haveI : Subsingleton (Localization.Away U) := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
        exact Subsingleton.elim _ _
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero (algebraMap R₁ (Localization.Away U))]
  have h_loc_12992 : IsUnit (g₁.map (algebraMap R₁ (Localization.Away U))) := hg₁.map (RingHom.mapMatrix _)
  have h_loc_1013 : OrderedFamilyIso P 𝒬 ((algebraMap R₁ (Localization.Away U)).comp ι₁) (g₁.map (algebraMap R₁ (Localization.Away U))) := by
    refine ⟨integral_extension_condition_map P (polynomial_integral_extension P _) _, fun Q hQ => ?_⟩
    rw [← map_specialization P h_loc_12992, ← map_transform_integer_polynomial P ι₁ g₁ hg₁ Q]
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact hc0 Q hQ m
  have h_loc_17633 : ((algebraMap R₁ (Localization.Away U)).comp ι₁).Smooth :=
    RingHom.Smooth.comp h_loc_14223 ((RingHom.smooth_algebraMap (R := R₁) (S := Localization.Away U)).mpr
      (Algebra.Smooth.of_isLocalization_Away U))
  refine ⟨N₁, Localization.Away U, inferInstance, (algebraMap R₁ (Localization.Away U)).comp ι₁,
    g₁.map (algebraMap R₁ (Localization.Away U)), h_lt_735, h_loc_17633, h_loc_1013, ?_⟩
  intro k _ x hN g hg
  have hw : IsUnit (MvPolynomial.eval₂Hom x (fun weighted_polynomial_degree : Fin s.N × Fin s.N => g weighted_polynomial_degree.1 weighted_polynomial_degree.2) (C (N₁ : A) * 1)) := by
    have e : MvPolynomial.eval₂Hom x (fun weighted_polynomial_degree : Fin s.N × Fin s.N => g weighted_polynomial_degree.1 weighted_polynomial_degree.2) (C (N₁ : A) * 1) = (N₁ : k) := by
      simp
    rw [e]
    exact isUnit_iff_ne_zero.mpr hN
  obtain ⟨y₁, ⟨hy1, hy2⟩, h_loc_99⟩ := exists_unique_coordinate_ring_hom P _ x g hg.1 hw
  have h_ne_zero_829 : ∀ Q ∈ 𝒬, ∀ m, y₁ ((transform_integer_polynomial P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    have e1 := congrArg (fun p => p.coeff m) (map_transform_integer_polynomial P ι₁ g₁ hg₁ Q y₁)
    simp only [MvPolynomial.coeff_map] at e1
    have e2 : y₁.comp ι₁ = x := hy1
    have spe_100 : g₁.map y₁ = g := hy2
    rw [e1, e2, spe_100, (map_specialization P hg.1.1).mpr (hg.2 Q hQ)]
    all_goals simp
  have hyU : IsUnit (y₁ U) := by
    rw [isUnit_iff_ne_zero, h_arg_1752, map_prod y₁, Finset.prod_ne_zero_iff]
    intro Q hQ
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro m hm
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro v wed_100
    rw [map_sub y₁, map_mul y₁, map_natCast y₁, map_intCast y₁, h_ne_zero_829 Q hQ m, mul_zero, zero_sub, neg_ne_zero]
    obtain ⟨height_cons_one_le_sum, h_mem_39⟩ := Finset.mem_erase.mp wed_100
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp h_mem_39
    have h_le_18 : (rational_matrix_substitution δ Q).coeff m ∈ W :=
      Finset.mem_biUnion.mpr ⟨(Q, δ), Finset.mem_product.mpr ⟨hQ, hδ⟩, MvPolynomial.coeff_mem_coeffs _ height_cons_one_le_sum⟩
    intro h0
    apply hN
    have hd : ((rational_matrix_substitution δ Q).coeff m).num.natAbs ∣ N₁ := by
      rw [hN₁]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ h_le_18) _
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul]
    have : ((((rational_matrix_substitution δ Q).coeff m).num.natAbs : ℕ) : k) = 0 := by
      rw [← Int.cast_natCast]
      rcases Int.natAbs_eq ((rational_matrix_substitution δ Q).coeff m).num with e | e
      · rw [← e]; exact h0
      · rw [show ((((rational_matrix_substitution δ Q).coeff m).num.natAbs : ℕ) : ℤ) = -((rational_matrix_substitution δ Q).coeff m).num by omega, Int.cast_neg, h0,
          neg_zero]
    rw [this, zero_mul]
  have hy₂ : (IsLocalization.Away.lift U hyU).comp (algebraMap R₁ (Localization.Away U)) = y₁ :=
    IsLocalization.Away.lift_comp U hyU
  refine ⟨IsLocalization.Away.lift U hyU, ⟨?_, ?_⟩, fun y ⟨h1, h2⟩ => ?_⟩
  · rw [← RingHom.comp_assoc, hy₂, hy1]
  · rw [Matrix.map_map, ← RingHom.coe_comp, hy₂, hy2]
  · apply IsLocalization.ringHom_ext (Submonoid.powers U)
    rw [hy₂]
    refine h_loc_99 _ ⟨?_, ?_⟩
    · rw [RingHom.comp_assoc]; exact h1
    · rw [RingHom.coe_comp, ← Matrix.map_map]; exact h2

end

theorem ordered_family_iso_map_2 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : ValuativeRankOneBounds} {n : ℕ} {P : BoundedMatrixComparison A s.N n}
    {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : transform_compatible s.N B}
    (h : OrderedFamilyIso P 𝒬 φ g) (ψ : B →+* B') : OrderedFamilyIso P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨integral_extension_condition_map P h.1 ψ, fun Q hQ => ?_⟩
  rw [← map_substitution, h.2 Q hQ, MvPolynomial.map_map]

theorem exists_complex_point_over_ideal {A : Type} [CommRing A] [IsDomain A] [CharZero A] [hft : Algebra.FiniteType ℤ A] (J : Ideal A)
    (blo_104 : ∀ n : ℤ, n ≠ 0 → (n : A) ∉ J) : ∃ ε : A →+* ℂ, J ≤ RingHom.ker ε := by
  classical
  let M : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  let T := Localization M
  have h_loc_758 : J.map (algebraMap A T) ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ J.map (algebraMap A T) := htop ▸ Submodule.mem_top
    obtain ⟨⟨j, t⟩, h_loc_6798⟩ := (IsLocalization.mem_map_algebraMap_iff M T).mp h1
    rw [one_mul] at h_loc_6798
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp h_loc_6798
    obtain ⟨n, hn, hnt⟩ := Submonoid.mem_map.mp t.2
    obtain ⟨n', hn', hnc⟩ := Submonoid.mem_map.mp c.2
    have hc0 : (c : A) ≠ 0 := by
      rw [← hnc]; exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn')
    have integral_polynomial_relation_holds : (t : A) = j := mul_left_cancel₀ hc0 hc
    apply blo_104 n (nonZeroDivisors.ne_zero hn)
    have e : ((n : ℤ) : A) = j := by rw [← integral_polynomial_relation_holds, ← hnt]; rfl
    rw [e]; exact j.2
  obtain ⟨m, hm, h_mem_2078⟩ := Ideal.exists_le_maximal _ h_loc_758
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : A →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap A T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap A T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : A) : A) ∈ M := fun n hn =>
    Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra form_nonneg_of_mem
    have hu := hunit _ (hint n (by exact_mod_cast form_nonneg_of_mem))
    have : y₀ ((n : ℤ) : A) = 0 := by simpa using hn
    exact hu.ne_zero this
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨s.image y₀, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(s.image y₀) : Set (T ⧸ m))
    have hR : ∀ a : A, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set A) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hx
    have form_nonneg_of_mem : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) *
        y₀ (Int.castRingHom A n) = y₀ a := by
      show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap A T _) = Ideal.Quotient.mk m (algebraMap A T a)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T a ⟨_, hx⟩
    have hlo_169 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
      have := (hunit _ (hint n form_nonneg_of_mem)).ne_zero
      simpa using this
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) =
        y₀ a * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      rw [← key]
      simp only [map_mul, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast, map_intCast]
      field_simp
    rw [e]
    exact S.mul_mem (hR a) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ m →+* ℂ).comp y₀, fun j hj => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply]
  have : y₀ j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h_mem_2078 (Ideal.mem_map_of_mem _ hj))
  rw [this, map_zero]

def polynomial_descent_condition_10 : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] [IsAlgClosed k] [Algebra A R],
  Algebra.FiniteType A R → ∀ (x : A →+* k) (q : Ideal R), q.IsPrime → q.comap (algebraMap A R) = RingHom.ker x →
    ∃ y : R →+* k, y.comp (algebraMap A R) = x

theorem arithmetic_condition_of_prime_ideal (hW : affine_relation_analytic_derivative_condition) (hR : analytic_continuation_hypothesis_3) (hP : polynomial_descent_condition_10) : rational_box_arithmetic_condition := by
  intro s l H μ 𝒬 A _ _ _ _ P sh ok hC
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N₁, R, _, ι, g₀, hN₁, eval2_smul_of_is_homogeneous, hiso, huniq⟩ := homogeneous_circuit_arithmetic_bound hW hR H μ 𝒬 P sh ok hC
  have hlift : ∀ ε : A →+* ℂ, ∃ y : R →+* ℂ, y.comp ι = ε := fun ε => by
    obtain ⟨g, hg⟩ := hC ε
    obtain ⟨y, ⟨h1, -⟩, -⟩ := huniq ℂ ε (by exact_mod_cast hN₁.ne') g hg
    exact ⟨y, h1⟩
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := eval2_smul_of_is_homogeneous
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap A R)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  set Z := (Set.range (PrimeSpectrum.comap (algebraMap A R)))ᶜ with h_arg_7554
  have int_109 : IsClosed Z := hopen.isOpen_range.isClosed_compl
  set J := PrimeSpectrum.vanishingIdeal Z with h_loc_2352
  have h_loc_19782 : PrimeSpectrum.zeroLocus (J : Set A) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, int_109.closure_eq]
  have blo_104 : ∃ n : ℤ, n ≠ 0 ∧ (n : A) ∈ J := by
    by_contra eva_108
    push_neg at eva_108
    obtain ⟨ε, hε⟩ := exists_complex_point_over_ideal J eva_108
    obtain ⟨y, hy⟩ := hlift ε
    have hmem : (⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩ : PrimeSpectrum A) ∈ Z := by
      rw [← h_loc_19782, PrimeSpectrum.mem_zeroLocus]; exact hε
    apply hmem
    refine ⟨⟨RingHom.ker y, RingHom.ker_isPrime y⟩, ?_⟩
    ext a
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, RingHom.algebraMap_toAlgebra]
    rw [← hy, RingHom.comp_apply]
  obtain ⟨M₀, h_loc_3537, h_arg_7157⟩ := blo_104
  refine ⟨N₁ * M₀.natAbs, R, inferInstance, ι, g₀, Nat.mul_pos hN₁ (Int.natAbs_pos.mpr h_loc_3537), eval2_smul_of_is_homogeneous, hiso, ?_⟩
  intro k _ x hN
  have hN1 : (N₁ : k) ≠ 0 := fun h => hN (by rw [Nat.cast_mul, h, zero_mul])
  have hM : (M₀ : k) ≠ 0 := by
    intro h
    apply hN
    rw [Nat.cast_mul, ← Int.cast_natCast (M₀.natAbs)]
    rcases Int.natAbs_eq M₀ with e | e
    · rw [← e, h, mul_zero]
    · rw [show ((M₀.natAbs : ℕ) : ℤ) = -M₀ by omega, Int.cast_neg, h, neg_zero, mul_zero]
  refine ⟨fun hac => ?_, fun g hg => huniq k x hN1 g hg⟩
  have hp : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A) ∉ Z := by
    rw [← h_loc_19782, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    have := hsub h_arg_7157
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_intCast] at this
    exact hM this
  obtain ⟨q, hq⟩ := not_not.mp hp
  have hq' : q.asIdeal.comap (algebraMap A R) = RingHom.ker x := by
    have := congrArg PrimeSpectrum.asIdeal hq
    simpa using this
  obtain ⟨y, hy⟩ := hP A R k inferInstance x q.asIdeal q.2 hq'
  refine ⟨g₀.map y, ?_⟩
  have hy' : y.comp ι = x := hy
  rw [← hy']
  exact ordered_family_iso_map_2 hiso y

theorem prime_ideal_condition_44 : polynomial_descent_condition_10 := by
  intro A R k _ _ _ _ _ hft x q hq h_loc_6467
  classical
  haveI := hq
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  let π : A →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap A R)
  have hπ : ∀ a, π a = 0 ↔ x a = 0 := fun a => by
    rw [← RingHom.mem_ker (f := x), ← h_loc_6467, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  let M : Submonoid (R ⧸ q) := (RingHom.ker x).primeCompl.map π
  have h0 : (0 : R ⧸ q) ∉ M := by
    intro hm
    obtain ⟨a, ha, h⟩ := Submonoid.mem_map.mp hm
    exact ha ((hπ a).mp h)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap (R ⧸ q) T 0 = algebraMap (R ⧸ q) T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨n, hn⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ n) := Ideal.Quotient.field n
  let y₀ : R ⧸ q →+* T ⧸ n := (Ideal.Quotient.mk n).comp (algebraMap (R ⧸ q) T)
  have hunit : ∀ z ∈ M, IsUnit (y₀ z) := fun z hz => by
    show IsUnit ((Ideal.Quotient.mk n) (algebraMap (R ⧸ q) T z))
    exact (IsLocalization.map_units T (⟨z, hz⟩ : M)).map (Ideal.Quotient.mk n)
  let e : A ⧸ RingHom.ker x →+* T ⧸ n := Ideal.Quotient.lift (RingHom.ker x) (y₀.comp π) (fun a ha => by
    have : π a = 0 := (hπ a).mpr (RingHom.mem_ker.mp ha)
    simp [this])
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    by_contra eva_108
    have ha : a ∉ RingHom.ker x := fun h => eva_108 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hu := hunit (π a) (Submonoid.mem_map.mpr ⟨a, ha, rfl⟩)
    exact hu.ne_zero hz
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := (IsFractionRing.lift he).toAlgebra
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) k := (IsFractionRing.lift (RingHom.kerLift_injective x)).toAlgebra
  have h_loc_1940 : ∀ a, y₀ (π a) = algebraMap (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
      (algebraMap (A ⧸ RingHom.ker x) (FractionRing (A ⧸ RingHom.ker x)) (Ideal.Quotient.mk _ a)) := fun a => by
    rw [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    refine ⟨⟨s.image (y₀.comp (Ideal.Quotient.mk q)), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin (FractionRing (A ⧸ RingHom.ker x))
      (↑(s.image (y₀.comp (Ideal.Quotient.mk q))) : Set (T ⧸ n))
    have hE : ∀ a : A, y₀ (π a) ∈ S := fun a => by rw [h_loc_1940]; exact S.algebraMap_mem _
    have hR : ∀ r : R, y₀ (Ideal.Quotient.mk q r) ∈ S := by
      intro r
      have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
      induction hr using Algebra.adjoin_induction with
      | mem r hr => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
      | algebraMap a => exact hE a
      | add r t _ _ hr ht => simpa using S.add_mem hr ht
      | mul r t _ _ hr ht => simpa using S.mul_mem hr ht
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨d, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hu := hunit m hm
    have key : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) * y₀ m =
        y₀ (Ideal.Quotient.mk q r) := by
      show Ideal.Quotient.mk n _ * Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _) =
        Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T _ ⟨m, hm⟩
    have hinv : (y₀ m)⁻¹ ∈ S := by
      obtain ⟨a, -, rfl⟩ := Submonoid.mem_map.mp hm
      rw [h_loc_1940, ← map_inv₀]
      exact S.algebraMap_mem _
    have e2 : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) =
        y₀ (Ideal.Quotient.mk q r) * (y₀ m)⁻¹ := by
      rw [← key, mul_assoc, mul_inv_cancel₀ hu.ne_zero, mul_one]
    rw [e2]
    exact S.mul_mem (hR r) hinv
  haveI : Module.Finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Algebra.IsAlgebraic (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    Algebra.IsAlgebraic.of_finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Module.IsTorsionFree (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    first
      | exact DivisionSemiring.to_moduleIsTorsionFree
      | exact Module.DivisionSemiring.to_moduleIsTorsionFree
      | exact (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
      | exact (Algebra.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
  let ι : T ⧸ n →ₐ[FractionRing (A ⧸ RingHom.ker x)] k := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ n →+* k).comp (y₀.comp (Ideal.Quotient.mk q)), ?_⟩
  ext a
  show ι (y₀ (π a)) = x a
  rw [h_loc_1940, ι.commutes, RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
  rfl

theorem arithmetic_geometry_of_analytic_continuity (hW : affine_relation_analytic_derivative_condition) (hR : analytic_continuation_hypothesis_3) : rational_box_arithmetic_condition := arithmetic_condition_of_prime_ideal hW hR prime_ideal_condition_44

end finite_scale_index.valuation_matrix_subring
