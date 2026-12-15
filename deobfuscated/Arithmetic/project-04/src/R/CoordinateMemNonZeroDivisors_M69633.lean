import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.RestrictEqTopOfLe_M81565
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

section h_arg_8667

private theorem algebra_map_mem_non_zero_divisors {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have eval2_smul_of_is_homogeneous : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors hr eval2_smul_of_is_homogeneous
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem coordinate_mem_non_zero_divisors {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (j : Fin m) :
    c.exists_geometric_bound_of_generators j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.chart_algebra_etale hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.blowup_chart_map := c.chart_algebra_map_eq
  have h_mem_2113 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_loc_24574 : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero h_mem_2113
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    algebra_map_mem_non_zero_divisors h_loc_24574
  rw [halg] at key
  rwa [c.chart_eval_variable j] at key

end h_arg_8667

section h_arg_1410

variable {R : Type*} [CommRing R]

theorem exists_unit_of_span_eq {a b : R} (hb : b ∈ nonZeroDivisors R)
    (h : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R)) :
    ∃ u : Rˣ, a = (u : R) * b := by
  have ha : a ∈ Ideal.span ({b} : Set R) := by
    rw [← h]
    exact Ideal.mem_span_singleton_self a
  have hb' : b ∈ Ideal.span ({a} : Set R) := by
    rw [h]
    exact Ideal.mem_span_singleton_self b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hb'
  have h_loc_16477 : ∀ z : R, z * b = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hb).2
  have house_zero_2 : (d * c - 1) * b = 0 := by
    have hx : d * c * b = b := by rw [mul_assoc, hc, hd]
    rw [sub_mul, one_mul, hx, sub_self]
  have hdc : d * c = 1 := sub_eq_zero.mp (h_loc_16477 _ house_zero_2)
  refine ⟨⟨c, d, by rw [mul_comm]; exact hdc, hdc⟩, hc.symm⟩

end h_arg_1410

section h_arg_12133

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem derivation_preserves_principal {B : Type*} [CommRing B] [Algebra k B]
    (D : Derivation k B B) (h : B) (hD : D h = 0) :
    ∀ x ∈ Ideal.span ({h} : Set B), D x ∈ Ideal.span ({h} : Set B) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Derivation.leibniz, hD, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self h)

theorem derivation_preserves_principal_kernel (π : R →ₐ[k] S) (h : R)
    (exists_det_difference_representation : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) :
    ∀ r : R, π r = 0 → π (D r) = 0 := by
  intro r hr
  have hrk : r ∈ Ideal.span ({h} : Set R) := by
    rw [← exists_det_difference_representation]
    exact hr
  have h2 : D r ∈ Ideal.span ({h} : Set R) := derivation_preserves_principal D h hD r hrk
  rw [← exists_det_difference_representation] at h2
  have h3 : π.toRingHom (D r) = 0 := RingHom.mem_ker.mp h2
  exact h3

def descend_derivation_2 (π : R →ₐ[k] S) (hπ : Function.Surjective π) (h : R)
    (exists_det_difference_representation : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) : Derivation k S S :=
  D.liftOfSurjective hπ (derivation_preserves_principal_kernel π h exists_det_difference_representation D hD)

theorem quotient_derivation_apply (π : R →ₐ[k] S) (hπ : Function.Surjective π)
    (h : R) (exists_det_difference_representation : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) (r : R) :
    descend_derivation_2 π hπ h exists_det_difference_representation D hD (π r) = π (D r) :=
  D.liftOfSurjective_apply hπ (derivation_preserves_principal_kernel π h exists_det_difference_representation D hD) r

end h_arg_12133

section h_arg_5447

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem det_eq_succ_minor (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ b : Fin (n + 1), M 0 b = if b = 0 then (1 : R) else 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [h, Fin.succAbove_zero]
  · intro b _ hb
    simp [h b, hb]
  · intro hb
    exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hb

theorem det_eq_reindexed_minor (e : ι ≃ Fin (n + 1)) (M : Matrix ι ι R)
    (h : ∀ b : ι, M (e.symm 0) b = if b = e.symm 0 then (1 : R) else 0) :
    M.det =
      (M.submatrix (fun i : Fin n => e.symm i.succ) (fun i : Fin n => e.symm i.succ)).det := by
  have hN : ∀ b : Fin (n + 1),
      (M.submatrix e.symm e.symm) 0 b = if b = 0 then (1 : R) else 0 := by
    intro b
    simp only [Matrix.submatrix_apply]
    rw [h (e.symm b)]
    by_cases hb : b = 0
    · simp [hb]
    · have eva_108 : ¬ (e.symm b = e.symm 0) := fun hc => hb (e.symm.injective hc)
      rw [if_neg eva_108, if_neg hb]
  have h2 := det_eq_succ_minor (M.submatrix e.symm e.symm) hN
  rw [Matrix.det_submatrix_equiv_self] at h2
  rw [h2, Matrix.submatrix_submatrix]
  rfl

theorem det_eq_complementary_minor (e : ι ≃ Fin (n + 1)) (M : Matrix ι ι R)
    (h : ∀ a : ι, M a (e.symm 0) = if a = e.symm 0 then (1 : R) else 0) :
    M.det =
      (M.submatrix (fun i : Fin n => e.symm i.succ) (fun i : Fin n => e.symm i.succ)).det := by
  have h' : ∀ b : ι, M.transpose (e.symm 0) b = if b = e.symm 0 then (1 : R) else 0 :=
    fun b => h b
  have h1 := det_eq_reindexed_minor e M.transpose h'
  rw [Matrix.det_transpose] at h1
  rw [h1, ← Matrix.transpose_submatrix, Matrix.det_transpose]

end h_arg_5447

section h_arg_12811

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem derivation_det_difference {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B) (hx : ∀ b : ι, x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have h1 : (Matrix.of fun a b : ι => δ a (v b * x b)).map (Ideal.Quotient.mk m)
      = ((Matrix.of fun a b : ι => δ a (x b)).map (Ideal.Quotient.mk m))
          * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rw [Matrix.mul_diagonal]
    simp only [Matrix.map_apply, Matrix.of_apply]
    have hl : δ a (v b * x b) = v b * δ a (x b) + x b * δ a (v b) := by
      rw [Derivation.leibniz]
      simp [smul_eq_mul]
    rw [hl, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hx b),
      zero_mul, add_zero]
    ring
  have key : (Ideal.Quotient.mk m) ((Matrix.of fun a b : ι => δ a (v b * x b)).det
      - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b) = 0 := by
    rw [map_sub, map_mul, map_prod, RingHom.map_det, RingHom.map_det,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, h1, Matrix.det_mul,
      Matrix.det_diagonal]
    ring
  exact Ideal.Quotient.eq_zero_iff_mem.mp key

theorem derivation_family_map_compatibility {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (q : R →+* S) (δ : ι → Derivation k R R) (δ' : ι → Derivation k S S)
    (h_loc_2985 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S) (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤) (hx : ∀ b : ι, x b ∈ m)
    (dif_105 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hmem
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det ∈ m := Ideal.mem_comap.mp hmem
  have h1 : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    refine congrArg Matrix.det ?_
    ext a b
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [h_loc_2985 a (f b), hf b]
  rw [h1] at hq
  have h2 : ((Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det
      - (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, (v b : S)) ∈ m :=
    derivation_det_difference δ' (fun b : ι => (v b : S)) x m hx
  have h3 : ((Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, (v b : S)) ∈ m := by
    have h4 := m.sub_mem hq h2
    simpa using h4
  have hpu : IsUnit (∏ b : ι, (v b : S)) := by
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one ?_
    intro b _
    exact (v b).isUnit
  obtain ⟨w, hw⟩ := dif_105.mul hpu
  have h_lt_729 : (w : S) ∈ m := by rw [hw]; exact h3
  exact hm (Ideal.eq_top_of_isUnit_mem m h_lt_729 w.isUnit)

end h_arg_12811

section h_arg_14007

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem exists_unit_mul_coordinate (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j : Fin n) (g : Γ(X, U))
    (h : Ideal.span ({g} : Set Γ(X, U)) = Ideal.span ({c.exists_geometric_bound_of_generators j} : Set Γ(X, U))) :
    ∃ v : (Γ(X, U))ˣ, g = (v : Γ(X, U)) * c.exists_geometric_bound_of_generators j :=
  exists_unit_of_span_eq (coordinate_mem_non_zero_divisors hU c j) h

end h_arg_14007

end SchemeGeometry_7
