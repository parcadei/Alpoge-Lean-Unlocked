import Mathlib

open Polynomial

namespace SchemeGeometry_7

variable {R : Type*} [CommRing R]

private theorem mem_pow_one (I : Ideal R) {a : R} (ha : a ∈ I) : a ∈ I ^ 1 := by
  rwa [pow_one]

private theorem mem_pow_zero (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

noncomputable def rees_graded_piece (I : Ideal R) (n : ℕ) : Submodule R ↥(reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial (R := R) n))

theorem mem_rees_graded_piece (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ rees_graded_piece I n ↔ ∃ r ∈ I ^ n, (p : R[X]) = Polynomial.monomial n r := by
  have hmem : p ∈ rees_graded_piece I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨r, hr⟩
    have hp : (p : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp p.2 n
    have h_loc_16179 : (Polynomial.monomial n r : R[X]).coeff n = r := by simp
    rw [← hr, h_loc_16179] at hp
    exact ⟨r, hp, hr.symm⟩
  · rintro ⟨r, -, hpr⟩
    exact ⟨r, hpr.symm⟩

theorem mem_rees_piece_iff (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ rees_graded_piece I n ↔ ∀ i, i ≠ n → (p : R[X]).coeff i = 0 := by
  have key : p ∈ rees_graded_piece I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [key]
  constructor
  · rintro ⟨r, hr⟩ i hi
    rw [← hr, Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
  · intro h
    refine ⟨(p : R[X]).coeff n, ?_⟩
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simp
    · simp [Polynomial.coeff_monomial, Ne.symm hi, h i hi]

theorem one_mem_rees_degree_zero (I : Ideal R) : (1 : ↥(reesAlgebra I)) ∈ rees_graded_piece I 0 := by
  show ((1 : ↥(reesAlgebra I)) : R[X]) ∈ LinearMap.range (Polynomial.monomial (R := R) 0)
  refine LinearMap.mem_range.2 ⟨1, ?_⟩
  simp

theorem rees_piece_mul_mem (I : Ideal R) {m n : ℕ} {p q : ↥(reesAlgebra I)}
    (hp : p ∈ rees_graded_piece I m) (hq : q ∈ rees_graded_piece I n) :
    p * q ∈ rees_graded_piece I (m + n) := by
  have key : ∀ (k : ℕ) (x : ↥(reesAlgebra I)),
      x ∈ rees_graded_piece I k ↔ ∃ r : R, Polynomial.monomial k r = (x : R[X]) :=
    fun _ _ => Iff.rfl
  obtain ⟨a, ha⟩ := (key m p).1 hp
  obtain ⟨b, hb⟩ := (key n q).1 hq
  refine (key (m + n) (p * q)).2 ⟨a * b, ?_⟩
  have hpq : ((p * q : ↥(reesAlgebra I)) : R[X]) = (p : R[X]) * (q : R[X]) := rfl
  rw [hpq, ← ha, ← hb, Polynomial.monomial_mul_monomial]

instance rees_graded_monoid (I : Ideal R) : SetLike.GradedMonoid (rees_graded_piece I) where
  one_mem := one_mem_rees_degree_zero I
  mul_mem := @fun _ _ _ _ hp hq => rees_piece_mul_mem I hp hq

theorem rees_pieces_independent (I : Ideal R) : iSupIndep (rees_graded_piece I) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hcoeff : ∀ i, i ≠ n → (p : R[X]).coeff i = 0 :=
    (mem_rees_piece_iff I n p).1 hp
  have exists_det_difference_representation : (⨆ (j : ℕ) (_ : j ≠ n), rees_graded_piece I j) ≤
      LinearMap.ker ((Polynomial.lcoeff R n).comp ((reesAlgebra I).val.toLinearMap)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    have hx' := (mem_rees_piece_iff I j x).1 hx n (Ne.symm hj)
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using hx'
  have hpn : (p : R[X]).coeff n = 0 := by
    have h := exists_det_difference_representation hp'
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using h
  have hp0 : (p : R[X]) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using hcoeff i hi
  exact Subtype.ext (by simpa using hp0)

private theorem rees_coeff_mem_ideal_pow (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((p : R[X])).coeff i ∈ I ^ i := p.2 i

private theorem monomial_mem_rees_piece (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : ↥(reesAlgebra I))
      ∈ rees_graded_piece I n := by
  refine (mem_rees_piece_iff I n _).2 fun i hi => ?_
  show (Polynomial.monomial n r : R[X]).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]

theorem isup_rees_pieces_eq_top (I : Ideal R) : (⨆ n : ℕ, rees_graded_piece I n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have com_102 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (rees_coeff_mem_ideal_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    com_102 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
    (monomial_mem_rees_piece I (rees_coeff_mem_ideal_pow I p i))

theorem rees_internal_direct_sum (I : Ideal R) : DirectSum.IsInternal (rees_graded_piece I) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (rees_graded_piece I)).2
    ⟨rees_pieces_independent I, isup_rees_pieces_eq_top I⟩

private noncomputable def rees_direct_sum_equiv (I : Ideal R) :
    DirectSum ℕ (fun n => ↥(rees_graded_piece I n)) ≃ ↥(reesAlgebra I) :=
  Equiv.ofBijective (DirectSum.coeAddMonoidHom (rees_graded_piece I)) (rees_internal_direct_sum I)

private theorem rees_decomposition_left_inverse (I : Ideal R) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (rees_graded_piece I))
      ⇑(rees_direct_sum_equiv I).symm :=
  fun x => (rees_direct_sum_equiv I).apply_symm_apply x

private theorem rees_decomposition_right_inverse (I : Ideal R) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (rees_graded_piece I))
      ⇑(rees_direct_sum_equiv I).symm :=
  fun x => (rees_direct_sum_equiv I).symm_apply_apply x

noncomputable instance rees_graded_algebra (I : Ideal R) :
    GradedAlgebra (rees_graded_piece I) where
  __ := rees_graded_monoid I
  decompose' := ⇑(rees_direct_sum_equiv I).symm
  left_inv := rees_decomposition_left_inverse I
  right_inv := rees_decomposition_right_inverse I

theorem algebra_map_mem_rees_zero (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r ∈ rees_graded_piece I 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_rees_degree_zero I)

noncomputable def rees_homogeneous_element (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ↥(reesAlgebra I) :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem coe_rees_monomial (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ((rees_homogeneous_element I n r hr : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial n r := rfl

theorem rees_monomial_mem_graded (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    rees_homogeneous_element I n r hr ∈ rees_graded_piece I n := by
  rw [mem_rees_graded_piece]
  exact ⟨r, hr, coe_rees_monomial I n r hr⟩

noncomputable def rees_element (I : Ideal R) (a : R) (ha : a ∈ I) : ↥(reesAlgebra I) :=
  rees_homogeneous_element I 1 a (mem_pow_one I ha)

@[simp] theorem coe_rees_generator (I : Ideal R) (a : R) (ha : a ∈ I) :
    ((rees_element I a ha : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 a := rfl

theorem rees_generator_mem_degree_one_1 (I : Ideal R) {a : R} (ha : a ∈ I) :
    rees_element I a ha ∈ rees_graded_piece I 1 :=
  rees_monomial_mem_graded I (mem_pow_one I ha)

noncomputable def rees_degree_one (I : Ideal R) (a : ↥I) : ↥(reesAlgebra I) :=
  rees_element I (a : R) a.2

@[simp] theorem coe_rees_degree_one (I : Ideal R) (a : ↥I) :
    ((rees_degree_one I a : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 (a : R) := rfl

theorem rees_degree_one_mem (I : Ideal R) (a : ↥I) : rees_degree_one I a ∈ rees_graded_piece I 1 :=
  rees_generator_mem_degree_one_1 I a.2

private noncomputable def rees_homogeneous_component (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ↥(reesAlgebra I) :=
  rees_homogeneous_element I i ((p : R[X]).coeff i) (rees_coeff_mem_ideal_pow I p i)

private theorem coe_rees_component (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((rees_homogeneous_component I p i : ↥(reesAlgebra I)) : R[X])
      = Polynomial.monomial i ((p : R[X]).coeff i) := rfl

private theorem rees_component_mem_graded (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    rees_homogeneous_component I p i ∈ rees_graded_piece I i := by
  refine (mem_rees_piece_iff I i _).2 fun j hj => ?_
  rw [coe_rees_component, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

private theorem rees_eq_sum_components (I : Ideal R) (p : ↥(reesAlgebra I)) :
    p = ∑ i ∈ (p : R[X]).support, rees_homogeneous_component I p i := by
  have com_102 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  exact com_102 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)

private theorem positive_monomial_mem_generator_span (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ (n + 1) →
      ∀ x : ↥(reesAlgebra I), (x : R[X]) = Polynomial.monomial (n + 1) r →
        x ∈ Ideal.span (Set.range (rees_degree_one I)) := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    have hr' : r ∈ I := by simpa using hr
    have hxe : x = rees_degree_one I ⟨r, hr'⟩ := Subtype.ext (hx.trans rfl)
    rw [hxe]
    exact Ideal.subset_span (Set.mem_range_self _)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on'
      (C := fun s _ => ∀ x : ↥(reesAlgebra I),
        (x : R[X]) = Polynomial.monomial (n + 1 + 1) s →
          x ∈ Ideal.span (Set.range (rees_degree_one I))) ?_ ?_ hr
    · intro m hm a ha x hx
      have hy : rees_homogeneous_element I (n + 1) m hm ∈ Ideal.span (Set.range (rees_degree_one I)) :=
        ih m hm (rees_homogeneous_element I (n + 1) m hm) rfl
      have co_mul_vec_eq_map_of_real_mul_vec : ((rees_homogeneous_element I (n + 1) m hm * rees_degree_one I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
          = Polynomial.monomial (n + 1 + 1) (m * a) := by
        show (Polynomial.monomial (n + 1) m : R[X]) * Polynomial.monomial 1 a
            = Polynomial.monomial (n + 1 + 1) (m * a)
        rw [Polynomial.monomial_mul_monomial]
      have hxe : x = rees_homogeneous_element I (n + 1) m hm * rees_degree_one I ⟨a, ha⟩ :=
        Subtype.ext (hx.trans co_mul_vec_eq_map_of_real_mul_vec.symm)
      rw [hxe]
      exact Ideal.mul_mem_right _ _ hy
    · intro s hs t ht hs' ht' x hx
      have eval2_smul_of_is_homogeneous : s ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact hs
      have htm : t ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact ht
      have hxe : x = rees_homogeneous_element I (n + 1 + 1) s eval2_smul_of_is_homogeneous
          + rees_homogeneous_element I (n + 1 + 1) t htm := by
        refine Subtype.ext ?_
        show (x : R[X]) = Polynomial.monomial (n + 1 + 1) s + Polynomial.monomial (n + 1 + 1) t
        rw [hx]
        exact map_add (Polynomial.monomial (R := R) (n + 1 + 1)) s t
      rw [hxe]
      exact add_mem (hs' _ rfl) (ht' _ rfl)

theorem rees_irrelevant_le_span_degree_one (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (rees_graded_piece I)).toIdeal ≤
      Ideal.span (Set.range (rees_degree_one I)) := by
  intro p hp
  have hp1 : p ∈ HomogeneousIdeal.irrelevant (rees_graded_piece I) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp1
  have hsum : p = ∑ i ∈ (p : R[X]).support, rees_homogeneous_component I p i := rees_eq_sum_components I p
  have h_loc_9348 : (GradedRing.proj (rees_graded_piece I) 0)
        (∑ i ∈ (p : R[X]).support, rees_homogeneous_component I p i)
      = ∑ i ∈ (p : R[X]).support, (GradedRing.proj (rees_graded_piece I) 0) (rees_homogeneous_component I p i) :=
    map_sum (GradedRing.proj (rees_graded_piece I) 0) (fun i => rees_homogeneous_component I p i)
      ((p : R[X]).support)
  have h_mem_901 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (rees_graded_piece I) 0) (rees_homogeneous_component I p i) = 0 := by
    rw [← h_loc_9348, ← hsum]
    exact hp1
  have h_loc_6107 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (rees_graded_piece I) 0) (rees_homogeneous_component I p i)
      = (GradedRing.proj (rees_graded_piece I) 0) (rees_homogeneous_component I p 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h0 => ?_)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne (rees_graded_piece I) (rees_component_mem_graded I p i) hi
    · have hc : (p : R[X]).coeff 0 = 0 :=
        not_not.mp (fun h => h0 (Polynomial.mem_support_iff.mpr h))
      have hz : rees_homogeneous_component I p 0 = 0 := by
        refine Subtype.ext ?_
        show Polynomial.monomial 0 ((p : R[X]).coeff 0) = (0 : R[X])
        rw [hc, map_zero]
      rw [hz, map_zero]
  have h_loc_8439 : rees_homogeneous_component I p 0 = 0 := by
    have h1 : (GradedRing.proj (rees_graded_piece I) 0) (rees_homogeneous_component I p 0) = 0 := by
      rw [← h_loc_6107]
      exact h_mem_901
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (rees_graded_piece I) (rees_component_mem_graded I p 0)] at h1
    exact h1
  rw [hsum]
  refine sum_mem fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h_loc_8439]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact positive_monomial_mem_generator_span I k ((p : R[X]).coeff (k + 1))
      (rees_coeff_mem_ideal_pow I p (k + 1)) (rees_homogeneous_component I p (k + 1))
      (coe_rees_component I p (k + 1))

private theorem exists_monomial_in_adjoin (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ n →
      ∃ x : ↥(reesAlgebra I), x ∈ Algebra.adjoin R (Set.range (rees_degree_one I)) ∧
        (x : R[X]) = Polynomial.monomial n r := by
  intro n
  induction n with
  | zero =>
    intro r _
    refine ⟨algebraMap R ↥(reesAlgebra I) r, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [Polynomial.monomial_zero_left, Polynomial.C_eq_algebraMap]
    rfl
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, hxv⟩ := ih a ha
      refine ⟨x * rees_degree_one I ⟨b, hb⟩,
        mul_mem hx (Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩), ?_⟩
      have hcoe : ((x * rees_degree_one I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X])
          = (x : R[X]) * ((rees_degree_one I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) := rfl
      have hg : ((rees_degree_one I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 b := rfl
      rw [hcoe, hxv, hg, Polynomial.monomial_mul_monomial]
    · rintro u v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
      refine ⟨x + y, add_mem hx hy, ?_⟩
      have h_loc_17658 : ((x + y : ↥(reesAlgebra I)) : R[X]) = (x : R[X]) + (y : R[X]) := rfl
      rw [h_loc_17658, hxv, hyv, map_add]

theorem adjoin_rees_degree_one (I : Ideal R) :
    Algebra.adjoin R (Set.range (rees_degree_one I)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  have com_102 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (rees_coeff_mem_ideal_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    com_102 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ :=
    exists_monomial_in_adjoin I i ((p : R[X]).coeff i)
      (rees_coeff_mem_ideal_pow I p i)
  have hxe : x = (⟨Polynomial.monomial i ((p : R[X]).coeff i),
      reesAlgebra.monomial_mem.mpr (rees_coeff_mem_ideal_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    Subtype.ext hxv
  subst hxe
  exact hx

private theorem exists_positive_monomial_in_span (I : Ideal R) (m : ℕ) (r : R)
    (hr : r ∈ I ^ (m + 1)) :
    ∃ q ∈ Ideal.span (Set.range (rees_degree_one I)), (q : R[X]) = Polynomial.monomial (m + 1) r := by
  rw [pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx a ha
    refine ⟨rees_homogeneous_element I m x hx * rees_degree_one I ⟨a, ha⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)), ?_⟩
    show ((rees_homogeneous_element I m x hx : ↥(reesAlgebra I)) : R[X])
        * ((rees_degree_one I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x * ((⟨a, ha⟩ : ↥I) : R))
    rw [coe_rees_monomial, coe_rees_degree_one, Polynomial.monomial_mul_monomial]
  · rintro x y ⟨qx, h_loc_6467, hx⟩ ⟨h_loc_2896, h_loc_14388, hy⟩
    refine ⟨qx + h_loc_2896, Ideal.add_mem _ h_loc_6467 h_loc_14388, ?_⟩
    show ((qx : ↥(reesAlgebra I)) : R[X]) + ((h_loc_2896 : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x + y)
    rw [hx, hy, map_add]

theorem rees_monomial_mem_span (I : Ideal R) {n : ℕ} (hn : 0 < n) {r : R}
    (hr : r ∈ I ^ n) :
    rees_homogeneous_element I n r hr ∈ Ideal.span (Set.range (rees_degree_one I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q, hq, hcoe⟩ := exists_positive_monomial_in_span I m r hr
  have h_loc_5649 : rees_homogeneous_element I (m + 1) r hr = q :=
    Subtype.ext (by
      show Polynomial.monomial (m + 1) r = (q : R[X])
      exact hcoe.symm)
  rw [h_loc_5649]
  exact hq

noncomputable def rees_degree_one_element (I : Ideal R) (a : ↥I) : ↥(rees_graded_piece I 1) :=
  ⟨rees_degree_one I a, rees_degree_one_mem I a⟩

private theorem rees_generator_add (I : Ideal R) (a b : ↥I) :
    rees_degree_one_element I (a + b) = rees_degree_one_element I a + rees_degree_one_element I b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 1 ((a : R) + (b : R)) : R[X])
      = Polynomial.monomial 1 (a : R) + Polynomial.monomial 1 (b : R)
  rw [map_add]

private theorem rees_generator_smul (I : Ideal R) (r : R) (a : ↥I) :
    rees_degree_one_element I (r • a) = r • rees_degree_one_element I a := by
  have key : (Polynomial.monomial 1 ((r • a : ↥I) : R) : R[X])
      = r • (Polynomial.monomial 1 ((a : ↥I) : R) : R[X]) := by
    simp [Polynomial.smul_monomial]
  exact Subtype.ext (Subtype.ext key)

noncomputable def rees_degree_one_linear (I : Ideal R) : ↥I →ₗ[R] ↥(rees_graded_piece I 1) where
  toFun := rees_degree_one_element I
  map_add' := rees_generator_add I
  map_smul' := fun r a => rees_generator_smul I r a

noncomputable def rees_degree_zero_element (I : Ideal R) (r : R) : ↥(rees_graded_piece I 0) :=
  ⟨rees_homogeneous_element I 0 r (mem_pow_zero I r),
    rees_monomial_mem_graded I (mem_pow_zero I r)⟩

private theorem rees_constant_one (I : Ideal R) : rees_degree_zero_element I 1 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (1 : R) : R[X]) = _
  exact Polynomial.monomial_zero_one

private theorem rees_constant_mul (I : Ideal R) (r s : R) :
    rees_degree_zero_element I (r * s) = rees_degree_zero_element I r * rees_degree_zero_element I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r * s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) * (Polynomial.monomial 0 s : R[X])
  exact (Polynomial.monomial_mul_monomial 0 0 r s).symm

private theorem rees_constant_zero (I : Ideal R) : rees_degree_zero_element I 0 = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (0 : R) : R[X]) = 0
  rw [map_zero]

private theorem rees_constant_add (I : Ideal R) (r s : R) :
    rees_degree_zero_element I (r + s) = rees_degree_zero_element I r + rees_degree_zero_element I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r + s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) + (Polynomial.monomial 0 s : R[X])
  exact map_add (Polynomial.monomial (R := R) 0) r s

noncomputable def rees_degree_zero_map (I : Ideal R) : R →+* ↥(rees_graded_piece I 0) where
  toFun := rees_degree_zero_element I
  map_one' := rees_constant_one I
  map_mul' := rees_constant_mul I
  map_zero' := rees_constant_zero I
  map_add' := rees_constant_add I

@[simp] theorem coe_rees_degree_zero (I : Ideal R) (r : R) :
    ((rees_degree_zero_map I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  show (Polynomial.monomial 0 r : R[X]) = Polynomial.C r
  simp

theorem rees_degree_zero_injective (I : Ideal R) :
    Function.Injective (rees_degree_zero_map I) := by
  intro r s h
  have h1 := congrArg (fun x : ↥(rees_graded_piece I 0) => ((x : ↥(reesAlgebra I)) : R[X])) h
  have h2 : (Polynomial.monomial 0 r : R[X]) = Polynomial.monomial 0 s := h1
  have h3 : (Polynomial.monomial 0 r : R[X]).coeff 0 = (Polynomial.monomial 0 s : R[X]).coeff 0 :=
    congrArg (fun p : R[X] => p.coeff 0) h2
  simpa using h3

theorem rees_degree_zero_surjective (I : Ideal R) :
    Function.Surjective (rees_degree_zero_map I) := by
  rintro ⟨x, hx⟩
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ i, i ≠ 0 → ((x : ↥(reesAlgebra I)) : R[X]).coeff i = 0 :=
    (mem_rees_piece_iff I 0 x).1 hx
  refine ⟨((x : ↥(reesAlgebra I)) : R[X]).coeff 0, Subtype.ext (Subtype.ext ?_)⟩
  show (Polynomial.monomial 0 (((x : ↥(reesAlgebra I)) : R[X]).coeff 0) : R[X])
      = ((x : ↥(reesAlgebra I)) : R[X])
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
    exact (co_mul_vec_eq_map_of_real_mul_vec i hi).symm

theorem rees_degree_zero_bijective (I : Ideal R) :
    Function.Bijective (rees_degree_zero_map I) :=
  ⟨rees_degree_zero_injective I, rees_degree_zero_surjective I⟩

noncomputable def rees_degree_zero_equiv (I : Ideal R) : R ≃+* ↥(rees_graded_piece I 0) :=
  RingEquiv.ofBijective (rees_degree_zero_map I) (rees_degree_zero_bijective I)

@[simp] theorem rees_degree_zero_hom_apply (I : Ideal R) (r : R) :
    rees_degree_zero_equiv I r = rees_degree_zero_map I r := rfl

theorem coe_rees_constant (I : Ideal R) (r : R) :
    ((rees_degree_zero_equiv I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  simp only [rees_degree_zero_hom_apply, coe_rees_degree_zero]

end SchemeGeometry_7
