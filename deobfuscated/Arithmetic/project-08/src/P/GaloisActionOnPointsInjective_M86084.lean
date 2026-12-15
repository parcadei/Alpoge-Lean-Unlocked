module
public import P.TorsionValue_M53530

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private lemma mem_zmultiples_symm_of_prime_order {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have h_lt_457 : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, h_lt_457, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma mem_nonzero_multiples_iff {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have orbit_height : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, orbit_height⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at orbit_height
    exact h0 orbit_height.symm

open Classical in
private lemma torsion_invariant_eq_of_same_cyclic_group {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : torsion_point_invariant W p Q = torsion_point_invariant W p P := by
  classical
  have h_le_1494 : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (mem_zmultiples_symm_of_prime_order hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [mem_nonzero_multiples_iff hp hQ, mem_nonzero_multiples_iff hp hP, h_le_1494]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl exists_compatible_local_transform
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) exists_compatible_local_transform
  unfold torsion_point_invariant
  congr 2
  rw [← Finset.prod_image (f := fun R => twoCubic_1 W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => twoCubic_1 W (R.xRep 0)) (hinj P hP), himage]

variable {F : Type} [Field F]

open Classical in
private lemma galois_action_x_rep (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) :
    (galois_action_on_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [galois_action_on_points, Affine.Point.map_some]

private lemma galois_two_cubic (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (twoCubic_1 (W.baseChange (AlgebraicClosure F)) x) =
      twoCubic_1 (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [twoCubic_1, WeierstrassCurve.baseChange, map_ofNat]

private lemma galois_fixes_discriminant (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma torsion_invariant_galois_equivariant (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : weierstrass_representation_space W) :
    σ (torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p P) =
      torsion_point_invariant (W.baseChange (AlgebraicClosure F)) p (galois_action_on_points W σ P) := by
  unfold torsion_point_invariant
  rw [map_div₀, map_pow, map_pow, map_prod, galois_fixes_discriminant]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [galois_two_cubic, ← galois_action_x_rep, map_nsmul]

open Classical in
private lemma galois_action_on_points_injective (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (galois_action_on_points W σ) :=
  Affine.Point.map_injective _

open Classical in
theorem galois_curve_condition : torsion_fiber_condition := by
  intro F _ _ W p T _ hp _ hT
  obtain ⟨h_loc_11950, pol_110, h_le_562⟩ := hT
  have key : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (torsion_point_invariant _ p (T 0) + torsion_point_invariant _ p (T 1)) =
          torsion_point_invariant _ p (T 0) + torsion_point_invariant _ p (T 1) ∧
        σ (torsion_point_invariant _ p (T 0) * torsion_point_invariant _ p (T 1)) =
          torsion_point_invariant _ p (T 0) * torsion_point_invariant _ p (T 1) := by
    intro σ
    obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := h_le_562 σ 0
    obtain ⟨derivation_coordinate_eq_sum, hj1⟩ := h_le_562 σ 1
    have h_loc_24133 : ∀ i, addOrderOf (galois_action_on_points W σ (T i)) = p := fun i => by
      rw [addOrderOf_injective (galois_action_on_points W σ) (galois_action_on_points_injective W σ), h_loc_11950]
    have h0 : σ (torsion_point_invariant _ p (T 0)) = torsion_point_invariant _ p (T eventually_eq_of_equal_invariants) := by
      rw [torsion_invariant_galois_equivariant]
      exact torsion_invariant_eq_of_same_cyclic_group _ hp (h_loc_11950 eventually_eq_of_equal_invariants) (h_loc_24133 0) hj0
    have h1 : σ (torsion_point_invariant _ p (T 1)) = torsion_point_invariant _ p (T derivation_coordinate_eq_sum) := by
      rw [torsion_invariant_galois_equivariant]
      exact torsion_invariant_eq_of_same_cyclic_group _ hp (h_loc_11950 derivation_coordinate_eq_sum) (h_loc_24133 1) hj1
    have eva_108 : eventually_eq_of_equal_invariants ≠ derivation_coordinate_eq_sum := by
      rintro rfl
      apply pol_110
      have hA := mem_zmultiples_symm_of_prime_order hp (h_loc_24133 0) (h_loc_11950 eventually_eq_of_equal_invariants) hj0
      have hB : galois_action_on_points W σ (T 1) ∈ AddSubgroup.zmultiples (galois_action_on_points W σ (T 0)) :=
        AddSubgroup.zmultiples_le_of_mem hA hj1
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hB
      rw [← map_zsmul] at hm
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, galois_action_on_points_injective W σ hm⟩
    have hcases : (eventually_eq_of_equal_invariants = 0 ∧ derivation_coordinate_eq_sum = 1) ∨ (eventually_eq_of_equal_invariants = 1 ∧ derivation_coordinate_eq_sum = 0) := by
      fin_cases eventually_eq_of_equal_invariants <;> fin_cases derivation_coordinate_eq_sum <;> simp_all
    rw [map_add, map_mul, h0, h1]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).1
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).2
  exact ⟨x, y, hx, hy⟩

end Corollaries_1
