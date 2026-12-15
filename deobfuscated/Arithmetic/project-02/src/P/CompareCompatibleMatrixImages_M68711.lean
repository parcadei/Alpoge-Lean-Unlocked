module
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.MonomialCount
open MvPolynomial w_arith.V.EffectiveForm_1

section Count
variable {σ : Type} [Fintype σ] {e : ℕ}

private def compare_compatible_matrix_images (v : σ → Fin (e + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i

private theorem exists_bounded_support_index {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H) {a : σ →₀ ℕ} (ha : a ∈ H.support) :
    ∃ v : σ → Fin (e + 1), compare_compatible_matrix_images v = a :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
    Finsupp.ext fun i => by simp [compare_compatible_matrix_images]⟩

private theorem nat_abs_coeff_le_of_unit_torus_bound {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H) (a : σ →₀ ℕ) :
    (H.coeff a).natAbs ≤ 2 ^ e := by
  by_cases ha : a ∈ H.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
  · simp [notMem_support_iff.1 ha]

private theorem bounded_polynomial_ext {H H' : MvPolynomial σ ℤ} (hH : Bounded_1 e H) (h_le_7456 : Bounded_1 e H')
    (h : ∀ v : σ → Fin (e + 1), H.coeff (compare_compatible_matrix_images v) = H'.coeff (compare_compatible_matrix_images v)) : H = H' := by
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := exists_bounded_support_index hH ha
    exact h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := exists_bounded_support_index h_le_7456 ha'
    exact h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem bounded_coeff_mem_interval {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H) (v : σ → Fin (e + 1)) :
    H.coeff (compare_compatible_matrix_images v) ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have := nat_abs_coeff_le_of_unit_torus_bound hH (compare_compatible_matrix_images v)
  exact Finset.mem_Icc.2 (abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this))

private theorem finite_bounded_int_mv_polynomials (σ : Type) [Fintype σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded_1 e H}.Finite :=
  Set.Finite.of_injOn (f := fun H v => H.coeff (compare_compatible_matrix_images v))
    (t := Set.univ.pi fun _ : σ → Fin (e + 1) => (Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) : Set ℤ))
    (fun H hH v _ => bounded_coeff_mem_interval hH v) (fun H hH H' h_le_7456 h => bounded_polynomial_ext hH h_le_7456 (congrFun h))
    (Set.Finite.pi fun _ => Finset.finite_toSet _)

private theorem card_bounded_mvpolynomials_le :
    (finite_bounded_int_mv_polynomials σ e).toFinset.card ≤ (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  calc (finite_bounded_int_mv_polynomials σ e).toFinset.card
      ≤ (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).card := by
        refine Finset.card_le_card_of_injOn (fun H v => H.coeff (compare_compatible_matrix_images v)) (fun H hH => ?_)
          (fun H hH H' h_le_7456 h => ?_)
        · exact Fintype.mem_piFinset.2 fun v => bounded_coeff_mem_interval ((Set.Finite.mem_toFinset (finite_bounded_int_mv_polynomials σ e)).1 hH) v
        · exact bounded_polynomial_ext ((Set.Finite.mem_toFinset (finite_bounded_int_mv_polynomials σ e)).1 hH) ((Set.Finite.mem_toFinset (finite_bounded_int_mv_polynomials σ e)).1 h_le_7456)
            (congrFun h)
    _ = (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Int.card_Icc]
        congr 1
        have h : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
        rw [h]
        omega

end Count

section Roots
variable {τ K : Type} [Fintype τ] [Field K]

private def specialise_1 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  Polynomial.map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom (optionEquivLeft ℤ τ H)

private theorem eval_specialise (y : τ → K) (x : K) (H : MvPolynomial (Option τ) ℤ) :
    (specialise_1 y H).eval x = aeval (fun o : Option τ => o.elim x y) H := by
  have : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom
      (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom).comp (optionEquivLeft ℤ τ).toAlgHom.toRingHom) =
      (aeval fun o : Option τ => o.elim x y).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  exact RingHom.congr_fun this H

private theorem nat_degree_specialise_le (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    (specialise_1 y H).natDegree ≤ H.totalDegree :=
  Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft (p := H)).trans_le (degreeOf_le_totalDegree H none))

private theorem specialise_ne_zero [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0) : specialise_1 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.1 (hy.restrictScalars (RingHom.injective_int (algebraMap ℤ ℚ)))
  exact (Polynomial.map_ne_zero_iff hinj).2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 hH)

end Roots

private theorem period_series_relation {G : ℕ → ℕ} (hG : Num_100 G) {c m : ℕ} (hc : c ≤ m) :
    (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ G^[3] m := by
  set a := G m
  have h1 : (m + 2) ^ (m + 2) ≤ a := hG.2 m
  have hbase : 2 * 2 ^ m + 1 ≤ a := by
    have : 2 ^ (m + 2) ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_left (by omega) _
    have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ m := by positivity
    omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (m + 1) ^ (c + 1) ≤ a :=
    ((Nat.pow_le_pow_right (by omega) (by omega : c + 1 ≤ m + 2)).trans
      (Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) _)).trans h1
  have hm : m ≤ a := ((Nat.le_self_pow (by omega : m + 2 ≠ 0) (m + 2)).trans' (by omega : m ≤ m + 2)).trans h1
  have hpos : 0 < a := by omega
  have homogeneous_component_eq_self_1 : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans' (by omega : b ≤ b + 2)).trans (hG.2 b)
  calc (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ a ^ a * a :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hpos parabolic_lie_automorphism_exp_of_nilpotent_ad)) hm
    _ = a ^ (a + 1) := by rw [pow_succ]
    _ ≤ (a + 2) ^ (a + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G a := hG.2 a
    _ ≤ G (G a) := homogeneous_component_eq_self_1 _
    _ = G^[3] m := rfl

theorem exists_finset_cover_bounded_algebraic_elements {G : ℕ → ℕ} (hG : Num_100 G) {τ K : Type} [Fintype τ] [Field K] [CharZero K]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hτ : Fintype.card τ ≤ m) :
    ∃ S : Finset K, S.card ≤ G^[3] m ∧ ∀ x, Alg_102 m y x → x ∈ S := by
  classical
  set B := (finite_bounded_int_mv_polynomials (Option τ) m).toFinset
  refine ⟨B.biUnion fun H => (specialise_1 y H).roots.toFinset, ?_, ?_⟩
  · calc (B.biUnion fun H => (specialise_1 y H).roots.toFinset).card
        ≤ ∑ H ∈ B, (specialise_1 y H).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ B, m := Finset.sum_le_sum fun H hH =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            ((nat_degree_specialise_le y H).trans ((Set.Finite.mem_toFinset (finite_bounded_int_mv_polynomials (Option τ) m)).1 hH).1))
      _ = B.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * 2 ^ m + 1) ^ (m + 1) ^ (Fintype.card τ + 1) * m := by
          refine Nat.mul_le_mul_right _ ?_
          simpa [Fintype.card_option] using card_bounded_mvpolynomials_le (σ := Option τ) (e := m)
      _ ≤ G^[3] m := period_series_relation hG hτ
  · rintro x ⟨H, eva_108, hb, exi_115⟩
    refine Finset.mem_biUnion.2 ⟨H, (Set.Finite.mem_toFinset (finite_bounded_int_mv_polynomials (Option τ) m)).2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialise_ne_zero hy eva_108), Polynomial.IsRoot,
      eval_specialise]
    exact exi_115

end Corollaries_1.LogCotangent_1.MonomialCount
