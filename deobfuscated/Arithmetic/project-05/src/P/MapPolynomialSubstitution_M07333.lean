module
public import P.AlgebraicIndependentIffRat_M57073

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace valued_point_condition
theorem root_mem_of_unit_leading_coeff {L : Type} [Field L] (O : ValuationSubring L) (p : Polynomial L)
    (hp : ∀ k, p.coeff k ∈ O) (hl : p.leadingCoeff⁻¹ ∈ O) (h0 : p.leadingCoeff ≠ 0) {z : L} (hz : p.eval z = 0) : z ∈ O := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial O, q.map (algebraMap O L) = p :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  have hqz : Polynomial.aeval z q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]
    exact hz
  have hint := isIntegral_leadingCoeff_smul q z hqz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hlc : (q.leadingCoeff : L) = p.leadingCoeff := by
    rw [← hq, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  have hzeq : z = p.leadingCoeff⁻¹ * (w : L) := by
    have : (w : L) = q.leadingCoeff • z := hw
    rw [this, Algebra.smul_def]
    change z = p.leadingCoeff⁻¹ * ((q.leadingCoeff : L) * z)
    rw [hlc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [hzeq]
  exact O.mul_mem _ _ hl w.2

theorem map_polynomial_substitution {A B σ : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem exceptional_algebra_map {S : SmoothHomogeneousPresentation} (τ : S.E ≃ₐ[S.k] S.E) {m : ℕ} {e : S.E}
    (h : Exceptional_1 m fun _ : Unit => e) : Exceptional_1 m fun _ : Unit => τ e := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := map_polynomial_substitution (τ : S.E →+* S.E) (fun _ : Unit => e) H
  rw [hz, map_zero] at h1
  exact h1.symm

private theorem exists_small_exceptional_set {E : Type} [Field E] [CharZero E] {m : ℕ} {H : MvPolynomial Unit ℤ}
    (hH : H ≠ 0) (hb : Bounded_1 m H) :
    ∃ Z : Finset E, Z.card ≤ m ∧ ∀ e : E, aeval (fun _ : Unit => e) H = 0 → e ∈ Z := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have exi_115 : ∀ e : E, aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
    intro e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm
  have hp0 : p ≠ 0 := fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h))
  have exists_weighted_homogeneous_monic_relation : p.natDegree ≤ m := by
    have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
      rw [hp]
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
          MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
        MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
    rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  set q := p.map (Int.castRingHom E)
  have tan_101 : q ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom E).injective_int).2 hp0
  refine ⟨q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans
    (Polynomial.natDegree_map_le.trans exists_weighted_homogeneous_monic_relation)), fun e he => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots tan_101, Polynomial.IsRoot, Polynomial.eval_map, ← algebraMap_int_eq,
    ← Polynomial.aeval_def, ← exi_115]
  exact he

theorem torsion_orbit_filtration_condition {S : SmoothHomogeneousPresentation} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) {s : S.G.FieldValuedPoint S.E} {distinguished_filtration : Fin (S.r + 1) → S.E} (hs : s.BaseChangeCompatibility distinguished_filtration)
    {m : ℕ} (uniform_points_of_torsion_orbit_sum : ∀ l, Exceptional_1 m fun _ : Unit => distinguished_filtration l) (h_loc_18639 : Fin (S.r + 1))
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) {d : ℕ} (hd : ∀ l, (R l).natDegree ≤ d)
    (trace_bound_of_entry_bounds : ∀ τ : S.E ≃ₐ[S.k] S.E, ∃ x, (P - S.const Ω (S.arithmeticAction_1 τ s)).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧
      ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ U : Finset (Fin (S.r + 1) → Ω), U.card ≤ m ^ (S.r + 1) * d ^ (S.r + 1) ∧
      ∀ (τ : S.E ≃ₐ[S.k] S.E) (y : Fin (S.r + 1) → Ω),
        (∀ x, (P - S.const Ω (S.arithmeticAction_1 τ s)).BaseChangeCompatibility x → x h_loc_18639 = 1 → ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) →
        y ∈ U := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose H h_ne_zero_173 h_loc_24104 h_loc_9833 using uniform_points_of_torsion_orbit_sum
  choose integral_matrix_candidates hZc h_exists_100 using fun l => exists_small_exceptional_set (E := S.E) (h_ne_zero_173 l) (h_loc_24104 l)
  choose x hx hxo hxl using trace_bound_of_entry_bounds
  let Y : (Fin (S.r + 1) → S.E) → Finset (Fin (S.r + 1) → Ω) := fun z =>
    if h : ∃ τ : S.E ≃ₐ[S.k] S.E, (fun l => τ (distinguished_filtration l)) = z then
      Fintype.piFinset fun l => ((R l).map (aeval (x (Classical.choose h))).toRingHom).roots.toFinset
    else ∅
  refine ⟨(Fintype.piFinset integral_matrix_candidates).biUnion Y, Finset.card_biUnion_le.trans ?_, fun τ y scaled_root_bound => ?_⟩
  · have hY : ∀ z, (Y z).card ≤ d ^ (S.r + 1) := fun z => by
      simp only [Y]
      split_ifs with h
      · rw [Fintype.card_piFinset]
        calc ∏ l, _ ≤ ∏ _l : Fin (S.r + 1), d := Finset.prod_le_prod' fun l _ =>
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                (Polynomial.natDegree_map_le.trans (hd l)))
          _ = d ^ (S.r + 1) := by simp
      · simp
    have int_109 : (Fintype.piFinset integral_matrix_candidates).card ≤ m ^ (S.r + 1) := by
      rw [Fintype.card_piFinset]
      calc ∏ l, (integral_matrix_candidates l).card ≤ ∏ _l : Fin (S.r + 1), m := Finset.prod_le_prod' fun l _ => hZc l
        _ = m ^ (S.r + 1) := by simp
    calc ∑ z ∈ Fintype.piFinset integral_matrix_candidates, (Y z).card ≤ ∑ _z ∈ Fintype.piFinset integral_matrix_candidates, d ^ (S.r + 1) :=
          Finset.sum_le_sum fun z _ => hY z
      _ = (Fintype.piFinset integral_matrix_candidates).card * d ^ (S.r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ (S.r + 1) * d ^ (S.r + 1) := Nat.mul_le_mul_right _ int_109
  · have hz : (fun l => τ (distinguished_filtration l)) ∈ Fintype.piFinset integral_matrix_candidates := Fintype.mem_piFinset.2 fun l => h_exists_100 l _ (by
      have h1 := map_polynomial_substitution (τ : S.E →+* S.E) (fun _ : Unit => distinguished_filtration l) (H l)
      rw [h_loc_9833 l, map_zero] at h1
      exact h1.symm)
    refine Finset.mem_biUnion.2 ⟨_, hz, ?_⟩
    have h : ∃ τ' : S.E ≃ₐ[S.k] S.E, (fun l => τ' (distinguished_filtration l)) = fun l => τ (distinguished_filtration l) := ⟨τ, rfl⟩
    simp only [Y, dif_pos h]
    have hτ' : S.arithmeticAction_1 (Classical.choose h) s = S.arithmeticAction_1 τ s := by
      have h1 : (S.arithmeticAction_1 (Classical.choose h) s).BaseChangeCompatibility fun l => (Classical.choose h) (distinguished_filtration l) :=
        S.G.base_change_compatibility_map S.homogeneous _ hs
      rw [Classical.choose_spec h] at h1
      exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext h1 (S.G.base_change_compatibility_map S.homogeneous _ hs)
    rw [Fintype.mem_piFinset]
    intro l
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (x (Classical.choose h))).toRingHom
      (hxl (Classical.choose h) l)
    have eva_108 : (R l).map (aeval (x (Classical.choose h))).toRingHom ≠ 0 := fun h0 =>
      hxl (Classical.choose h) l (by rw [h0, Polynomial.leadingCoeff_zero] at hlm; exact hlm.symm)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots eva_108, Polynomial.IsRoot, Polynomial.eval_map]
    have hx' := hx (Classical.choose h)
    rw [hτ'] at hx'
    exact scaled_root_bound _ hx' (hxo _) l

theorem iterate_product_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g r : ℕ} (hr : r + 1 ≤ g) :
    (G^[4] g) ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G^[20] g := by
  set M := G^[4] g with h_arg_5284
  have h_le_8841 : g ≤ M := hG.le_iterate_of_growth 4 g
  have h2 : G^[2] g ≤ M := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have hM : M ^ (r + 1) ≤ G M :=
    ((Nat.pow_le_pow_left (by omega : M ≤ M + 2) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 M)
  have h5 : G M = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  calc M ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G M * G M := Nat.mul_le_mul hM ((Nat.pow_le_pow_left h2 _).trans hM)
    _ ≤ (G M + 2) ^ 2 := by nlinarith
    _ ≤ (G M + 2) ^ (G M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G M) := hG.2 _
    _ = G^[6] g := by rw [h5, ← Function.iterate_succ_apply' G 5 g]
    _ ≤ G^[20] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl

end valued_point_condition

end Corollaries_1.LogCotangent_1
