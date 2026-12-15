module
public import P.PullbackAsymptoticBound_M00868

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion

open Polynomial IntermediateField

namespace critical_point_count_bound

theorem nat_degree_det_le_card_mul {R : Type*} [CommRing R] {k n : ℕ} (M : Matrix (Fin k) (Fin k) R[X])
    (h : ∀ i j, (M i j).natDegree ≤ n) : M.det.natDegree ≤ k * n := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have height_bound_prod : (∏ i, M (σ i) i).natDegree ≤ k * n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => h _ _
      _ = k * n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using height_bound_prod
  · simpa using height_bound_prod

theorem sylvester_entry_degree {R : Type*} [CommRing R] {f g : R[X][X]} {n : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ n) (hg : ∀ i, (g.coeff i).natDegree ≤ n) (m d : ℕ)
    (i j : Fin (m + d)) : (sylvester f g m d i j).natDegree ≤ n := by
  induction j using Fin.addCases with
  | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs <;> simp [hg]
  | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs <;> simp [hf]

theorem nat_degree_coeff_derivative_le {R : Type*} [CommRing R] {G : R[X][X]} {n : ℕ}
    (hG : ∀ i, (G.coeff i).natDegree ≤ n) (i : ℕ) : ((derivative G).coeff i).natDegree ≤ n := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : R[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hG _

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem map_aeval_simple_generator (t : K) (p : F[X]) :
    algebraMap F⟮t⟯ K (aeval (AdjoinSimple.gen F t) p) = aeval t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem aeval_injective_of_transcendental_1 {t : K} (ht : Transcendental F t) :
    Function.Injective (aeval (R := F) (AdjoinSimple.gen F t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp ht
  simpa [map_aeval_simple_generator] using congrArg (algebraMap F⟮t⟯ K) hpq

theorem separable_of_integral_projective_family [CharZero F] {G : F[X][X]} {t y : K} (hG : Corollaries_1.Curves_1.IntegralProjectiveFamily G t y) :
    (G.map (aeval (AdjoinSimple.gen F t)).toRingHom).Separable := by
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := aeval_injective_of_transcendental_1 hG.transcendental
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have scaled_root_bound : aeval y (G.map φ) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hG.root using 2
    exact RingHom.ext fun p => map_aeval_simple_generator t p
  have eva_108 : G.map φ ≠ 0 := by
    intro h
    have := hG.natDegree_pos
    rw [← natDegree_map_eq_of_injective hinj, h, natDegree_zero] at this
    exact lt_irrefl _ this
  have hint : IsIntegral F⟮t⟯ y := IsAlgebraic.isIntegral ⟨_, eva_108, scaled_root_bound⟩
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have exists_weighted_homogeneous_monic_relation : (minpoly F⟮t⟯ y).natDegree = (G.map φ).natDegree := by
    rw [← adjoin.finrank hint, htop, finrank_top', natDegree_map_eq_of_injective hinj, hG.natDegree_eq]
  obtain ⟨q, hq⟩ := minpoly.dvd F⟮t⟯ y scaled_root_bound
  have tan_101 : q ≠ 0 := by
    rintro rfl
    exact eva_108 (by simpa using hq)
  have h_loc_14663 : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) tan_101] at this
    omega
  have hc : q.coeff 0 ≠ 0 := by
    intro h
    exact tan_101 (by rw [eq_C_of_natDegree_eq_zero h_loc_14663, h, map_zero])
  rw [hq, eq_C_of_natDegree_eq_zero h_loc_14663, Separable, derivative_mul, derivative_C, mul_zero, add_zero,
    isCoprime_mul_unit_right (isUnit_C.mpr (Ne.isUnit hc))]
  exact (minpoly.irreducible hint).separable

theorem specialized_resultant_ne_zero [CharZero F] {G : F[X][X]} {t y : K} (hG : Corollaries_1.Curves_1.IntegralProjectiveFamily G t y) :
    G.resultant (derivative G) ≠ 0 := by
  intro h
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := aeval_injective_of_transcendental_1 hG.transcendental
  have := resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree φ
  rw [h, map_zero, ← natDegree_map_eq_of_injective hinj G,
    ← natDegree_map_eq_of_injective hinj (derivative G), ← derivative_map] at this
  exact Polynomial.resultant_ne_zero _ _ (separable_of_integral_projective_family hG) this

theorem eval_resultant_eq_zero_of_common_root {G : F[X][X]} (hm : G.natDegree ≠ 0) {a b : F} (h₁ : G.evalEval a b = 0)
    (h₂ : (derivative G).evalEval a b = 0) : (G.resultant (derivative G)).eval a = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ :=
    exists_mul_add_mul_eq_C_resultant G (derivative G) le_rfl le_rfl (Or.inl hm)
  have := congrArg (evalEval a b) hpq
  simp only [evalEval, eval_add, eval_mul, eval_C] at this h₁ h₂
  rw [← this, h₁, h₂, zero_mul, zero_mul, add_zero]

theorem eval_map_eval_eq_eval_eval (G : F[X][X]) (a b : F) : (G.map (evalRingHom a)).eval b = G.evalEval a b := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp [evalEval]

theorem characteristic_locus_eval_ne_zero {G : F[X][X]} (hprim : G.IsPrimitive) (a : F) :
    G.map (evalRingHom a) ≠ 0 := by
  intro h
  have hdvd : C (X - C a) ∣ G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [dvd_iff_isRoot]
    simpa [coeff_map] using congrArg (coeff · i) h
  exact not_isUnit_X_sub_C a (hprim _ hdvd)

end critical_point_count_bound

open critical_point_count_bound in
theorem critical_point_bound_holds : critical_point_count_bound := by
  intro F K _ _ _ _ G t y n hG exists_weighted_homogeneous_monic_relation hprim
  classical
  set R := G.resultant (derivative G)
  have hR : R ≠ 0 := specialized_resultant_ne_zero hG
  have hm := hG.natDegree_pos
  have hmn : G.natDegree ≤ n := exists_weighted_homogeneous_monic_relation.1
  have h_loc_23105 : R.natDegree ≤ (2 * n - 1) * n := by
    have hd : (derivative G).natDegree ≤ G.natDegree - 1 := natDegree_derivative_le G
    calc R.natDegree ≤ (G.natDegree + (derivative G).natDegree) * n :=
          nat_degree_det_le_card_mul _ (sylvester_entry_degree exists_weighted_homogeneous_monic_relation.2 (nat_degree_coeff_derivative_le exists_weighted_homogeneous_monic_relation.2) _ _)
      _ ≤ (2 * n - 1) * n := Nat.mul_le_mul_right _ (by omega)
  set T : Finset (F × F) := R.roots.toFinset.biUnion fun a =>
    (G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)
  have hsub : {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0} ⊆ (T : Set (F × F)) := by
    rintro ⟨a, b⟩ ⟨h₁, h₂⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨a, ?_, Finset.mem_image.2 ⟨b, ?_, rfl⟩⟩
    · rw [Multiset.mem_toFinset, mem_roots hR]
      exact eval_resultant_eq_zero_of_common_root hm.ne' h₁ h₂
    · rw [Multiset.mem_toFinset, mem_roots (characteristic_locus_eval_ne_zero hprim a), IsRoot, eval_map_eval_eq_eval_eval]
      exact h₁
  have hcard : T.card ≤ n ^ 2 * (2 * n - 1) := by
    calc T.card ≤ ∑ a ∈ R.roots.toFinset, ((G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ R.roots.toFinset, n := Finset.sum_le_sum fun a _ => Finset.card_image_le.trans
          ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hmn)))
      _ = R.roots.toFinset.card * n := by simp
      _ ≤ R.natDegree * n := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
      _ ≤ (2 * n - 1) * n * n := Nat.mul_le_mul_right _ h_loc_23105
      _ = n ^ 2 * (2 * n - 1) := by ring
  calc _ ≤ (T : Set (F × F)).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) := by exact_mod_cast hcard
    _ = _ := by push_cast [ENat.natCast_sub]; rfl

end w_arith.tower_pairing_criterion
