import P.ModelLiftingPrinciples_M45104

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1 (FixedPairDecomposition laurent_series_condition)
open ArithmeticProducts (QuadraticAlgebraPresentation shift)

private theorem value_smul_of_weighted_homogeneous (p : ℕ → ℂ) (c : ℂ) (y : ℂ⸨X⸩) : value_1 p (c • y) = c * value_1 p y := by
  simp only [value_1, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_finsum]

private theorem nat_degree_plane_polynomial_1 {k d : ℕ} (hk : 0 < k) (v : GaloisEquivariantPlaneData k d) (T : ℂ) : (v.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : PairedCoordinateIndices k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.2)
  have hF : v.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : PairedCoordinateIndices k, C (v.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    simp only [GaloisEquivariantPlaneData.F]
    ring
  rw [hF, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private theorem weighted_scale_eval {k d : ℕ} (κ : ℂ) (v : GaloisEquivariantPlaneData k d) (T : ℂ) (hk : 0 < k) :
    (v.eval_weighted_homogeneous_scale κ).F (κ ^ k * T) = (v.F T).scaleRoots (κ ^ (k + 1)) := by
  ext n
  rw [coeff_scaleRoots, nat_degree_plane_polynomial_1 hk]
  simp only [GaloisEquivariantPlaneData.F, GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow, coeff_C,
    add_mul, sub_mul, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.sum_congr rfl fun p _ => ?_) <;> split_ifs with h
  · simp [h]
  · simp
  · rw [h, Nat.sub_zero]
    ring
  · simp
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le p.2.le
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := Nat.exists_eq_add_of_le p.1.2.2.le
    have hsub : k - p.1.2 = e' := by omega
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (k + 1) * e' = e + k * p.1.1 := by nlinarith
    rw [h, hsub, Nat.sub_eq_of_eq_add' he, ← pow_mul, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    ring
  · simp

private theorem scale_roots_separable_iff {p : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    (p.scaleRoots c).Separable ↔ p.Separable := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_scaleRoots]
  · rw [← nodup_roots_iff_of_splits hp (IsAlgClosed.splits p),
      ← nodup_roots_iff_of_splits (scaleRoots_ne_zero hp c) (IsAlgClosed.splits _), roots_scaleRoots p hc.isUnit,
      Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hc)]

private theorem mem_affine_locus_scale_iff {k d : ℕ} {κ : ℂ} (hκ : κ ≠ 0) (hk : 0 < k) (v : GaloisEquivariantPlaneData k d) (z : ℂ × ℂ) :
    (κ ^ k * z.1, κ ^ (k + 1) * z.2) ∈ (v.eval_weighted_homogeneous_scale κ).has_100 univ ↔ z ∈ v.has_100 univ := by
  have hk₂ := pow_ne_zero (k + 1) hκ
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [mem_univ, true_and]
  rw [weighted_scale_eval κ v _ hk, scale_roots_separable_iff hk₂, IsRoot.def, IsRoot.def, scaleRoots_eval_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ hk₂)]

private theorem coe_smul_1 {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have h : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, HahnSeries.C_mul_eq_smul]

private def ordered_family_ring_equiv {g : ℕ} {C C' : FixedPairDecomposition ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) :
    C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

private theorem coe_ordered_ring_iso {g : ℕ} {C C' : FixedPairDecomposition ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ)
    (y : C.ring) : (ordered_family_ring_equiv h y : ℂ⸨X⸩) = Φ y := rfl

theorem matrix_continuity_of_valuation : prime_congruence_condition_2 := by
  intro e k d n κ u hk
  have hκ : (κ : ℂ) ≠ 0 := κ.ne_zero
  have aev_102 := e.unit_action k d κ u.1 hκ hk
  have h_inj_10 : Function.Injective fun x : ℂ => (κ : ℂ) ^ k * x := mul_right_injective₀ (pow_ne_zero k hκ)
  have h_inj_7 : Function.Injective fun x : ℂ => (κ : ℂ) ^ (k + 1) * x :=
    mul_right_injective₀ (pow_ne_zero (k + 1) hκ)
  have eval_weighted_homogeneous_smul_1 : (u.eval_weighted_homogeneous_scale κ).2 = Prod.map (fun x : ℂ => (κ : ℂ) ^ k * x) (fun x : ℂ => (κ : ℂ) ^ (k + 1) * x) ∘ u.2 :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u.1.eval_weighted_homogeneous_scale κ).RelatedMatrixImages ∧ _ ↔ u.1.RelatedMatrixImages ∧ _
    rw [aev_102.2.1, eval_weighted_homogeneous_smul_1, (Function.Injective.prodMap h_inj_10 h_inj_7).of_comp_iff]
  · change (u.1.eval_weighted_homogeneous_scale κ).Num_100 ∧ _ ↔ u.1.Num_100 ∧ _
    exact and_congr (and_congr aev_102.2.1 aev_102.1)
      (and_congr (forall_congr' fun i => mem_affine_locus_scale_iff hκ hk u.1 (u.2 i)) (h_inj_10.of_comp_iff fun i => (u.2 i).1))
  · intro g M M' Φ a a' b b' hg hM hM' hiso
    have hg' : 2 * g ≤ k + 1 := hg.trans k.le_succ
    have h_loc_11321 := e.bounded_height_interpolation g ℂ M.toFixedPairDecomposition hM.1
    have h_loc_3485 := e.bounded_height_interpolation g ℂ M'.toFixedPairDecomposition hM'.1
    have h_mem_1423 := fun i => ((e.points ℂ g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 M'.toFixedPairDecomposition _ Φ hM'.1 hiso.1
    have huniq : ∀ i p', DifferentialGenericPoint M'.toFixedPairDecomposition p' → (∀ j, M.val i j = value_1 p' (Φ (M.f j))) → p' = M'.val i :=
      fun i p' hp' h => (h_mem_1423 i).1.unique ⟨hp', h⟩ ⟨hM'.2 i, hiso.2 i⟩
    have com_102 : ∀ i, ∀ y ∈ M.ring, value_1 (M.val i) y = value_1 (M'.val i) (Φ y) :=
      fun i => (h_mem_1423 i).2 _ (hM'.2 i) (hiso.2 i)
    have E := (ordered_family_ring_equiv hiso.1).toRingEquiv
    refine ⟨⟨fun h => ⟨?_, fun i j hij => h.2 (funext fun l => by rw [hiso.2 i l, hiso.2 j l, hij])⟩,
      fun h => ⟨?_, fun i j hij => h.2 (huniq i (M'.val j) (hM'.2 j) fun l => by rw [hij]; exact hiso.2 j l).symm⟩⟩,
      fun h_analytic_2 h_arg_5909 hu => ⟨fun φ f hφ hf => ?_, fun i => ?_⟩⟩
    · have := h.1
      exact .of_equiv E
    · have := h.1
      exact .of_equiv E.symm
    · have h_measurable_34 : laurent_series_condition k φ.1 := ((h_loc_11321.2.2.2.1 k hg φ.1).2 ⟨a, hφ⟩).2
      have hfm : laurent_series_condition (k + 1) f.1 := ((h_loc_11321.2.2.2.1 (k + 1) hg' f.1).2 ⟨a', hf⟩).2
      have hb := ((h_loc_3485.2.2.2.1 k hg _).2 ⟨b, rfl⟩).1
      have hb' := ((h_loc_3485.2.2.2.1 (k + 1) hg' _).2 ⟨b', rfl⟩).1
      refine aev_102.2.2 _ _ (ordered_family_ring_equiv hiso.1) φ f ⟨_, hb⟩ ⟨_, hb'⟩ h_measurable_34 hfm (Subtype.ext ?_) (Subtype.ext ?_)
        (hu.1 _ _ rfl rfl)
      · rw [coe_ordered_ring_iso, hφ, h_analytic_2, coe_smul_1]
      · rw [coe_ordered_ring_iso, hf, h_arg_5909, coe_smul_1]
    · have ha := ((h_loc_11321.2.2.2.1 k hg _).2 ⟨a, rfl⟩).1
      have ha' := ((h_loc_11321.2.2.2.1 (k + 1) hg' _).2 ⟨a', rfl⟩).1
      change ((κ : ℂ) ^ k * (u.2 i).1, (κ : ℂ) ^ (k + 1) * (u.2 i).2) = _
      rw [com_102 i _ ha, com_102 i _ ha', h_analytic_2, h_arg_5909, value_smul_of_weighted_homogeneous, value_smul_of_weighted_homogeneous, hu.2 i]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
