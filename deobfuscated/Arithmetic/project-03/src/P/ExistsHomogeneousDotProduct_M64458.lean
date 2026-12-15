module
public import P.FiniteIndexData_M81242
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)

namespace integral_span_lift

variable {K : Type} [Field K]

section Simple

variable {R : Type} [CommRing R] [Algebra R K]

def exists_homogeneous_dot_product {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) : Polynomial K :=
  (optionEquivLeft R β P).map (aeval y : MvPolynomial β R →ₐ[R] K).toRingHom

theorem eval_option_specialization {β : Type} (y : β → K) (x : K) (P : MvPolynomial (Option β) R) :
    (exists_homogeneous_dot_product y P).eval x = aeval (fun o : Option β => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_homogeneous_dot_product]
  | add p q hp hq => simp_all [exists_homogeneous_dot_product]
  | mul_X p n hp => cases n <;> simp_all [exists_homogeneous_dot_product]

theorem pderiv_homogeneous_representation {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) :
    exists_homogeneous_dot_product y (pderiv none P) = (exists_homogeneous_dot_product y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_homogeneous_dot_product]
  | add p q hp hq => simp_all [exists_homogeneous_dot_product]
  | mul_X p n hp => cases n <;> simp_all [exists_homogeneous_dot_product, Derivation.leibniz] <;> ring

theorem exists_polynomial_of_sized [CharZero K] {β : Type} (y : β → K) (hinj : Function.Injective (aeval y : MvPolynomial β R →ₐ[R] K))
    {x : K} {P : MvPolynomial (Option β) R} (hP : P ≠ 0) (hPx : aeval (fun o : Option β => o.elim x y) P = 0) :
    ∃ m, 0 < m ∧ m ≤ P.totalDegree ∧ aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m - 1] P) = 0 ∧
      aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m] P) ≠ 0 := by
  set q := exists_homogeneous_dot_product y P with hq
  have tan_101 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP)
  have scaled_root_bound : q.IsRoot x := by rw [Polynomial.IsRoot, hq, eval_option_specialization]; exact hPx
  set m := q.rootMultiplicity x with h_arg_5314
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos tan_101).mpr scaled_root_bound
  have eva_108 : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [h_arg_5314, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x tan_101)
  have exists_homogeneous_specialization : m ≤ P.totalDegree := by
    have exists_weighted_homogeneous_monic_relation : m ≤ q.natDegree := by
      by_contra h
      exact eva_108 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine exists_weighted_homogeneous_monic_relation.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree P none
  have h_loc_11490 : ∀ k, exists_homogeneous_dot_product y ((pderiv none)^[k] P) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderiv_homogeneous_representation, ih]
  refine ⟨m, hm, exists_homogeneous_specialization, ?_, ?_⟩
  · rw [← eval_option_specialization, h_loc_11490]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← eval_option_specialization, h_loc_11490]
    exact eva_108

theorem place_aeval {F : Type} [Field F] (z : FieldValuedPoint K F) {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A)
    (p : MvPolynomial ι ℤ) : z.val (aeval w p) = aeval (fun i => z.val (w i)) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = (aeval w' p : z.A) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, w']
  have com_102 : ∀ u : z.A, z.val u = z.φ u := fun u => by simp [FieldValuedPoint.val, u.2]
  have h3 : z.φ (aeval w' p) = aeval (fun i => z.φ (w' i)) p := by
    simpa using AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) w' z.φ.toIntAlgHom) p
  rw [h1, com_102, h3]
  exact congrArg (fun v => aeval v p) (funext fun i => (com_102 (w' i)).symm)

end Simple

variable [CharZero K]

theorem transcendence_basis_over_bot {ι : Type} {v : ι → K} (wed_100 : IsTranscendenceBasis ℚ v) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp wed_100

theorem exists_integral_trace_denominator (h_loc_6143 : number_field_arithmetic_condition_7) {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {ι : Type} [DecidableEq ι]
    {y : ι → K} (hy : AlgebraicIndependent ℚ y) (b : ι) :
    ∃ d : Derivation ℚ K K, ∀ c, d (y c) = if c = b then 1 else 0 := by
  classical
  obtain ⟨t, field_condition_of_dehomogenization_1, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range y) hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq hT)
  obtain ⟨D, -, h_loc_10976⟩ := h_loc_6143 K ⊥ s _ (transcendence_basis_over_bot (ht.comp_equiv e.symm))
  refine ⟨D (e ⟨y b, field_condition_of_dehomogenization_1 ⟨b, rfl⟩⟩), fun c => ?_⟩
  have h := h_loc_10976 (e ⟨y b, field_condition_of_dehomogenization_1 ⟨b, rfl⟩⟩) (e ⟨y c, field_condition_of_dehomogenization_1 ⟨c, rfl⟩⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hbc : e ⟨y b, field_condition_of_dehomogenization_1 ⟨b, rfl⟩⟩ ≠ e ⟨y c, field_condition_of_dehomogenization_1 ⟨c, rfl⟩⟩ := fun hbc =>
      hcb (hy.injective (congrArg Subtype.val (e.injective hbc))).symm
    simp [hbc, hcb]

theorem elliptic_relation_descent {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {β : Type} [Fintype β]
    {y : β → K} (hy : AlgebraicIndependent ℚ y) : Fintype.card β ≤ s := by
  have h := hy.cardinalMk_le_trdeg
  rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h
  exact_mod_cast h

theorem derivation_mv_polynomial_aeval {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (x : ι → K)
    (p : MvPolynomial ι ℚ) : D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]


theorem exists_independent_subset_with_algebraic_element {ι : Type} [Fintype ι] (z : ι → K) (hz : ¬ AlgebraicIndependent ℚ z) :
    ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧ IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra trace_bound_of_entry_bounds
  have h_mem_1598 : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, trace_bound_of_entry_bounds⟩
  have := hmax _ h_mem_1598
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem polynomial_size_bounds_mono_2 {n n' : ℕ} (h : n ≤ n') : size n ≤ size n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_add_two (n : ℕ) : size (n + 2) = size n ^ 4 := by
  simp only [size, pow_add, ← pow_mul]
  norm_num

theorem projective_point_field_condition_mono_1 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b') (hP : projective_point_field_condition X b P) :
    projective_point_field_condition X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem iterate_pderiv_degree_height_bound {X n k : ℕ} {σ : Type} (i : σ) {P : MvPolynomial σ ℤ} (hX : 2 ≤ X)
    (hP : projective_point_field_condition X (size n) P) (hk : k ≤ size n) : projective_point_field_condition X (size (n + 2)) ((pderiv i)^[k] P) := by
  rw [size_add_two]
  set b := size n
  have h_loc_11490 : ∀ j, ((pderiv i)^[j] P).totalDegree ≤ b ∧ coefficient_height ((pderiv i)^[j] P) ≤ b ^ j * X ^ b := by
    intro j
    induction j with
    | zero => exact ⟨hP.1, by simpa using hP.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.total_degree_pderiv_le_of_le_succ _ i).trans ih.1,
        (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_pderiv_le _ i).trans ?_⟩
      calc _ ≤ b * (b ^ j * X ^ b) := Nat.mul_le_mul ih.1 ih.2
        _ = b ^ (j + 1) * X ^ b := by ring
  have hb2 : 2 ≤ b := Nat.one_lt_two_pow (by positivity)
  have h_le_7290 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have h_ne_zero_1195 : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
  have h_loc_15306 : b * b + b ≤ b ^ 4 := by
    have h4 : b ^ 4 = (b * b) * (b * b) := by ring
    have h_loc_5346 : 2 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨(h_loc_11490 k).1.trans (by omega), (h_loc_11490 k).2.trans ?_⟩
  calc b ^ k * X ^ b ≤ (X ^ b) ^ b * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left h_le_7290 k).trans (Nat.pow_le_pow_right (by positivity) hk))
    _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ X ^ (b ^ 4) := Nat.pow_le_pow_right (by omega) h_loc_15306

end integral_span_lift

open integral_span_lift in
theorem polynomial_jet_space_of_integrality_conditions : integral_span_lift := by
  intro h_loc_6143 h_loc_10313 h_loc_1609 F _ _ 𝒢 β _ y
  classical
  have hrep := (h_loc_1609 F 𝒢 0 0 0).2.2.1
  refine ⟨⟨fun hy => ?_, fun coefficient_linear_map_3 => ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (y c) = 0 := fun i => by simpa using congrFun hg i
    obtain ⟨d, hd⟩ := exists_integral_trace_denominator h_loc_6143 𝒢.basis hy b
    have hdy : ∀ c, d (y c) = ∑ i, d (𝒢.T i) * 𝒢.D i (y c) := fun c => by
      conv_lhs => rw [hrep d]
      simp
    calc g b = ∑ c, g c * d (y c) := by simp [hd]
      _ = ∑ c, ∑ i, g c * (d (𝒢.T i) * 𝒢.D i (y c)) := by simp_rw [hdy, Finset.mul_sum]
      _ = ∑ i, d (𝒢.T i) * ∑ c, g c * 𝒢.D i (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by simp [hgi]
  · by_contra h_linIndep_45
    obtain ⟨S, i₀, hi₀, hS, halg⟩ := exists_independent_subset_with_algebraic_element y h_linIndep_45
    set distinguished_filtration : S → 𝒢.K := fun s => y s
    set w : Option S → 𝒢.K := fun o => o.elim (y i₀) distinguished_filtration
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      change ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (y i₀) distinguished_filtration)
      rw [AlgebraicIndependent.option_iff_transcendental (x := distinguished_filtration) hS (y i₀), Transcendental, not_not]
      have hr : Set.range distinguished_filtration = y '' S := (Set.image_eq_range _ _).symm
      rw [hr]
      exact halg
    simp only [algebraicIndependent_iff, not_forall] at hnot
    obtain ⟨P, hPz, hP0⟩ := hnot
    obtain ⟨m, hm0, -, hQ, hQ'⟩ := exists_polynomial_of_sized distinguished_filtration (algebraicIndependent_iff_injective_aeval.mp hS) hP0 hPz
    set Q := (pderiv none)^[m - 1] P
    have h_ne_zero_353 : aeval w (pderiv none Q) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      exact hQ'
    set f : Option S → β := fun o => o.elim i₀ Subtype.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
      · rfl
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs') hi₀
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs) hi₀
      · simp only [f, Option.elim_some] at h
        subst h
        rfl
    have hyf : ∀ o, y (f o) = w o := by rintro (_ | _) <;> rfl
    have hcomp := Fintype.linearIndependent_iff.mp (coefficient_linear_map_3.comp f hf) (fun o => aeval w (pderiv o Q)) (by
      funext i
      have h := derivation_mv_polynomial_aeval (𝒢.D i) w Q
      rw [hQ, map_zero] at h
      simpa [hyf, mul_comm] using h.symm) none
    exact h_ne_zero_353 hcomp
  · intro a X L f h_arg_11099 hy hyR hfR h_loc_5765
    obtain ⟨hsa, h_ne_zero_72, hX, hH⟩ := h_arg_11099
    have hcard : Fintype.card β ≤ 𝒢.s := elliptic_relation_descent 𝒢.basis hy
    have h_le_910 : Fintype.card β ≤ 2 ^ a := (hcard.trans hsa).trans a.lt_two_pow_self.le
    have h_le_8598 : Fintype.card (Option β) ≤ 2 ^ a := by
      rw [Fintype.card_option]
      have := Nat.lt_two_pow_self (n := a)
      have h2 : a + 1 ≤ 2 ^ a := this
      omega
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f := by
      by_contra trace_bound_of_entry_bounds
      have hind : AlgebraicIndependent ℚ (fun o : Option β => o.elim f y) :=
        (hy.option_iff_transcendental f).mpr trace_bound_of_entry_bounds
      obtain ⟨d, hd⟩ := exists_integral_trace_denominator h_loc_6143 𝒢.basis hind none
      have h1 := hd none
      have h0 := h_loc_5765 d fun b => by simpa using hd (some b)
      simp only [Option.elim_none, ite_true] at h1
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨P, hP0, hPs, hPz⟩ := (h_loc_10313 a X L 𝒢.s 𝒢.K β 𝒢.T y 𝒢.basis hsa h_ne_zero_72 hX h_le_910
      fun l => (hyR l).2).2 f hfR.2 hy halg
    have hinj : Function.Injective (aeval y : MvPolynomial β ℤ →ₐ[ℤ] 𝒢.K) :=
      algebraicIndependent_iff_injective_aeval.mp (hy.restrictScalars (K := ℚ) Int.cast_injective)
    obtain ⟨m, hm0, h_le_3771, hQ, hQ'⟩ := exists_polynomial_of_sized y hinj hP0 hPz
    have hb : m ≤ size (L + submodule_dimension_bound_of_span a 1) := h_le_3771.trans hPs.1
    have h_loc_20402 := iterate_pderiv_degree_height_bound none hX hPs (k := m - 1) (by omega)
    have eval2_smul_of_is_homogeneous := iterate_pderiv_degree_height_bound none hX hPs hb
    have hc : 2 * submodule_dimension_bound_of_span a 1 + 3 ≤ submodule_dimension_bound_of_span a 2 := by
      have h1 : 1000 ≤ submodule_dimension_bound_of_span a 1 := by
        show 1000 ≤ (1000 * (a + 1)) ^ 1
        rw [pow_one]
        omega
      have h2 : submodule_dimension_bound_of_span a 2 = submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 := by
        show (1000 * (a + 1)) ^ 2 = (1000 * (a + 1)) ^ 1 * (1000 * (a + 1)) ^ 1
        ring
      have h3 : 1000 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 := Nat.mul_le_mul_right _ h1
      omega
    have hc0 : submodule_dimension_bound_of_span a 0 = 1 := pow_zero _
    refine ⟨(pderiv none)^[m - 1] P, projective_point_field_condition_mono_1 (by omega) (polynomial_size_bounds_mono_2 (by omega)) h_loc_20402, hQ, ?_⟩
    set w : Option β → 𝒢.K := fun o => o.elim f y
    set L₂ := L + submodule_dimension_bound_of_span a 1 + 2
    have hw : ∀ o, 𝒢.EquivariantDomainMap X L₂ (w o) := by
      rintro (_ | b)
      · exact (h_loc_1609 F 𝒢 a X L).1 X L₂ f (by omega) le_rfl (by omega) hfR
      · exact (h_loc_1609 F 𝒢 a X L).1 X L₂ (y b) (by omega) le_rfl (by omega) (hyR b)
    have h_le_663 : 𝒢.EquivariantDomainMap X (L₂ + submodule_dimension_bound_of_span a 1) (aeval w ((pderiv none)^[m] P)) :=
      (h_loc_1609 F 𝒢 a X L₂).2.2.2.1 (Option β) w _ hsa (by omega) hX h_le_8598 hw eval2_smul_of_is_homogeneous
    have h_loc_13445 : 𝒢.ArithmeticScaleConditions a X (L₂ + submodule_dimension_bound_of_span a 1) 0 :=
      ⟨hsa, by omega, hX, fun H h_ne_zero_173 hHs => hH H h_ne_zero_173 (projective_point_field_condition_mono_1 (by omega) (polynomial_size_bounds_mono_2 (by omega)) hHs)⟩
    have wed_100 := ((h_loc_1609 F 𝒢 a X (L₂ + submodule_dimension_bound_of_span a 1)).2.2.2.2.1 _ h_loc_13445 h_le_663).1 hQ'
    rw [place_aeval 𝒢.z w fun o => (hw o).1] at wed_100
    rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    exact wed_100

end w_arith.V.number_field_polynomial_2
