import Mathlib
import P.IsCurveFunctionField_M20694
import P.LocalFactorCongruence_M08580
import P.CardCommonZerosLeOfNotDvd_M94823

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial Height

namespace C.Siegel_1

variable {L : Type} [Field L]

open Classical in
noncomputable def exists_ring_hom_extension_of_integral_2 {κ : Type} (S : Finset κ) (c : S → L) : κ → L :=
  fun j => if h : j ∈ S then c ⟨j, h⟩ else 0

theorem dot_product_extend_zero {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) (r : κ → L) :
    r ⬝ᵥ exists_ring_hom_extension_of_integral_2 S c = (fun j : S => r j) ⬝ᵥ c := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [exists_ring_hom_extension_of_integral_2, hj]),
    ← Finset.sum_attach S, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [exists_ring_hom_extension_of_integral_2, j.2]

theorem log_height_extend_zero [NumberField L] {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) :
    logHeight (exists_ring_hom_extension_of_integral_2 S c) = logHeight c := by
  classical
  have h : exists_ring_hom_extension_of_integral_2 S c ∘ Equiv.sumCompl (fun j => j ∈ S) = Sum.elim c (0 : {j // ¬ j ∈ S} → L) := by
    funext x
    cases x with
    | inl j => simp [exists_ring_hom_extension_of_integral_2, j.2]
    | inr j => simp [exists_ring_hom_extension_of_integral_2, j.2]
  rw [← logHeight_comp_equiv (Equiv.sumCompl (fun j => j ∈ S)) (exists_ring_hom_extension_of_integral_2 S c), h,
    logHeight_sumElim_zero_eq]

theorem log_height_nonpos_of_sign_entries [NumberField L] {ι : Type} [Finite ι] (x : ι → L)
    (hx : ∀ i, x i = 0 ∨ x i = -1 ∨ x i = 1) : logHeight x ≤ 0 := by
  classical
  let y : Fin 3 → L := ![0, -1, 1]
  let g : ι → Fin 3 := fun i => if x i = 0 then 0 else if x i = -1 then 1 else 2
  have hxy : x = y ∘ g := by
    funext i
    simp only [Function.comp_apply, g, y]
    rcases hx i with h | h | h <;> split_ifs <;> simp_all
  rw [hxy]
  refine (logHeight_comp_le g y).trans (le_of_eq ?_)
  show logHeight (Matrix.vecCons 0 ![-1, 1]) = 0
  rw [logHeight_cons_zero, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]

end C.Siegel_1

theorem exists_small_kernel_vector_3 {L : Type} [Field L] [NumberField L] {ι κ : Type} [Fintype κ]
    (R : ι → κ → L) (J : ℝ) (blo_104 : 0 ≤ J) (hR : ∀ i, logHeight (R i) ≤ J)
    (exists_det_difference_representation : ∃ v : κ → L, v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v : κ → L, v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧
      logHeight v ≤ (Fintype.card κ : ℝ) * J +
        (Module.finrank ℚ L : ℝ) * Real.log ((Fintype.card κ).factorial : ℝ) := by
  classical
  let supp : (κ → L) → Finset κ := fun w => Finset.univ.filter (fun j => w j ≠ 0)
  have hP : ∃ n, ∃ w : κ → L, w ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ (supp w).card = n := by
    obtain ⟨w, hw, hwk⟩ := exists_det_difference_representation
    exact ⟨_, w, hw, hwk, rfl⟩
  obtain ⟨v, wed_100, h_loc_4643, hvs⟩ := Nat.find_spec hP
  have stable_subspace_of_commuting_span : ∀ w : κ → L, w ≠ 0 → (∀ i, R i ⬝ᵥ w = 0) → (supp v).card ≤ (supp w).card := by
    intro w hw hwk
    rw [hvs]
    exact Nat.find_min' hP ⟨w, hw, hwk, rfl⟩
  set S := supp v with hS
  have h_mem_2308 : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j => by simp [hS, supp]
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ eventually_eq_of_equal_invariants, v eventually_eq_of_equal_invariants ≠ 0 := by
    by_contra h
    push Not at h
    exact wed_100 (funext h)
  have h_mem_2073 : eventually_eq_of_equal_invariants ∈ S := (h_mem_2308 eventually_eq_of_equal_invariants).mpr hj0
  have h_loc_17868 : ∀ w : κ → L, (∀ i, R i ⬝ᵥ w = 0) → (∀ j, j ∉ S → w j = 0) →
      w = (w eventually_eq_of_equal_invariants / v eventually_eq_of_equal_invariants) • v := by
    intro w hwk h_loc_23872
    by_contra eva_108
    have hu : w - (w eventually_eq_of_equal_invariants / v eventually_eq_of_equal_invariants) • v ≠ 0 := sub_ne_zero.mpr eva_108
    have h_le_4326 : ∀ i, R i ⬝ᵥ (w - (w eventually_eq_of_equal_invariants / v eventually_eq_of_equal_invariants) • v) = 0 := by
      intro i
      rw [dotProduct_sub, dotProduct_smul, hwk i, h_loc_4643 i, smul_zero, sub_zero]
    have h1 := stable_subspace_of_commuting_span _ hu h_le_4326
    have h2 : supp (w - (w eventually_eq_of_equal_invariants / v eventually_eq_of_equal_invariants) • v) ⊆ S.erase eventually_eq_of_equal_invariants := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        rw [div_mul_cancel₀ _ hj0, sub_self]
      · by_contra h_mem_2158
        apply hj
        have h_loc_9170 : v j = 0 := by
          by_contra h'
          exact h_mem_2158 ((h_mem_2308 j).mpr h')
        rw [h_loc_23872 j h_mem_2158, h_loc_9170, mul_zero, sub_zero]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem h_mem_2073] at h3
    have h4 := Finset.card_pos.mpr ⟨eventually_eq_of_equal_invariants, h_mem_2073⟩
    omega
  let B : ι → (S → L) := fun i j => R i j
  let vS : S → L := fun j => v j
  have h_loc_23828 : C.Siegel_1.exists_ring_hom_extension_of_integral_2 S vS = v := by
    funext j
    by_cases h : j ∈ S
    · simp [C.Siegel_1.exists_ring_hom_extension_of_integral_2, h, vS]
    · have h_loc_9170 : v j = 0 := by
        by_contra h'
        exact h ((h_mem_2308 j).mpr h')
      simp [C.Siegel_1.exists_ring_hom_extension_of_integral_2, h, h_loc_9170]
  have h_loc_11464 : ∀ i (u : S → L), R i ⬝ᵥ C.Siegel_1.exists_ring_hom_extension_of_integral_2 S u = B i ⬝ᵥ u :=
    fun i u => C.Siegel_1.dot_product_extend_zero S u (R i)
  let h_loc_3048 : (S → L) → ((S → L) →ₗ[L] L) := fun c =>
    { toFun := fun u => u ⬝ᵥ c
      map_add' := fun u w => add_dotProduct u w c
      map_smul' := fun a u => by simp [smul_dotProduct] }
  obtain ⟨b, h_loc_20547, h_loc_21399, h_loc_3763⟩ := exists_linearIndependent L (Set.range B)
  have h_finite_27 : b.Finite := h_loc_3763.setFinite
  have : Fintype b := h_finite_27.fintype
  set t := Fintype.card b with ht
  let e := Fintype.equivFin b
  let A : Fin t → (S → L) := fun k => ((e.symm k : b) : S → L)
  have hA : LinearIndependent L A := h_loc_3763.comp _ e.symm.injective
  have h_loc_4367 : Set.range A = b := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [A]⟩
  have hlo_136 : Submodule.span L (Set.range A) = Submodule.span L (Set.range B) := by
    rw [h_loc_4367, h_loc_21399]
  have hAB : ∀ k, ∃ i, B i = A k := fun k => h_loc_20547 (e.symm k).2
  have h_loc_15929 : ∀ c : S → L, (∀ k, A k ⬝ᵥ c = 0) →
      ∀ u ∈ Submodule.span L (Set.range B), u ⬝ᵥ c = 0 := by
    intro c hc u hu
    rw [← hlo_136] at hu
    have hle : Submodule.span L (Set.range A) ≤ LinearMap.ker (h_loc_3048 c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (LinearMap.mem_ker.mpr (hc k) : A k ∈ LinearMap.ker (h_loc_3048 c))
    exact LinearMap.mem_ker.mp (hle hu)
  have h_loc_14249 : Fintype.card S = S.card := Fintype.card_coe S
  have h_loc_17361 : Module.finrank L (S → L) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, h_loc_14249]
  have hne_top : Submodule.span L (Set.range A) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single ⟨eventually_eq_of_equal_invariants, h_mem_2073⟩ 1 : S → L) ∈ Submodule.span L (Set.range B) := by
      rw [← hlo_136, htop]
      exact Submodule.mem_top
    have hz := h_loc_15929 vS (fun k => ?_) _ hmem
    · rw [single_dotProduct, one_mul] at hz
      exact hj0 hz
    · obtain ⟨i, hi⟩ := hAB k
      rw [← hi, ← h_loc_11464, h_loc_23828, h_loc_4643 i]
  have htS : t < S.card := by
    have h1 := Submodule.finrank_lt hne_top
    rw [finrank_span_eq_card hA, Fintype.card_fin, h_loc_17361] at h1
    exact h1
  let φ : (S → L) →ₗ[L] (Fin t → L) := Matrix.mulVecLin (Matrix.of A)
  have hφ : ∀ u k, φ u k = A k ⬝ᵥ u := fun u k => rfl
  have h_le_1481 : LinearMap.ker φ ≤ Submodule.span L {vS} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h_loc_504 : ∀ k, A k ⬝ᵥ u = 0 := fun k => by rw [← hφ]; exact congrFun hu k
    have h_ne_zero_1238 : ∀ i, B i ⬝ᵥ u = 0 :=
      fun i => h_loc_15929 u h_loc_504 (B i) (Submodule.subset_span ⟨i, rfl⟩)
    have hl := h_loc_17868 (C.Siegel_1.exists_ring_hom_extension_of_integral_2 S u) (fun i => by rw [h_loc_11464]; exact h_ne_zero_1238 i)
      (fun j hj => by simp [C.Siegel_1.exists_ring_hom_extension_of_integral_2, hj])
    rw [Submodule.mem_span_singleton]
    refine ⟨C.Siegel_1.exists_ring_hom_extension_of_integral_2 S u eventually_eq_of_equal_invariants / v eventually_eq_of_equal_invariants, ?_⟩
    funext j
    have h1 := congrFun hl j.1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hj : C.Siegel_1.exists_ring_hom_extension_of_integral_2 S u j.1 = u j := by simp [C.Siegel_1.exists_ring_hom_extension_of_integral_2, j.2]
    rw [hj] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have h_mem_1658 : vS ≠ 0 := by
    intro h
    apply hj0
    exact congrFun h ⟨eventually_eq_of_equal_invariants, h_mem_2073⟩
  have h_le_7875 : S.card ≤ t + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank L (LinearMap.range φ) ≤ t :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 : Module.finrank L (LinearMap.ker φ) ≤ 1 :=
      (Submodule.finrank_mono h_le_1481).trans (finrank_span_singleton h_mem_1658).le
    rw [h_loc_17361] at h1
    omega
  have hst : S.card = t + 1 := by omega
  have h_mem_621 : Fintype.card S = t + 1 := by rw [h_loc_14249, hst]
  let σ : Fin (t + 1) ≃ S := (Fintype.equivFinOfCardEq h_mem_621).symm
  let LocalConjugateCompatibility : Fin (t + 1) × Equiv.Perm (Fin t) → L :=
    fun x => ∏ k, A k (σ (x.1.succAbove (x.2 k)))
  let MultiplicativeBifiltration : S × (Fin (t + 1) × Equiv.Perm (Fin t)) → L := fun p =>
    if σ p.2.1 = p.1 then (-1 : L) ^ (p.2.1 : ℕ) * ((Equiv.Perm.sign p.2.2 : ℤ) : L) else 0
  let c : S → L := fun j => ∑ x, MultiplicativeBifiltration (j, x) * LocalConjugateCompatibility x
  let InvolutionPreservingRepresentation : (S → L) → Matrix (Fin (t + 1)) (Fin (t + 1)) L := fun u =>
    Matrix.of fun k l => (Fin.cons u A : Fin (t + 1) → S → L) k (σ l)
  have dif_105 : ∀ u : S → L, u ⬝ᵥ c = (InvolutionPreservingRepresentation u).det := by
    intro u
    rw [Matrix.det_succ_row_zero]
    simp only [dotProduct, c, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (σ l)]
    · simp [MultiplicativeBifiltration, LocalConjugateCompatibility, InvolutionPreservingRepresentation, Matrix.submatrix_apply, Units.smul_def]
      ring
    · intro j _ hj
      have eva_108 : ¬ σ l = j := fun h => hj h.symm
      simp [MultiplicativeBifiltration, eva_108]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h_loc_13737 : ∀ k, A k ⬝ᵥ c = 0 := by
    intro k
    rw [dif_105]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
    funext l
    simp [InvolutionPreservingRepresentation]
  have hc : c ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : S → L, u ∉ Submodule.span L (Set.range A) := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun u _ => h u))
    have hli : LinearIndependent L (Fin.cons u A : Fin (t + 1) → S → L) :=
      linearIndependent_finCons.mpr ⟨hA, hu⟩
    let f := LinearEquiv.funCongrLeft L L σ
    have h_linIndep_78 : LinearIndependent L (fun k => InvolutionPreservingRepresentation u k) := by
      have heq : (fun k => InvolutionPreservingRepresentation u k) = f.toLinearMap ∘ Fin.cons u A := by
        funext k l
        rfl
      rw [heq]
      exact hli.map' f.toLinearMap f.ker
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_linIndep_78
    have hd : (InvolutionPreservingRepresentation u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    intro h0
    apply hd
    rw [← dif_105, h0, dotProduct_zero]
  refine ⟨C.Siegel_1.exists_ring_hom_extension_of_integral_2 S c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 j.1
    simpa [C.Siegel_1.exists_ring_hom_extension_of_integral_2, j.2] using this
  · intro i
    rw [h_loc_11464]
    exact h_loc_15929 c h_loc_13737 (B i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C.Siegel_1.log_height_extend_zero]
    have h1 : logHeight c ≤ (totalWeight L : ℝ) *
        Real.log (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t))) + logHeight MultiplicativeBifiltration + logHeight LocalConjugateCompatibility :=
      logHeight_linearMap_apply_le MultiplicativeBifiltration LocalConjugateCompatibility
    have h2 : logHeight MultiplicativeBifiltration ≤ 0 := by
      refine C.Siegel_1.log_height_nonpos_of_sign_entries MultiplicativeBifiltration (fun p => ?_)
      simp only [MultiplicativeBifiltration]
      split_ifs
      · right
        rcases neg_one_pow_eq_or L (p.2.1 : ℕ) with h | h <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign p.2.2) with h' | h' <;> simp [h, h']
      · left
        rfl
    have h3 : logHeight LocalConjugateCompatibility ≤ logHeight (fun f : Fin t → S => ∏ k, A k (f k)) := by
      have := logHeight_comp_le (fun x : Fin (t + 1) × Equiv.Perm (Fin t) =>
        fun k => σ (x.1.succAbove (x.2 k))) (fun f : Fin t → S => ∏ k, A k (f k))
      exact this
    rw [logHeight_fun_prod_eq (x := A) (ι := fun _ => S) (fun k => hA.ne_zero k)] at h3
    have h4 : ∀ k, logHeight (A k) ≤ J := by
      intro k
      obtain ⟨i, hi⟩ := hAB k
      rw [← hi]
      exact (logHeight_comp_le Subtype.val (R i)).trans (hR i)
    have h5 : ∑ k, logHeight (A k) ≤ t * J := by
      calc ∑ k, logHeight (A k) ≤ ∑ _k : Fin t, J := Finset.sum_le_sum (fun k _ => h4 k)
        _ = t * J := by simp
    have h_mem_2526 : S.card ≤ Fintype.card κ := Finset.card_le_univ S
    have abv_100 : (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) : ℝ) ≤
        ((Fintype.card κ).factorial : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
        Fintype.card_fin, ← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (t : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : t ≤ Fintype.card κ)
    have hpos : (0 : ℝ) < Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) := by
      exact_mod_cast Nat.card_pos
    have h_loc_9582 := Real.log_le_log hpos abv_100
    rw [NumberField.totalWeight_eq_finrank] at h1
    have h_loc_102 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left h_loc_9582 h_loc_102
    have hA2 := mul_le_mul_of_nonneg_right h7 blo_104
    linarith

namespace C.Siegel_1

variable {L : Type} [Field L]

noncomputable def map_pow_and_aeval_of_map_mul_right (k map_polynomial_family_comp : ℕ) (c : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) → L) : L[X][X] :=
  ∑ weighted_polynomial_degree, monomial (weighted_polynomial_degree.2 : ℕ) (monomial (weighted_polynomial_degree.1 : ℕ) (c weighted_polynomial_degree))

theorem solution_mem_box (k map_polynomial_family_comp : ℕ) (c : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) → L) : map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp c ∈ box k map_polynomial_family_comp := by
  rw [← NumberFieldPolynomials_1.C.mem_bidegree_iff_box]
  refine Submodule.sum_mem _ (fun weighted_polynomial_degree _ => ?_)
  rw [NumberFieldPolynomials_1.C.mem_bidegree_iff_box]
  exact NumberFieldPolynomials_1.C.monomial_mem_box (Nat.lt_succ_iff.mp weighted_polynomial_degree.1.2) (Nat.lt_succ_iff.mp weighted_polynomial_degree.2.2) _

theorem weighted_monomial_evaluation (k map_polynomial_family_comp : ℕ) (c : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) → L) (x y : L) :
    evalEval x y (map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp c) = ∑ weighted_polynomial_degree, c weighted_polynomial_degree * (x ^ (weighted_polynomial_degree.1 : ℕ) * y ^ (weighted_polynomial_degree.2 : ℕ)) := by
  unfold map_pow_and_aeval_of_map_mul_right
  rw [evalEval_finsetSum]
  refine Finset.sum_congr rfl (fun weighted_polynomial_degree _ => ?_)
  simp [evalEval, eval_monomial]
  ring

theorem nested_coefficient_eq (k map_polynomial_family_comp : ℕ) (c : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) → L) (i0 : Fin (k + 1))
    (eventually_eq_of_equal_invariants : Fin (map_polynomial_family_comp + 1)) : ((map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp c).coeff eventually_eq_of_equal_invariants).coeff i0 = c (i0, eventually_eq_of_equal_invariants) := by
  simp only [map_pow_and_aeval_of_map_mul_right, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, eventually_eq_of_equal_invariants)]
  · simp
  · rintro ⟨i, j⟩ _ hij
    by_cases hj : (j : ℕ) = eventually_eq_of_equal_invariants
    · have hi : (i : ℕ) ≠ i0 := fun hi => hij (Prod.ext (Fin.ext hi) (Fin.ext hj))
      simp [coeff_monomial, hj, hi]
    · simp [coeff_monomial, hj]
  · simp

theorem coefficients_zero_of_polynomial_zero {k map_polynomial_family_comp : ℕ} {c : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) → L}
    (h : map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp c = 0) : c = 0 := by
  funext weighted_polynomial_degree
  rw [← nested_coefficient_eq k map_polynomial_family_comp c weighted_polynomial_degree.1 weighted_polynomial_degree.2, h]
  simp

theorem polynomial_solution_add (k map_polynomial_family_comp : ℕ) (f g : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) → L) :
    map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => f weighted_polynomial_degree + g weighted_polynomial_degree) = map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp f + map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp g := by
  simp only [map_pow_and_aeval_of_map_mul_right, map_add, Finset.sum_add_distrib]

theorem polynomial_solution_smul (k map_polynomial_family_comp : ℕ) (a : L) (f : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) → L) :
    map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => a • f weighted_polynomial_degree) = a • map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp f := by
  simp only [map_pow_and_aeval_of_map_mul_right, Finset.smul_sum, smul_monomial]

noncomputable def assemble_bivariate_linear_map (k map_polynomial_family_comp n : ℕ) : (Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L) →ₗ[L] L[X][X] where
  toFun c := map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => c (1, weighted_polynomial_degree)) * (X : L[X][X]) ^ n - map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => c (0, weighted_polynomial_degree))
  map_add' c d := by
    simp only [Pi.add_apply, polynomial_solution_add]
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, polynomial_solution_smul, RingHom.id_apply]
    rw [smul_sub, smul_mul_assoc]

theorem polynomial_family_comp_zero_slice (k map_polynomial_family_comp n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L) :
    assemble_bivariate_linear_map k map_polynomial_family_comp n c = map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => c (1, weighted_polynomial_degree)) * (X : L[X][X]) ^ n -
      map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => c (0, weighted_polynomial_degree)) := rfl

theorem var_pow_mem_box (n : ℕ) : (X : L[X][X]) ^ n ∈ box 0 n := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap ((X : L[X][X]) ^ n)).natDegree ≤ 0
    rw [map_pow, Bivariate.swap_Y, ← C_pow, natDegree_C]
  · show ((X : L[X][X]) ^ n).natDegree ≤ n
    rw [natDegree_X_pow]

theorem polynomial_family_mem_box (k map_polynomial_family_comp n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L) :
    assemble_bivariate_linear_map k map_polynomial_family_comp n c ∈ box k (n + map_polynomial_family_comp) := by
  rw [polynomial_family_comp_zero_slice, ← NumberFieldPolynomials_1.C.mem_bidegree_iff_box]
  refine Submodule.sub_mem _ ?_ ?_
  · have := NumberFieldPolynomials_1.C.tmul_mul_mem_box (solution_mem_box k map_polynomial_family_comp (fun weighted_polynomial_degree => c (1, weighted_polynomial_degree))) (var_pow_mem_box (L := L) n)
    exact NumberFieldPolynomials_1.C.box_mono_2 (by omega) (by omega) this
  · exact NumberFieldPolynomials_1.C.box_mono_2 le_rfl (by omega) (solution_mem_box k map_polynomial_family_comp _)

def indexed_polynomial_coefficient (x y : L) (k map_polynomial_family_comp n : ℕ) : Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L := fun p =>
  if p.1 = 0 then -(x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ)) else x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ) * y ^ n

theorem dot_eq_eval_eval (x y : L) (k map_polynomial_family_comp n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L) :
    indexed_polynomial_coefficient x y k map_polynomial_family_comp n ⬝ᵥ c = evalEval x y (assemble_bivariate_linear_map k map_polynomial_family_comp n c) := by
  rw [polynomial_family_comp_zero_slice, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, weighted_monomial_evaluation, weighted_monomial_evaluation]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl (fun weighted_polynomial_degree _ => ?_) <;> simp [indexed_polynomial_coefficient] <;> ring

theorem prod_initial_segment_pow (x : L) (p i : ℕ) (hi : i ≤ p) :
    ∏ a : Fin p, (if (a : ℕ) < i then x else 1) = x ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then x else 1) p, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range p).filter (fun a => a < i) = Finset.range i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem monomial_height_le_sum [NumberField L] (x y : L) (p q : ℕ) :
    logHeight (fun weighted_polynomial_degree : Fin (p + 1) × Fin (q + 1) => x ^ (weighted_polynomial_degree.1 : ℕ) * y ^ (weighted_polynomial_degree.2 : ℕ)) ≤
      p * logHeight₁ x + q * logHeight₁ y := by
  classical
  let W : Fin p ⊕ Fin q → Fin 2 → L := fun a => Sum.elim (fun _ => ![x, 1]) (fun _ => ![y, 1]) a
  let g : Fin (p + 1) × Fin (q + 1) → (Fin p ⊕ Fin q → Fin 2) := fun weighted_polynomial_degree a =>
    Sum.elim (fun a : Fin p => if (a : ℕ) < weighted_polynomial_degree.1 then (0 : Fin 2) else 1)
      (fun b : Fin q => if (b : ℕ) < weighted_polynomial_degree.2 then (0 : Fin 2) else 1) a
  have hW : ∀ a, W a ≠ 0 := by
    intro a h
    have := congrFun h 1
    cases a <;> simp [W] at this
  have hcomp : (fun weighted_polynomial_degree : Fin (p + 1) × Fin (q + 1) => x ^ (weighted_polynomial_degree.1 : ℕ) * y ^ (weighted_polynomial_degree.2 : ℕ)) =
      (fun I : Fin p ⊕ Fin q → Fin 2 => ∏ a, W a (I a)) ∘ g := by
    funext weighted_polynomial_degree
    simp only [Function.comp_apply, Fintype.prod_sum_type, W, g, Sum.elim_inl, Sum.elim_inr]
    rw [← prod_initial_segment_pow x p weighted_polynomial_degree.1 (Nat.lt_succ_iff.mp weighted_polynomial_degree.1.2),
      ← prod_initial_segment_pow y q weighted_polynomial_degree.2 (Nat.lt_succ_iff.mp weighted_polynomial_degree.2.2)]
    congr 1 <;> refine Finset.prod_congr rfl (fun a _ => ?_) <;> split_ifs <;> simp
  rw [hcomp]
  refine (logHeight_comp_le g _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := W) (ι := fun _ => Fin 2) hW, Fintype.sum_sum_type]
  simp [W, ← logHeight₁_eq_logHeight]

theorem log_height_polynomial_solution_le [NumberField L] (x y : L) (k map_polynomial_family_comp n : ℕ) :
    logHeight (indexed_polynomial_coefficient x y k map_polynomial_family_comp n) ≤ k * logHeight₁ x + ((n + map_polynomial_family_comp : ℕ) : ℝ) * logHeight₁ y := by
  classical
  let g : Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → Fin (k + 1) × Fin (n + map_polynomial_family_comp + 1) := fun p =>
    (p.2.1, if p.1 = 0 then ⟨p.2.2, by have := p.2.2.isLt; omega⟩
      else ⟨p.2.2 + n, by have := p.2.2.isLt; omega⟩)
  let sg : Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L := fun p => if p.1 = 0 then -1 else 1
  have heq : indexed_polynomial_coefficient x y k map_polynomial_family_comp n =
      sg * ((fun weighted_polynomial_degree : Fin (k + 1) × Fin (n + map_polynomial_family_comp + 1) => x ^ (weighted_polynomial_degree.1 : ℕ) * y ^ (weighted_polynomial_degree.2 : ℕ)) ∘ g) := by
    funext p
    by_cases h : p.1 = 0
    · simp [indexed_polynomial_coefficient, sg, g, h]
    · simp [indexed_polynomial_coefficient, sg, g, h, pow_add, mul_assoc]
  rw [heq]
  refine (logHeight_mul_le _ _).trans ?_
  have h1 : logHeight sg ≤ 0 := log_height_nonpos_of_sign_entries sg (fun p => by
    by_cases h : p.1 = 0 <;> simp [sg, h])
  have h2 := (logHeight_comp_le g _).trans (monomial_height_le_sum x y k (n + map_polynomial_family_comp))
  linarith

theorem log_factorial_le_square_1 (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  nlinarith

end C.Siegel_1

theorem curve_point_bound_3 {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {characteristic_locus : L[X][X]}
    (h_mem_495 : IsCurveFunctionField m characteristic_locus) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (integral_matrix_candidates : Finset (L × L)) (int_109 : ∀ z ∈ integral_matrix_candidates, z ∈ affine_ratio_polynomial_locus characteristic_locus)
    (hh : ∀ z ∈ integral_matrix_candidates, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < integral_matrix_candidates.card) :
    ∃ determinant_product_equations : Finset (L × L), determinant_product_equations.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ affine_ratio_polynomial_locus characteristic_locus, z ∉ determinant_product_equations →
      (bivariate_degree_1 characteristic_locus : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.2 ≤
        (degree_of_var_sub_const_le_one characteristic_locus : ℝ) * M * logHeight₁ z.1 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨hirr, harnack_imaginary_part, ham, hb1, dedekind_bound_of_eliminant⟩ := h_mem_495
  have h_loc_2964 : IsCurveFunctionField m characteristic_locus := ⟨hirr, harnack_imaginary_part, ham, hb1, dedekind_bound_of_eliminant⟩
  have h_ne_zero_636 : characteristic_locus ≠ 0 := hirr.ne_zero
  have form_nonneg_of_mem : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_loc_10578 : 0 < U := lt_of_lt_of_le form_nonneg_of_mem hU
  by_cases hM : M ≤ 1
  · refine ⟨∅, by simp, fun z _ _ => ?_⟩
    have hx := zero_le_logHeight₁ z.1
    have hy := zero_le_logHeight₁ z.2
    have hMr : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    have hb : (0 : ℝ) ≤ bivariate_degree_1 characteristic_locus := Nat.cast_nonneg _
    have h2 : 0 ≤ (degree_of_var_sub_const_le_one characteristic_locus : ℝ) * M * logHeight₁ z.1 := by positivity
    have h3 : (0 : ℝ) ≤ 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
    nlinarith [mul_nonneg hb hy]
  have hM2 : 2 ≤ M := by omega
  obtain ⟨a, ha⟩ : ∃ a, degree_of_var_sub_const_le_one characteristic_locus = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, bivariate_degree_1 characteristic_locus = b := ⟨_, rfl⟩
  rw [ha] at harnack_imaginary_part ham
  rw [hb] at hb1 dedekind_bound_of_eliminant
  obtain ⟨map_polynomial_family_comp, rfl⟩ : ∃ map_polynomial_family_comp, b = map_polynomial_family_comp + 1 := ⟨b - 1, by omega⟩
  rw [ha, hb]
  obtain ⟨k, hk⟩ : ∃ k, k = a * M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (map_polynomial_family_comp + 1) * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans harnack_imaginary_part ham
  have global_bound_of_local_estimates_1 : k ≤ m * M := by rw [hk]; exact Nat.mul_le_mul_right M ham
  have hnm : n ≤ m * M := by rw [hn]; exact Nat.mul_le_mul_right M dedekind_bound_of_eliminant
  have hak : a ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right a (by omega)
  have admissible_forms_criterion : map_polynomial_family_comp + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmM : m ≤ m * M := Nat.le_mul_of_pos_right m (by omega)
  let zero_free_polydisc_iff_ring_bifiltration := C.Siegel_1.assemble_bivariate_linear_map (L := L) k map_polynomial_family_comp n
  have h_mem_816 : ∀ c, characteristic_locus ∣ zero_free_polydisc_iff_ring_bifiltration c → ∀ z ∈ affine_ratio_polynomial_locus characteristic_locus, evalEval z.1 z.2 (zero_free_polydisc_iff_ring_bifiltration c) = 0 := by
    intro c hd z hz
    obtain ⟨r, hr⟩ := hd
    rw [hr, evalEval_mul, show evalEval z.1 z.2 characteristic_locus = 0 from hz, zero_mul]
  have hW : (k + 1) * (n + map_polynomial_family_comp + 1) - (k + 1 - degree_of_var_sub_const_le_one characteristic_locus) * (n + map_polynomial_family_comp + 1 - bivariate_degree_1 characteristic_locus) <
      Module.finrank L (Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ha, hb]
    have e1 : n + map_polynomial_family_comp + 1 - (map_polynomial_family_comp + 1) = n := by omega
    rw [e1]
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = d + a := ⟨k + 1 - a, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have e2 : (d + a) * (n + map_polynomial_family_comp + 1) = d * n + (a * n + (d + a) * (map_polynomial_family_comp + 1)) := by ring
    rw [e2, Nat.add_sub_cancel_left]
    have spe_100 : a * n = k * (map_polynomial_family_comp + 1) := by rw [hn, hk]; ring
    have finite_prime_condition_of_max_valuation_diff : (d + a) * (map_polynomial_family_comp + 1) = k * (map_polynomial_family_comp + 1) + (map_polynomial_family_comp + 1) := by rw [← hd]; ring
    rw [spe_100, finite_prime_condition_of_max_valuation_diff]
    generalize k * (map_polynomial_family_comp + 1) = P
    omega
  obtain ⟨c0, hc0, h_arg_53⟩ := exists_dvd_of_box_dimension h_ne_zero_636 (p := k) (q := n + map_polynomial_family_comp) (by rw [ha]; exact hak)
    (by rw [hb]; omega) zero_free_polydisc_iff_ring_bifiltration (C.Siegel_1.polynomial_family_mem_box k map_polynomial_family_comp n) hW
  let R : integral_matrix_candidates → (Fin 2 × (Fin (k + 1) × Fin (map_polynomial_family_comp + 1)) → L) :=
    fun z => C.Siegel_1.indexed_polynomial_coefficient z.1.1 z.1.2 k map_polynomial_family_comp n
  let J : ℝ := 2 * U * ((k : ℝ) + ((n + map_polynomial_family_comp : ℕ) : ℝ))
  have h_loc_2352 : J = 2 * U * ((k : ℝ) + ((n + map_polynomial_family_comp : ℕ) : ℝ)) := rfl
  have blo_104 : 0 ≤ J := by positivity
  have hR : ∀ z, logHeight (R z) ≤ J := by
    intro z
    obtain ⟨h1, h2⟩ := hh z.1 z.2
    have h0 := C.Siegel_1.log_height_polynomial_solution_le z.1.1 z.1.2 k map_polynomial_family_comp n
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h_loc_4055 : (0 : ℝ) ≤ ((n + map_polynomial_family_comp : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 matrix_comparison_of_local_data
    have e2 := mul_le_mul_of_nonneg_left h2 h_loc_4055
    show logHeight (C.Siegel_1.indexed_polynomial_coefficient z.1.1 z.1.2 k map_polynomial_family_comp n) ≤ 2 * U * ((k : ℝ) + ((n + map_polynomial_family_comp : ℕ) : ℝ))
    nlinarith
  obtain ⟨c, hc, h_loc_24255, hch⟩ := exists_small_kernel_vector_3 R J blo_104 hR ⟨c0, hc0, fun z => by
    show C.Siegel_1.indexed_polynomial_coefficient z.1.1 z.1.2 k map_polynomial_family_comp n ⬝ᵥ c0 = 0
    rw [C.Siegel_1.dot_eq_eval_eval]
    exact h_mem_816 c0 h_arg_53 z.1 (int_109 z.1 z.2)⟩
  have h_loc_18314 : m ^ 2 * (k + (n + map_polynomial_family_comp)) ≤ 3 * m ^ 3 * M := by
    have h1 : k + (n + map_polynomial_family_comp) ≤ 3 * (m * M) := by linarith
    calc m ^ 2 * (k + (n + map_polynomial_family_comp)) ≤ m ^ 2 * (3 * (m * M)) := Nat.mul_le_mul_left _ h1
      _ = 3 * m ^ 3 * M := by ring
  have hdvd : characteristic_locus ∣ zero_free_polydisc_iff_ring_bifiltration c := by
    by_contra hnd
    have h1 := card_common_zeros_le_of_not_dvd h_loc_2964 (C.Siegel_1.polynomial_family_mem_box k map_polynomial_family_comp n c) hnd integral_matrix_candidates (fun z hz => ⟨int_109 z hz, by
      show evalEval z.1 z.2 (zero_free_polydisc_iff_ring_bifiltration c) = 0
      rw [← C.Siegel_1.dot_eq_eval_eval]
      exact h_loc_24255 ⟨z, hz⟩⟩)
    exact absurd (h1.trans h_loc_18314) (not_le.mpr hcard)
  have h_loc_18716 : ∀ G ∈ box k map_polynomial_family_comp, characteristic_locus ∣ G → G = 0 := by
    intro G hG hd
    by_contra hne_106
    obtain ⟨r, rfl⟩ := hd
    have hr : r ≠ 0 := right_ne_zero_of_mul hne_106
    have h1 := hG.2
    rw [NumberFieldPolynomials_1.C.bivariate_degree_mul h_ne_zero_636 hr, hb] at h1
    omega
  set scaled_corrections_mem_valuation_subring := C.Siegel_1.map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => c (1, weighted_polynomial_degree)) with h_arg_11178
  set P0 := C.Siegel_1.map_pow_and_aeval_of_map_mul_right k map_polynomial_family_comp (fun weighted_polynomial_degree => c (0, weighted_polynomial_degree)) with h_arg_11326
  have h_loc_18493 : zero_free_polydisc_iff_ring_bifiltration c = scaled_corrections_mem_valuation_subring * (X : L[X][X]) ^ n - P0 := C.Siegel_1.polynomial_family_comp_zero_slice k map_polynomial_family_comp n c
  have hP1 : scaled_corrections_mem_valuation_subring ≠ 0 := by
    intro h0
    have has_matrix_derivative_at_ratio : characteristic_locus ∣ P0 := by
      have h1 : zero_free_polydisc_iff_ring_bifiltration c = -P0 := by rw [h_loc_18493, h0, zero_mul, zero_sub]
      rw [h1] at hdvd
      exact dvd_neg.mp hdvd
    have h_loc_8439 := C.Siegel_1.coefficients_zero_of_polynomial_zero (h_loc_18716 P0 (C.Siegel_1.solution_mem_box k map_polynomial_family_comp _) has_matrix_derivative_at_ratio)
    have coordinate_height_bound_one := C.Siegel_1.coefficients_zero_of_polynomial_zero h0
    apply hc
    funext p
    obtain ⟨r, weighted_polynomial_degree⟩ := p
    fin_cases r
    · exact congrFun h_loc_8439 weighted_polynomial_degree
    · exact congrFun coordinate_height_bound_one weighted_polynomial_degree
  have h_loc_9963 : ¬ characteristic_locus ∣ scaled_corrections_mem_valuation_subring := fun hd => hP1 (h_loc_18716 scaled_corrections_mem_valuation_subring (C.Siegel_1.solution_mem_box k map_polynomial_family_comp _) hd)
  have h_le_7961 : m ^ 2 * (k + map_polynomial_family_comp) ≤ 3 * m ^ 3 * M :=
    (Nat.mul_le_mul_left _ (by omega)).trans h_loc_18314
  have hfin : {z : L × L | z ∈ affine_ratio_polynomial_locus characteristic_locus ∧ z ∈ affine_ratio_polynomial_locus scaled_corrections_mem_valuation_subring}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (k + map_polynomial_family_comp) + 1)
    have h1 := card_common_zeros_le_of_not_dvd h_loc_2964 (C.Siegel_1.solution_mem_box k map_polynomial_family_comp _) h_loc_9963 t
      (fun z hz => ht (Finset.mem_coe.mpr hz))
    rw [htc] at h1
    exact Nat.not_succ_le_self _ h1
  refine ⟨hfin.toFinset, ?_, fun z hz h_loc_8389 => ?_⟩
  · exact (card_common_zeros_le_of_not_dvd h_loc_2964 (C.Siegel_1.solution_mem_box k map_polynomial_family_comp _) h_loc_9963 hfin.toFinset
      (fun z hz => (Set.Finite.mem_toFinset hfin).mp hz)).trans h_le_7961
  have h_ne_zero_742 : evalEval z.1 z.2 scaled_corrections_mem_valuation_subring ≠ 0 := by
    intro h0
    exact h_loc_8389 ((Set.Finite.mem_toFinset hfin).mpr ⟨hz, h0⟩)
  have h_loc_58 := h_mem_816 c hdvd z hz
  rw [h_loc_18493, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sub_eq_zero] at h_loc_58
  have h_loc_7254 : z.2 ^ n = evalEval z.1 z.2 P0 / evalEval z.1 z.2 scaled_corrections_mem_valuation_subring := by
    rw [eq_div_iff h_ne_zero_742, mul_comm, h_loc_58]
  have h_loc_3471 : (n : ℝ) * logHeight₁ z.2 ≤ (Module.finrank ℚ L : ℝ) *
      Real.log (((k + 1) * (map_polynomial_family_comp + 1) : ℕ) : ℝ) + logHeight c +
        ((k : ℝ) * logHeight₁ z.1 + (map_polynomial_family_comp : ℝ) * logHeight₁ z.2) := by
    rw [← logHeight₁_pow, h_loc_7254, logHeight₁_div_eq_logHeight]
    have weierstrass_root_parameters : ![evalEval z.1 z.2 P0, evalEval z.1 z.2 scaled_corrections_mem_valuation_subring] = fun r : Fin 2 =>
        ∑ weighted_polynomial_degree : Fin (k + 1) × Fin (map_polynomial_family_comp + 1), c (r, weighted_polynomial_degree) * (z.1 ^ (weighted_polynomial_degree.1 : ℕ) * z.2 ^ (weighted_polynomial_degree.2 : ℕ)) := by
      funext r
      fin_cases r
      · simp [P0, C.Siegel_1.weighted_monomial_evaluation]
      · simp [scaled_corrections_mem_valuation_subring, C.Siegel_1.weighted_monomial_evaluation]
    rw [weierstrass_root_parameters]
    have h1 := logHeight_linearMap_apply_le c
      (fun weighted_polynomial_degree : Fin (k + 1) × Fin (map_polynomial_family_comp + 1) => z.1 ^ (weighted_polynomial_degree.1 : ℕ) * z.2 ^ (weighted_polynomial_degree.2 : ℕ))
    have h2 := C.Siegel_1.monomial_height_le_sum z.1 z.2 k map_polynomial_family_comp
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hch
  have h_loc_23052 := zero_le_logHeight₁ z.1
  have h_loc_6542 := zero_le_logHeight₁ z.2
  have h_le_1983 : 2 * ((k + 1) * (map_polynomial_family_comp + 1)) ≤ 3 * m ^ 2 * M := by
    have h1 : (k + 1) * (map_polynomial_family_comp + 1) ≤ (m * M + 1) * m := Nat.mul_le_mul (by omega) dedekind_bound_of_eliminant
    nlinarith [Nat.mul_le_mul_left (m ^ 2) hM2, Nat.mul_le_mul_left m hm1]
  have h_le_8103 : m ^ 2 * M ≤ m ^ 4 * M ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hm1 (by norm_num)) (Nat.le_self_pow (by norm_num) M)
  have h_le_6321 : 2 * ((k + 1) * (map_polynomial_family_comp + 1)) ≤ 3 * m ^ 4 * M ^ 2 := by nlinarith
  have h_le_3427 : (2 * ((k + 1) * (map_polynomial_family_comp + 1))) ^ 2 ≤ 9 * m ^ 4 * M ^ 2 := by
    calc (2 * ((k + 1) * (map_polynomial_family_comp + 1))) ^ 2 ≤ (3 * m ^ 2 * M) ^ 2 := Nat.pow_le_pow_left h_le_1983 2
      _ = 9 * m ^ 4 * M ^ 2 := by ring
  have h_le_7273 : 2 * ((k + 1) * (map_polynomial_family_comp + 1)) * (k + (n + map_polynomial_family_comp)) ≤ 9 * m ^ 4 * M ^ 2 := by
    have h1 : k + (n + map_polynomial_family_comp) ≤ 3 * (m * M) := by linarith
    have neg_three_quarters_lt_im : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc 2 * ((k + 1) * (map_polynomial_family_comp + 1)) * (k + (n + map_polynomial_family_comp)) ≤ (3 * m ^ 2 * M) * (3 * (m * M)) :=
          Nat.mul_le_mul h_le_1983 h1
      _ = 9 * m ^ 3 * M ^ 2 := by ring
      _ ≤ 9 * m ^ 4 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 neg_three_quarters_lt_im)
  have h_loc_180 : ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_le_6321
  have h_loc_10242 : ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_le_3427
  have h_loc_16591 : ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) * ((k : ℝ) + ((n + map_polynomial_family_comp : ℕ) : ℝ)) ≤
      9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast h_le_7273
  have h_loc_12726 : Real.log (((k + 1) * (map_polynomial_family_comp + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (((k + 1) * (map_polynomial_family_comp + 1) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : (((k + 1) * (map_polynomial_family_comp + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1) * (map_polynomial_family_comp + 1) ≤ 2 * ((k + 1) * (map_polynomial_family_comp + 1)))
    linarith
  have h_le_7178 : 0 ≤ Real.log (((k + 1) * (map_polynomial_family_comp + 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h_loc_5194 := C.Siegel_1.log_factorial_le_square_1 (2 * ((k + 1) * (map_polynomial_family_comp + 1)))
  have h_lt_780 : 0 ≤ Real.log (((2 * ((k + 1) * (map_polynomial_family_comp + 1))).factorial : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have p1 : (Module.finrank ℚ L : ℝ) * Real.log (((k + 1) * (map_polynomial_family_comp + 1) : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) := mul_le_mul hU h_loc_12726 h_le_7178 h_loc_10578.le
  have p2 : (Module.finrank ℚ L : ℝ) * Real.log (((2 * ((k + 1) * (map_polynomial_family_comp + 1))).factorial : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) ^ 2 := mul_le_mul hU h_loc_5194 h_lt_780 h_loc_10578.le
  have projection_eq_of_bracket_eq_zero : ((2 * ((k + 1) * (map_polynomial_family_comp + 1)) : ℕ) : ℝ) * J ≤ 18 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
    rw [h_loc_2352]
    have := mul_le_mul_of_nonneg_left h_loc_16591 h_loc_10578.le
    linarith
  have transpose_mul_form_eq_form_mul := mul_le_mul_of_nonneg_left h_loc_180 h_loc_10578.le
  have closed_pair_orbit_bound := mul_le_mul_of_nonneg_left h_loc_10242 h_loc_10578.le
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
  have weighted_product_pos_and_bound : (n : ℝ) = ((map_polynomial_family_comp : ℝ) + 1) * M := by rw [hn]; push_cast; ring
  have rk : (k : ℝ) = (a : ℝ) * M := by rw [hk]; push_cast; ring
  rw [weighted_product_pos_and_bound, rk] at h_loc_3471
  push_cast
  linarith

theorem curve_point_bound_3.swap {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {characteristic_locus : L[X][X]}
    (h_mem_495 : IsCurveFunctionField m characteristic_locus) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (integral_matrix_candidates : Finset (L × L)) (int_109 : ∀ z ∈ integral_matrix_candidates, z ∈ affine_ratio_polynomial_locus characteristic_locus)
    (hh : ∀ z ∈ integral_matrix_candidates, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < integral_matrix_candidates.card) :
    ∃ determinant_product_equations : Finset (L × L), determinant_product_equations.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ affine_ratio_polynomial_locus characteristic_locus, z ∉ determinant_product_equations →
      (degree_of_var_sub_const_le_one characteristic_locus : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.1 ≤
        (bivariate_degree_1 characteristic_locus : ℝ) * M * logHeight₁ z.2 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨determinant_product_equations, h_loc_4299, h_arg_14626⟩ := curve_point_bound_3 (NumberFieldPolynomials_1.C.curve_function_field_swap_iff.mpr h_mem_495) hU (integral_matrix_candidates.image Prod.swap)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [NumberFieldPolynomials_1.C.mem_locus_swap_iff, Prod.swap_swap]
      exact int_109 w hw)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hh w hw).2, (hh w hw).1⟩)
    (by rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hcard)
  refine ⟨determinant_product_equations.image Prod.swap, Finset.card_image_le.trans h_loc_4299, fun z hz h_loc_8389 => ?_⟩
  have h1 := h_arg_14626 z.swap (by rw [NumberFieldPolynomials_1.C.mem_locus_swap_iff, Prod.swap_swap]; exact hz)
    (fun h => h_loc_8389 (Finset.mem_image.mpr ⟨z.swap, h, Prod.swap_swap z⟩))
  rw [NumberFieldPolynomials_1.C.second_degree_swap, NumberFieldPolynomials_1.C.first_degree_swap] at h1
  simpa using h1

end NumberFieldPolynomials_1
