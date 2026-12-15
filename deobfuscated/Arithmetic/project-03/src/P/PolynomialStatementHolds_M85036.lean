module
public import P.AffineRatioCover_M61271
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix Module

theorem total_degree_det_le_card {ν ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι (MvPolynomial ν R)) (hN : ∀ i j, (N i j).totalDegree ≤ 1) :
    N.det.totalDegree ≤ card ι := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun s _ => ?_
  have hp : (∏ i, N (s i) i).totalDegree ≤ card ι :=
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_sum fun i _ => hN (s i) i).trans (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h, totalDegree_neg, hp]

theorem finrank_restrict_total_degree_le (σ : Type*) [Fintype σ] (e : ℕ) :
    finrank ℚ (restrictTotalDegree σ ℚ e) ≤ (e + 1) ^ card σ := by
  classical
  let m : (σ → Fin (e + 1)) → σ →₀ ℕ := fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  let L : restrictTotalDegree σ ℚ e →ₗ[ℚ] (σ → Fin (e + 1)) → ℚ :=
    LinearMap.pi fun a => (lcoeff ℚ (m a)).comp (restrictTotalDegree σ ℚ e).subtype
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    ext s
    by_contra hs'
    have hs : (p : MvPolynomial σ ℚ).coeff s ≠ 0 := by simpa using hs'
    have hle : ∀ i, s i ≤ e := fun i =>
      (monomial_le_degreeOf i (mem_support_iff.mpr hs)).trans <|
        (degreeOf_le_totalDegree _ i).trans ((mem_restrictTotalDegree _ _ _).mp p.2)
    have h0 := congrFun hp fun i => ⟨s i, Nat.lt_succ_of_le (hle i)⟩
    have hms : m (fun i => ⟨s i, Nat.lt_succ_of_le (hle i)⟩) = s := by ext i; simp [m]
    simp [L, hms] at h0
    exact hs h0
  calc finrank ℚ (restrictTotalDegree σ ℚ e) ≤ finrank ℚ ((σ → Fin (e + 1)) → ℚ) :=
        LinearMap.finrank_le_finrank_of_injective hL
    _ = (e + 1) ^ card σ := by simp [Module.finrank_fintype_fun_eq_card]

theorem linear_combination_kernel {V Y ν : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup Y] [Module ℚ Y] [Fintype ν] (T : ν → V →ₗ[ℚ] Y) (U : Submodule ℚ V)
    (hU : ∀ t : ν → ℚ, U ≤ LinearMap.ker (∑ i, t i • T i)) (n : ν → ℚ)
    (hn : LinearMap.ker (∑ i, n i • T i) ≤ U) :
    ∃ m : ν → ℕ, (∀ i, m i ≤ finrank ℚ V) ∧ LinearMap.ker (∑ i, (m i : ℚ) • T i) ≤ U := by
  classical
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let b := Module.finBasis ℚ W
  set d := finrank ℚ W
  let L : (ν → ℚ) → V →ₗ[ℚ] Y := fun t => ∑ i, t i • T i
  have hL : ∀ t v, L t v = ∑ i, t i • T i v := fun t v => by simp [L]
  have exists_det_difference_representation : LinearMap.ker (Fintype.linearCombination ℚ fun j => L n (b j : V)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have hmem : (∑ j, a j • (b j : V)) ∈ U ⊓ W := by
      refine ⟨hn ?_, W.sum_mem fun j _ => W.smul_mem _ (b j).2⟩
      rw [LinearMap.mem_ker, map_sum]
      simpa [Fintype.linearCombination_apply, L] using ha
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem
    have h2 : ∑ j, a j • b j = 0 := Subtype.ext (by simpa using hmem)
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent a h2)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective _ exists_det_difference_representation
  have h_loc_7993 : ∀ i j, φ (L n (b j)) i = if i = j then 1 else 0 := by
    intro i j
    have := congrArg (fun F => F (Pi.single j 1) i) hφ
    simpa [Fintype.linearCombination_apply_single, Pi.single_apply] using this
  let N : Matrix (Fin d) (Fin d) (MvPolynomial ν ℚ) :=
    Matrix.of fun i j => ∑ l, C (φ (T l (b j)) i) * X l
  have hN : ∀ t i j, eval t (N i j) = φ (L t (b j)) i := by
    intro t i j
    simp [N, hL, map_sum, map_smul, mul_comm]
  have h_loc_21998 : ∀ t, eval t N.det = (Matrix.of fun i j => φ (L t (b j)) i).det := by
    intro t
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hN t i j
  have exists_weighted_homogeneous_monic_relation : N.det.totalDegree ≤ d := by
    have := total_degree_det_le_card N fun i j => totalDegree_finsetSum_le fun l _ =>
      (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
    simpa using this
  have eva_108 : N.det ≠ 0 := by
    intro h0
    have := h_loc_21998 n
    have h1 : (Matrix.of fun i j => φ (L n (b j)) i) = 1 := by
      ext i j
      simp [h_loc_7993, Matrix.one_apply]
    rw [h0, map_zero, h1, det_one] at this
    exact zero_ne_one this
  obtain ⟨x, hx, hx0⟩ : ∃ x : ν → ℚ, (∀ i, x i ∈ (Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)) ∧
      eval x N.det ≠ 0 := by
    by_contra H
    push Not at H
    refine eva_108 (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ)) (fun i => ?_) H)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans exists_weighted_homogeneous_monic_relation)
  choose m hm h_le_8669 using fun i => Finset.mem_image.mp (hx i)
  refine ⟨m, fun i => (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))).trans (Submodule.finrank_le W), ?_⟩
  have h_le_2899 : (∑ i, (m i : ℚ) • T i) = L x := by
    simp only [L, h_le_8669]
  rw [h_le_2899]
  intro y hy
  have h_mem_74 : y ∈ U ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp h_mem_74
  have h_le_5674 : L x w = 0 := by
    have h1 : L x (u + w) = 0 := hy
    have h2 : L x u = 0 := hU x hu
    rwa [map_add, h2, zero_add] at h1
  have hsum : ∑ j, (b.repr ⟨w, hw⟩ j) • (b j : V) = w := by
    have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
  have hmul : (Matrix.of fun i j => φ (L x (b j)) i) *ᵥ (b.repr ⟨w, hw⟩) = 0 := by
    ext i
    have := congrArg (fun y => φ y i) h_le_5674
    rw [← hsum] at this
    simpa [Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm] using this
  have ha := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← h_loc_21998]) hmul
  rw [← hsum, ha]
  simpa using hu

def bounded_degree_generated_submodule {k σ κ : Type*} [Field k] [Fintype κ] (f : κ → MvPolynomial σ k) (e : ℕ) :
    Submodule k (MvPolynomial σ k) where
  carrier := {y | ∃ c : κ → MvPolynomial σ k, (∀ j, (c j).totalDegree ≤ e) ∧ ∑ j, c j * f j = y}
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun j => (totalDegree_add _ _).trans (max_le (hc j) (hc' j)), by
      simp [add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, fun j => by simp, by simp⟩
  smul_mem' := by
    rintro a _ ⟨c, hc, rfl⟩
    exact ⟨a • c, fun j => (totalDegree_smul_le _ _).trans (hc j), by simp [Finset.smul_sum]⟩

theorem mem_span_of_mem_bounded_span {k σ κ : Type*} [Field k] [Fintype κ] {f : κ → MvPolynomial σ k} {e : ℕ}
    {y : MvPolynomial σ k} (hy : y ∈ bounded_degree_generated_submodule f e) : y ∈ Ideal.span (Set.range f) := by
  obtain ⟨c, -, rfl⟩ := hy
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem bounded_representation_of_mem_span {k σ κ : Type} [Field k] [Fintype σ] [Fintype κ] (hH : polynomial_matrix_bound_of_total_degree) {g e : ℕ}
    (f : κ → MvPolynomial σ k) (hκ : card κ + 1 ≤ g) (hf : ∀ j, (f j).totalDegree ≤ g)
    {x : MvPolynomial σ k} (hx : x ∈ Ideal.span (Set.range f)) (hxe : x.totalDegree ≤ e) :
    x ∈ bounded_degree_generated_submodule f (e + degreeBound_1 (card σ) g) := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  let A : Matrix Unit κ (MvPolynomial σ k) := Matrix.of fun _ j => f j
  have hS := hH g k σ Unit κ A (by simp; omega) (fun _ j => hf j)
  have hA : ∀ c' : κ → MvPolynomial σ k, (A *ᵥ c') () = ∑ j, c' j * f j := fun c' => by
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨c', h_arg_4855, hc'⟩ := hS.2 c e (fun _ => by rw [hA, hc]; exact hxe)
  exact ⟨c', hc', by rw [← hA, h_arg_4855, hA, hc]⟩

theorem ideal_membership_degree_bound {k σ κ : Type} [Field k] [Fintype σ] [Fintype κ] (hH : polynomial_matrix_bound_of_total_degree) {g e : ℕ}
    (f : κ → MvPolynomial σ k) (p : MvPolynomial σ k) (hκ : card κ + 2 ≤ g) (hf : ∀ j, (f j).totalDegree ≤ g)
    (hp : p.totalDegree ≤ g) (he : degreeBound_1 (card σ) g ≤ e)
    (h : ∀ x : MvPolynomial σ k, x.totalDegree ≤ degreeBound_1 (card σ) g → p * x ∈ bounded_degree_generated_submodule f e →
      x ∈ Ideal.span (Set.range f)) (y : MvPolynomial σ k) (hy : p * y ∈ Ideal.span (Set.range f)) :
    y ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
  let A : Matrix Unit (Option κ) (MvPolynomial σ k) := Matrix.of fun _ o => o.elim p f
  have hS := hH g k σ Unit (Option κ) A (by simp; omega) (by rintro _ (_ | j) <;> simp [A, hp, hf])
  have hA : ∀ w : Option κ → MvPolynomial σ k, (A *ᵥ w) () = p * w none + ∑ j, w (some j) * f j :=
    fun w => by simp [A, Matrix.mulVec, dotProduct, Fintype.sum_option, mul_comm]
  let v : Option κ → MvPolynomial σ k := fun o => o.elim y fun j => -c j
  have wed_100 : A *ᵥ v = 0 := by
    funext u
    rw [hA]
    show p * y + ∑ j, -c j * f j = 0
    simp only [neg_mul, Finset.sum_neg_distrib, hc]
    ring
  have key : ∀ w ∈ Submodule.span (MvPolynomial σ k)
      {w | A *ᵥ w = 0 ∧ ∀ i, (w i).totalDegree ≤ degreeBound_1 (card σ) g}, w none ∈ Ideal.span (Set.range f) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      refine h _ (hw.2 none) ⟨fun j => -w (some j), fun j => by rw [totalDegree_neg]; exact (hw.2 _).trans he, ?_⟩
      have := hA w
      rw [hw.1] at this
      simp only [Pi.zero_apply] at this
      simp only [neg_mul, Finset.sum_neg_distrib]
      linear_combination this
    | zero => simp
    | add x y _ _ hx hy => simpa using Ideal.add_mem _ hx hy
    | smul a x _ hx => simpa using Ideal.mul_mem_left _ a hx
  simpa [v] using key v (hS.1 v wed_100)

theorem polynomial_statement_holds : polynomial_descent_condition_3 := by
  intro hH G G' hL hD g σ κ ν _ _ _ f h n hcard hf hh hreg
  classical
  set B := degreeBound_1 (card σ) (g + 2) with hB
  set I : Ideal (MvPolynomial σ ℚ) := Ideal.span (Set.range f) with hI
  let F := bounded_degree_generated_submodule f (g + (B + B))
  let V := restrictTotalDegree σ ℚ B
  let U : Submodule ℚ V := (I.restrictScalars ℚ).comap V.subtype
  let T : ν → V →ₗ[ℚ] MvPolynomial σ ℚ ⧸ F := fun i => F.mkQ ∘ₗ LinearMap.mulLeft ℚ (h i) ∘ₗ V.subtype
  have hT : ∀ (t : ν → ℚ) (v : V), (∑ i, t i • T i) v = F.mkQ ((∑ i, t i • h i) * v) := by
    intro t v
    simp [T, Finset.sum_mul]
  have exists_weighted_homogeneous_monic_relation : ∀ t : ν → ℚ, (∑ i, t i • h i).totalDegree ≤ g := fun t =>
    totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (hh i)
  have hfg : ∀ j, (f j).totalDegree ≤ g + 2 := fun j => (hf j).trans (by omega)
  have hU : ∀ t : ν → ℚ, U ≤ LinearMap.ker (∑ i, t i • T i) := by
    intro t v wed_100
    rw [LinearMap.mem_ker, hT, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc, h_le_1258⟩ := bounded_representation_of_mem_span hH f (g := g + 2) (e := B) (by omega) hfg
      (wed_100 : (v : MvPolynomial σ ℚ) ∈ I) ((mem_restrictTotalDegree _ _ _).mp v.2)
    refine ⟨fun j => (∑ i, t i • h i) * c j, fun j => (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := hc j
      have := exists_weighted_homogeneous_monic_relation t
      omega
    · have h_loc_2520 : ∑ j, c j * f j = (v : MvPolynomial σ ℚ) := h_le_1258
      simp only [mul_assoc, ← Finset.mul_sum, h_loc_2520]
  have h_loc_11485 : ∀ t : ν → ℚ,
      (∀ x, (∑ i, t i • h i) * x ∈ I → x ∈ I) ↔ LinearMap.ker (∑ i, t i • T i) ≤ U := by
    intro t
    constructor
    · intro hr v wed_100
      rw [LinearMap.mem_ker, hT, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at wed_100
      exact hr _ (mem_span_of_mem_bounded_span wed_100)
    · intro hk
      refine ideal_membership_degree_bound hH f _ (e := g + (B + B)) (by omega) hfg ((exists_weighted_homogeneous_monic_relation t).trans (by omega)) (by omega) fun x hx hpx => ?_
      have : (⟨x, (mem_restrictTotalDegree _ _ _).mpr hx⟩ : V) ∈ LinearMap.ker (∑ i, t i • T i) := by
        rw [LinearMap.mem_ker, hT, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hpx
      exact hk this
  have hzs : ∀ m : ν → ℤ, (∑ i, m i • h i) = ∑ i, (m i : ℚ) • h i := fun m => by
    simp [Int.cast_smul_eq_zsmul]
  obtain ⟨m, hm, uniform_intermediate_valuation_condition_1⟩ := linear_combination_kernel T U hU (fun i => (n i : ℚ))
    ((h_loc_11485 _).mp (by rw [← hzs]; exact hreg))
  have hbound : (B + 1) ^ card σ ≤ G' g := by
    have hG := hL.1
    have h1 : g + 2 ≤ G^[1] g := by simpa using hG.add_two_le_majorant_1 g
    have h2 : B ≤ G^[1 + 1] g := (hD (card σ) (g + 2) (by omega)).trans (hG.apply_le_iterate_succ h1)
    have h3 : g ≤ G^[1 + 1] g := hG.le_iterate_of_growth _ g
    exact hL.le (hG.pow_le_iterate_succ_of_prime_power_window (i := 1 + 1) (by omega) (by omega)) (by norm_num)
  refine ⟨fun i => m i, fun i => ?_, ?_⟩
  · simp only [Int.natAbs_natCast]
    exact ((hm i).trans (finrank_restrict_total_degree_le σ B)).trans hbound
  · rw [hzs]
    simpa using (h_loc_11485 _).mpr uniform_intermediate_valuation_condition_1

end w_arith.number_field_absolute_value_condition_33
