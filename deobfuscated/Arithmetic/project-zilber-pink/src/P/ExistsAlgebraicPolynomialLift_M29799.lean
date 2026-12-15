import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

open MvPolynomial

namespace PolynomialMatrix_4.automorphic_subspace
open SiegelGeometry.F

local notation "padic_matrix_set_transform" b => IntermediateField.adjoin ℚ (Set.range b)

theorem exists_finite_extension_of_closure (s : Finset ℂ) :
    ∃ (r e : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧
      ∀ (d : ℕ) (L : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ),
        FiniteDimensional (Subfield.closure (s : Set ℂ)) L →
        Module.finrank (Subfield.closure (s : Set ℂ)) L ≤ d → ∀ T : Set ℂ, T ⊆ L →
        FiniteDimensional (padic_matrix_set_transform b) (IntermediateField.adjoin (padic_matrix_set_transform b) T) ∧
          Module.finrank (padic_matrix_set_transform b) (IntermediateField.adjoin (padic_matrix_set_transform b) T) ≤ e * d := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ)
  obtain ⟨hind, hBs, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have h_finite_41 : B.Finite := s.finite_toSet.subset hBs
  have : Finite B := h_finite_41.to_subtype
  let φ : Fin (Nat.card B) ≃ B := (Finite.equivFin B).symm
  let b : Fin (Nat.card B) → ℂ := fun i => (φ i : ℂ)
  have h_loc_8391 : AlgebraicIndependent ℚ b := hind.comp φ φ.injective
  have hrange : Set.range b = B := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (φ i).2
    · intro hy
      exact ⟨φ.symm ⟨y, hy⟩, by simp only [b, Equiv.apply_symm_apply]⟩
  set F := Subfield.closure (s : Set ℂ) with hF
  set K0 := IntermediateField.adjoin ℚ (Set.range b) with hK0
  have h_mem_821 : ∀ y ∈ K0, y ∈ F := by
    intro y hy
    have hle : K0.toSubfield ≤ F := by
      rw [hK0, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        exact SubfieldClass.ratCast_mem F q
      · rw [hrange]
        exact hBs.trans Subfield.subset_closure
    exact hle hy
  let ι : K0 →+* F :=
    { toFun := fun k => ⟨k.1, h_mem_821 k.1 k.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra K0 F := ι.toAlgebra
  have : IsScalarTower K0 F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set K1 := IntermediateField.adjoin K0 (s : Set ℂ) with hK1
  have hint : ∀ y ∈ (s : Set ℂ), IsIntegral K0 y := by
    intro y hy
    have h1 : IsAlgebraic (Algebra.adjoin ℚ B) y := halg y hy
    rw [← hrange] at h1
    have h2 : IsAlgebraic K0.toSubalgebra y :=
      h1.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
    exact h2.isIntegral
  have : Finite (s : Set ℂ) := s.finite_toSet.to_subtype
  have h_finite_3 : FiniteDimensional K0 K1 := IntermediateField.finiteDimensional_adjoin hint
  have h_mem_385 : ∀ y ∈ F, y ∈ K1 := by
    intro y hy
    have hle : F ≤ K1.toSubfield :=
      Subfield.closure_le.mpr (fun z hz => IntermediateField.subset_adjoin K0 _ hz)
    exact hle hy
  let h_loc_6053 : F →ₗ[K0] K1 :=
    { toFun := fun f => ⟨f.1, h_mem_385 f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional K0 F :=
    FiniteDimensional.of_injective h_loc_6053 (fun f g h => Subtype.ext (congrArg (fun z : K1 => (z : ℂ)) h))
  refine ⟨Nat.card B, Module.finrank K0 F, b, h_loc_8391, ?_⟩
  intro d L hfd hd T hT
  have : FiniteDimensional F L := hfd
  have : FiniteDimensional K0 L := FiniteDimensional.trans K0 F L
  have h_mem_1944 : ∀ y ∈ IntermediateField.adjoin K0 T, y ∈ L := by
    intro y hy
    have hle : IntermediateField.adjoin K0 T ≤ L.restrictScalars K0 :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact hT hz)
    have := hle hy
    rwa [IntermediateField.mem_restrictScalars] at this
  let toL : IntermediateField.adjoin K0 T →ₗ[K0] L :=
    { toFun := fun y => ⟨y.1, h_mem_1944 y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective toL := fun f g h => Subtype.ext (congrArg (fun z : L => (z : ℂ)) h)
  refine ⟨FiniteDimensional.of_injective toL hinj, ?_⟩
  calc Module.finrank K0 (IntermediateField.adjoin K0 T) ≤ Module.finrank K0 L :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank K0 F * Module.finrank F L := (Module.finrank_mul_finrank K0 F L).symm
    _ ≤ Module.finrank K0 F * d := Nat.mul_le_mul_left _ hd

theorem algebraic_independence_over_algebraic_numbers {r : ℕ} {b : Fin r → ℂ} (hb : AlgebraicIndependent ℚ b) :
    AlgebraicIndependent Alg_100 b := by
  exact hb.extendScalars (algebraicClosure ℚ ℂ)

theorem exists_rat_eval_ne_zero {r : ℕ} (D : MvPolynomial (Fin r) ℂ) (hD : D ≠ 0) :
    ∃ q : Fin r → ℚ, eval (fun i => (q i : ℂ)) D ≠ 0 := by
  by_contra hq
  push Not at hq
  refine hD (funext_set (fun _ => Set.range ((↑) : ℚ → ℂ))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective) fun y hy => ?_)
  choose q hq' using fun i => hy i (Set.mem_univ i)
  have hy' : y = fun i => (q i : ℂ) := funext fun i => (hq' i).symm
  rw [hy', hq q, map_zero]

theorem exists_common_denominator_of_log_height {r : ℕ} (b : Fin r → ℂ) {ι : Type} [Fintype ι]
    (f : ι → ℂ) (hf : ∀ i, f i ∈ IntermediateField.adjoin ℚ (Set.range b)) :
    ∃ Q ∈ Algebra.adjoin ℚ (Set.range b), Q ≠ 0 ∧
      ∀ i, Q * f i ∈ Algebra.adjoin ℚ (Set.range b) := by
  classical
  have hden : ∀ i, ∃ q ∈ Algebra.adjoin ℚ (Set.range b), q ≠ 0 ∧
      q * f i ∈ Algebra.adjoin ℚ (Set.range b) := by
    intro i
    obtain ⟨u, hu, v, wed_100, he⟩ := IntermediateField.mem_adjoin_iff_div.mp (hf i)
    by_cases height_cons_one_le_sum : v = 0
    · refine ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, height_cons_one_le_sum, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨v, wed_100, height_cons_one_le_sum, ?_⟩
      have hvu : v * (u / v) = u := by field_simp
      rw [he, hvu]
      exact hu
  choose q hq tan_101 hqf using hden
  refine ⟨∏ i, q i, Subalgebra.prod_mem _ fun i _ => hq i,
    Finset.prod_ne_zero_iff.mpr fun i _ => tan_101 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun j _ => hq j) (hqf i)

theorem adjoin_finrank_bound_1 {r : ℕ} (b : Fin r → ℂ) {κ : Type} [Fintype κ]
    (x : κ → ℂ) (N : ℕ)
    (hfin : FiniteDimensional (padic_matrix_set_transform b) (IntermediateField.adjoin (padic_matrix_set_transform b) (Set.range x)))
    (hN : Module.finrank (padic_matrix_set_transform b) (IntermediateField.adjoin (padic_matrix_set_transform b) (Set.range x)) ≤ N) :
    ∃ (n : ℕ) (w : Fin n → ℂ) (Q : ℂ) (P : κ → Fin n → Fin n → ℂ) (U : Fin n → ℂ), n ≤ N ∧
      (∀ j, w j ∈ Algebra.adjoin ℚ (Set.range x)) ∧ Q ∈ Algebra.adjoin ℚ (Set.range b) ∧ Q ≠ 0 ∧
      (∀ c i j, P c i j ∈ Algebra.adjoin ℚ (Set.range b)) ∧
      (∀ j, U j ∈ Algebra.adjoin ℚ (Set.range b)) ∧
      (∀ c i, Q * (x c * w i) = ∑ j, P c i j * w j) ∧ Q = ∑ j, U j * w j := by
  classical
  set K0 := IntermediateField.adjoin ℚ (Set.range b) with hK0
  set E := IntermediateField.adjoin K0 (Set.range x) with hE
  set S := Algebra.adjoin ℚ (Set.range x) with hS
  have hSE : ∀ y ∈ S, y ∈ E := by
    intro y hy
    refine Algebra.adjoin_induction (fun z hz => IntermediateField.subset_adjoin _ _ hz)
      (fun q => ?_) (fun _ _ _ _ h1 h2 => E.add_mem h1 h2) (fun _ _ _ _ h1 h2 => E.mul_mem h1 h2) hy
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem E q
  let V : Submodule K0 ℂ := Submodule.span K0 (S : Set ℂ)
  have h_loc_15241 : V ≤ Subalgebra.toSubmodule E.toSubalgebra :=
    Submodule.span_le.mpr fun y hy => hSE y hy
  have hEfin : FiniteDimensional K0 (Subalgebra.toSubmodule E.toSubalgebra) := hfin
  have h_finite_43 : FiniteDimensional K0 V := Submodule.finiteDimensional_of_le h_loc_15241
  have h_le_7201 : Module.finrank K0 V ≤ N :=
    (Submodule.finrank_mono h_loc_15241).trans hN
  obtain ⟨t, htS, hlo_136, hli⟩ := exists_linearIndependent K0 (S : Set ℂ)
  let g : t → V := fun y => ⟨y, Submodule.subset_span (htS y.2)⟩
  have hg : LinearIndependent K0 g := LinearIndependent.of_comp V.subtype hli
  have : Finite t := hg.finite
  let _ : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t ≤ N := (hg.fintype_card_le_finrank).trans h_le_7201
  let enum := Fintype.equivFin t
  let w : Fin (Fintype.card t) → ℂ := fun j => (enum.symm j : ℂ)
  have hrange : Set.range w = t := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (enum.symm j).2
    · intro hy
      exact ⟨enum ⟨y, hy⟩, by simp [w]⟩
  have h_loc_23872 : ∀ j, w j ∈ S := fun j => htS (enum.symm j).2
  have h_mem_705 : ∀ y ∈ S, y ∈ Submodule.span K0 (Set.range w) := by
    intro y hy
    rw [hrange, hlo_136]
    exact Submodule.subset_span hy
  have hxS : ∀ c, x c ∈ S := fun c => Algebra.subset_adjoin ⟨c, rfl⟩
  choose a ha using fun c i => Submodule.mem_span_range_iff_exists_fun K0 |>.mp
    (h_mem_705 _ (S.mul_mem (hxS c) (h_loc_23872 i)))
  obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K0 |>.mp (h_mem_705 1 S.one_mem)
  obtain ⟨Q, hQ, h_ne_zero_368, hQf⟩ := exists_common_denominator_of_log_height b
    (Sum.elim (fun p : κ × Fin (Fintype.card t) × Fin (Fintype.card t) => (a p.1 p.2.1 p.2.2 : ℂ))
      (fun j => (u j : ℂ))) (fun i => by cases i <;> simp)
  refine ⟨Fintype.card t, w, Q, fun c i j => Q * a c i j, fun j => Q * u j, hcard,
    fun j => h_loc_23872 j, hQ, h_ne_zero_368, fun c i j => hQf (Sum.inl (c, i, j)), fun j => hQf (Sum.inr j),
    fun c i => ?_, ?_⟩
  · rw [← ha c i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_assoc]
  · conv_lhs => rw [← mul_one Q, ← hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_assoc]

theorem degree_condition_of_rational_span {κ : Type} [Fintype κ] (x : κ → ℂ) {n : ℕ} (v : Fin n → ℂ)
    (h1 : (1 : ℂ) ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v))
    (hmul : ∀ c i, x c * v i ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v)) :
    complex_polynomial_ideal_degree_condition (⊥ : Subfield ℂ) n x := by
  set V := Submodule.span (⊥ : Subfield ℂ) (Set.range v)
  have hxV : ∀ c, ∀ y ∈ V, x c * y ∈ V := by
    intro c y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hmul c i
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact V.smul_mem r ha
  set S := Algebra.adjoin (⊥ : Subfield ℂ) (Set.range x)
  have h_mem_2400 : ∀ p ∈ S, ∀ y ∈ V, p * y ∈ V := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem p hp => obtain ⟨c, rfl⟩ := hp; exact hxV c
    | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact V.smul_mem r hy
    | add p q _ _ hp hq => intro y hy; rw [add_mul]; exact V.add_mem (hp y hy) (hq y hy)
    | mul p q _ _ hp hq => intro y hy; rw [mul_assoc]; exact hp _ (hq y hy)
  have hle : Subalgebra.toSubmodule S ≤ V := by
    intro p hp
    simpa using h_mem_2400 p hp 1 h1
  have : FiniteDimensional (⊥ : Subfield ℂ) V :=
    FiniteDimensional.span_of_finite _ (Set.finite_range v)
  have : FiniteDimensional (⊥ : Subfield ℂ) (Subalgebra.toSubmodule S) :=
    Submodule.finiteDimensional_of_le hle
  have hrank : Module.finrank (⊥ : Subfield ℂ) (Subalgebra.toSubmodule S) ≤ n :=
    (Submodule.finrank_mono hle).trans ((finrank_range_le_card v).trans (by simp))
  have hint : ∀ y ∈ Set.range x, IsIntegral (⊥ : Subfield ℂ) y := fun y hy =>
    IsIntegral.of_mem_of_fg S (Module.Finite.iff_fg.mp inferInstance) y
      (Algebra.subset_adjoin hy)
  refine ⟨IntermediateField.adjoin (⊥ : Subfield ℂ) (Set.range x), ?_, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun y hy => hint y hy)
  · rw [← IntermediateField.finrank_eq_finrank_subalgebra,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun y hy => (hint y hy).isAlgebraic)]
    exact hrank
  · intro c₀ c
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨c₀, rfl⟩)

theorem exists_algebraic_polynomial_lift {κ : Type} (P : MvPolynomial κ ℂ)
    (hP : ∀ m, P.coeff m ∈ Alg_100) : ∃ P' : MvPolynomial κ Alg_100, map (algebraMap Alg_100 ℂ) P' = P := by
  have : P ∈ Set.range (map (algebraMap Alg_100 ℂ) : MvPolynomial κ Alg_100 → MvPolynomial κ ℂ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, hP m⟩, rfl⟩
  exact this

theorem mem_of_mem_rat_adjoin {K : Subfield ℂ} (R : Subalgebra K ℂ) {S : Set ℂ}
    (hS : S ⊆ R) {y : ℂ} (hy : y ∈ Algebra.adjoin ℚ S) : y ∈ R := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact hS hy
  | algebraMap q =>
      have hq : ((q : ℂ)) ∈ K := SubfieldClass.ratCast_mem K q
      have h := R.algebraMap_mem (⟨q, hq⟩ : K)
      convert h using 1
      rw [eq_ratCast]
      rfl
  | add _ _ _ _ h₁ h₂ => exact R.add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact R.mul_mem h₁ h₂

theorem spec (h_loc_9279 : special_locus_height_condition) {r : ℕ} {b : Fin r → ℂ} (hb : AlgebraicIndependent ℚ b) {κ : Type} [Fintype κ] (x : κ → ℂ)
    (N : ℕ) (G : MvPolynomial κ ℂ) (hfin : FiniteDimensional (padic_matrix_set_transform b) (IntermediateField.adjoin (padic_matrix_set_transform b) (Set.range x)))
    (hN : Module.finrank (padic_matrix_set_transform b) (IntermediateField.adjoin (padic_matrix_set_transform b) (Set.range x)) ≤ N) (hG : ∀ m, G.coeff m ∈ Alg_100)
    (h_ne_zero_1114 : eval x G ≠ 0) : ∃ x' ∈ zeroLocus ℂ (polynomial_relation_ideal Alg_100 x), eval x' G ≠ 0 ∧ complex_polynomial_ideal_degree_condition ⊥ N x' := by
  obtain ⟨n, w, Q, P, U, hn, hw, hQ, h_ne_zero_368, hP, hU, hrel, bounded_field_representation_one⟩ :=
    adjoin_finrank_bound_1 b x N hfin hN
  let R : Subalgebra Alg_100 ℂ := Algebra.adjoin Alg_100 (Set.range b ∪ Set.range x)
  have h_mem_1178 : ∀ i, b i ∈ R := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hxR : ∀ c, x c ∈ R := fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hbx : ∀ y ∈ Algebra.adjoin ℚ (Set.range b), y ∈ R := fun y hy =>
    mem_of_mem_rat_adjoin R (by rintro _ ⟨i, rfl⟩; exact h_mem_1178 i) hy
  have hxx : ∀ y ∈ Algebra.adjoin ℚ (Set.range x), y ∈ R := fun y hy =>
    mem_of_mem_rat_adjoin R (by rintro _ ⟨c, rfl⟩; exact hxR c) hy
  let h_loc_15100 : Fin r → R := fun i => ⟨b i, h_mem_1178 i⟩
  let xR : κ → R := fun c => ⟨x c, hxR c⟩
  let _ : Algebra (MvPolynomial (Fin r) Alg_100) R := (aeval h_loc_15100).toRingHom.toAlgebra
  have h_loc_24374 : ∀ p, (algebraMap (MvPolynomial (Fin r) Alg_100) R p : ℂ) = aeval b p := fun p =>
    MvPolynomial.comp_aeval_apply h_loc_15100 R.val p
  have h_loc_14291 : ∀ q : Alg_100, algebraMap Alg_100 R q = algebraMap (MvPolynomial (Fin r) Alg_100) R (C q) :=
    fun q => ((aeval h_loc_15100).commutes q).symm
  have : IsScalarTower Alg_100 (MvPolynomial (Fin r) Alg_100) R := IsScalarTower.of_algebraMap_eq h_loc_14291
  have : Algebra.FiniteType Alg_100 R := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨Finset.univ.image b ∪ Finset.univ.image x, by simp [R]⟩
  have : Algebra.FiniteType (MvPolynomial (Fin r) Alg_100) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType Alg_100 _ R
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) Alg_100) R) := by
    intro p p' hpp
    apply algebraic_independence_over_algebraic_numbers hb
    change aeval b p = aeval b p'
    rw [← h_loc_24374, ← h_loc_24374, hpp]
  have com_102 : ∀ p' : MvPolynomial κ Alg_100,
      ((aeval xR p' : R) : ℂ) = eval x (map (algebraMap Alg_100 ℂ) p') := fun p' => by
    rw [MvPolynomial.eval_map]
    exact MvPolynomial.comp_aeval_apply xR R.val p'
  obtain ⟨G', rfl⟩ := exists_algebraic_polynomial_lift G hG
  let is_conjugate_at_level : R := ⟨Q, hbx Q hQ⟩
  have hh : aeval xR G' * is_conjugate_at_level ≠ 0 := by
    intro h0
    have h1 := congrArg (fun y : R => (y : ℂ)) h0
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, com_102] at h1
    exact mul_ne_zero h_ne_zero_1114 h_ne_zero_368 h1
  obtain ⟨D, hD0, hD⟩ := h_loc_9279 (MvPolynomial (Fin r) Alg_100) R hinj _ hh
  obtain ⟨q, hq⟩ := exists_rat_eval_ne_zero (map (algebraMap Alg_100 ℂ) D)
    (by simpa using (MvPolynomial.map_injective _ (algebraMap Alg_100 ℂ).injective).ne hD0)
  let φ : MvPolynomial (Fin r) Alg_100 →+* ℂ := eval₂Hom (algebraMap Alg_100 ℂ) (fun i => (q i : ℂ))
  have h_ne_zero_238 : φ D ≠ 0 := by
    rw [MvPolynomial.eval_map] at hq
    exact hq
  obtain ⟨ψ, h_integrable_56, hψ⟩ := hD ℂ φ h_ne_zero_238
  have h_loc_1933 : ψ.comp (algebraMap Alg_100 R) = algebraMap Alg_100 ℂ := by
    ext a
    rw [RingHom.comp_apply, h_loc_14291, hψ]
    simp [φ]
  let x' : κ → ℂ := fun c => ψ (xR c)
  have h_loc_16406 : ∀ p' : MvPolynomial κ Alg_100, ψ (aeval xR p') = eval x' (map (algebraMap Alg_100 ℂ) p') :=
    fun p' => by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, h_loc_1933]
      rfl
  have h_loc_8704 : ∀ y (hy : y ∈ Algebra.adjoin ℚ (Set.range b)),
      ψ ⟨y, hbx y hy⟩ ∈ (⊥ : Subfield ℂ) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        have e₁ : (⟨b i, hbx _ (Algebra.subset_adjoin ⟨i, rfl⟩)⟩ : R) =
            algebraMap (MvPolynomial (Fin r) Alg_100) R (X i) := by
          apply Subtype.ext
          rw [h_loc_24374]
          simp
        rw [e₁, hψ]
        simp [φ]
    | algebraMap a =>
        have ha : ((a : ℂ)) ∈ Alg_100 := SubfieldClass.ratCast_mem Alg_100 a
        have e₁ : (⟨algebraMap ℚ ℂ a, hbx _ (Subalgebra.algebraMap_mem _ a)⟩ : R) =
            algebraMap Alg_100 R ⟨a, ha⟩ := Subtype.ext (by simp; rfl)
        rw [e₁, ← RingHom.comp_apply, h_loc_1933]
        exact SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) a
    | add y z hy hz ihy ihz =>
        have e₁ : (⟨y + z, hbx _ (Subalgebra.add_mem _ hy hz)⟩ : R) =
            ⟨y, hbx y hy⟩ + ⟨z, hbx z hz⟩ := rfl
        rw [e₁, map_add]
        exact add_mem ihy ihz
    | mul y z hy hz ihy ihz =>
        have e₁ : (⟨y * z, hbx _ (Subalgebra.mul_mem _ hy hz)⟩ : R) =
            ⟨y, hbx y hy⟩ * ⟨z, hbx z hz⟩ := rfl
        rw [e₁, map_mul]
        exact mul_mem ihy ihz
  have h_ne_zero_1053 : ψ is_conjugate_at_level ≠ 0 := by
    intro h0
    apply h_integrable_56
    rw [map_mul, h0, mul_zero]
  let v : Fin n → ℂ := fun j => ψ ⟨w j, hxx _ (hw j)⟩
  have hlo_136 : ∀ a : Fin n → ℂ, (∀ j, a j ∈ (⊥ : Subfield ℂ)) →
      ∑ j, a j * v j ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    intro a ha
    refine Submodule.sum_mem _ fun j _ => ?_
    have h₁ := Submodule.smul_mem (Submodule.span (⊥ : Subfield ℂ) (Set.range v))
      (⟨a j, ha j⟩ : (⊥ : Subfield ℂ)) (Submodule.subset_span ⟨j, rfl⟩)
    simpa [Subfield.smul_def] using h₁
  have h_loc_10605 : ∀ (z : ℂ) (a : Fin n → ℂ), ψ is_conjugate_at_level * z = ∑ j, a j * v j →
      z = ∑ j, a j / ψ is_conjugate_at_level * v j := by
    intro z a hz
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← hz, mul_div_cancel_left₀ _ h_ne_zero_1053]
  have hmul : ∀ c i, x' c * v i ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    intro c i
    have e₁ : is_conjugate_at_level * (xR c * ⟨w i, hxx _ (hw i)⟩) =
        ∑ j, (⟨P c i j, hbx _ (hP c i j)⟩ : R) * ⟨w j, hxx _ (hw j)⟩ := by
      apply Subtype.ext
      simpa using hrel c i
    have e₂ := congrArg ψ e₁
    simp only [map_mul, map_sum] at e₂
    rw [h_loc_10605 _ _ e₂]
    exact hlo_136 _ fun j => div_mem (h_loc_8704 _ (hP c i j)) (h_loc_8704 Q hQ)
  have h_loc_5636 : (1 : ℂ) ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    have e₁ : is_conjugate_at_level * 1 = ∑ j, (⟨U j, hbx _ (hU j)⟩ : R) * ⟨w j, hxx _ (hw j)⟩ := by
      apply Subtype.ext
      simpa using bounded_field_representation_one
    have e₂ := congrArg ψ e₁
    simp only [map_mul, map_sum, map_one] at e₂
    rw [h_loc_10605 _ _ e₂]
    exact hlo_136 _ fun j => div_mem (h_loc_8704 _ (hU j)) (h_loc_8704 Q hQ)
  refine ⟨x', ?_, ?_, ?_⟩
  · rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have hle : polynomial_relation_ideal Alg_100 x ≤ RingHom.ker (eval x') := by
      refine Ideal.span_le.mpr ?_
      rintro p ⟨hpc, hp0⟩
      obtain ⟨p', rfl⟩ := exists_algebraic_polynomial_lift p hpc
      rw [SetLike.mem_coe, RingHom.mem_ker, ← h_loc_16406]
      have h₀ : aeval xR p' = 0 := Subtype.ext (by rw [com_102]; exact hp0)
      rw [h₀, map_zero]
    simpa using hle hp
  · rw [← h_loc_16406]
    intro h0
    apply h_integrable_56
    rw [map_mul, h0, zero_mul]
  · obtain ⟨L', h₁, h₂, h₃⟩ := degree_condition_of_rational_span x' v h_loc_5636 hmul
    exact ⟨L', h₁, h₂.trans hn, h₃⟩

end PolynomialMatrix_4.automorphic_subspace
