module
public import P.FiniteIndexData_M81242
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open Fintype (card)

namespace integral_abs_bound_1

private theorem projective_point_field_condition_mono_1 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (hb : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b P) : exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem mul_108 {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {X b : ℕ}
    {P : MvPolynomial σ ℤ} (hP : exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b P) : exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : coefficient_height (rename f P) = coefficient_height P := by
    unfold coefficient_height
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  rw [h]
  exact hP.2

private theorem projective_condition_variable_1 {σ : Type} {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (i : σ) :
    exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition B b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  have h : coefficient_height (X i : MvPolynomial σ ℤ) = 1 := by
    rw [X, w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_monomial_le]
    rfl
  rw [h]
  exact Nat.one_le_pow _ _ hB

private theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem size_succ (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

private theorem sized_mono {σ K : Type} [CommRing K] {y : σ → K} {f : K} {X L L' : ℕ} (hX : 1 ≤ X) (h : L ≤ L')
    (hf : Sized_1 X L y f) : Sized_1 X L' y f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  exact ⟨P, hP, projective_point_field_condition_mono_1 hX (polynomial_size_bounds_mono_2 h) hs, h0⟩

private theorem sized_of_injective_reindex {σ σ' K : Type} [CommRing K] {y : σ → K} {y' : σ' → K} {g : σ → σ'}
    (hg : Function.Injective g) (hy : ∀ i, y' (g i) = y i) {X L : ℕ} {f : K} (hf : Sized_1 X L y f) :
    Sized_1 X L y' f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  refine ⟨rename (Option.map g) P, fun h => hP (rename_injective _ (Option.map_injective hg)
    (h.trans (map_zero _).symm)), mul_108 (Option.map_injective hg) hs, ?_⟩
  have hc : (fun o : Option σ' => o.elim f y') ∘ Option.map g = fun o => o.elim f y := by
    funext o
    cases o <;> simp [hy]
  rw [aeval_rename, hc]
  exact h0


section Simple
variable {σ K : Type} [Field K] (y : σ → K)

private def exists_homogeneous_dot_product (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem eval_option_specialization (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (exists_homogeneous_dot_product y P).eval x = aeval (fun o : Option σ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_homogeneous_dot_product]
  | add p q hp hq => simp_all [exists_homogeneous_dot_product]
  | mul_X p n hp => cases n <;> simp_all [exists_homogeneous_dot_product]

private theorem pderiv_homogeneous_representation (P : MvPolynomial (Option σ) ℤ) :
    exists_homogeneous_dot_product y (pderiv none P) = (exists_homogeneous_dot_product y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [exists_homogeneous_dot_product]
  | add p q hp hq => simp_all [exists_homogeneous_dot_product]
  | mul_X p n hp => cases n <;> simp_all [exists_homogeneous_dot_product, Derivation.leibniz] <;> ring

private theorem iterated_pderiv_degree_and_height_le {τ : Type} (i : τ) {b : ℕ} {P : MvPolynomial τ ℤ} (hP : P.totalDegree ≤ b)
    (k : ℕ) : ((pderiv i)^[k] P).totalDegree ≤ b ∧ coefficient_height ((pderiv i)^[k] P) ≤ b ^ k * coefficient_height P := by
  induction k with
  | zero => exact ⟨hP, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.total_degree_pderiv_le_of_le_succ _ i).trans ih.1,
      (w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_pderiv_le _ i).trans ?_⟩
    calc _ ≤ b * (b ^ k * coefficient_height P) := Nat.mul_le_mul ih.1 ih.2
      _ = b ^ (k + 1) * coefficient_height P := by ring

private theorem iterate_product_le_iterate {X b k : ℕ} (hX : 2 ≤ X) (hk : k < b) : b ^ k * X ^ b ≤ X ^ (b * b) := by
  have hb : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  calc b ^ k * X ^ b ≤ (X ^ b) ^ (b - 1) * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)))
    _ = X ^ (b * b) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

private theorem exists_polynomial_of_sized [CharZero K] (hy : AlgebraicIndependent ℚ y) {X L : ℕ} (hX : 2 ≤ X) {f : K}
    (hf : Sized_1 X L y f) : ∃ Q : MvPolynomial (Option σ) ℤ, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim f y) Q = 0 ∧ aeval (fun o : Option σ => o.elim f y) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, h_ne_zero_173, hHs, h_loc_17913⟩ := hf
  set q := exists_homogeneous_dot_product y H with hq
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have tan_101 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_ne_zero_173)
  have scaled_root_bound : q.IsRoot f := by rw [Polynomial.IsRoot, hq, eval_option_specialization]; exact h_loc_17913
  set m := q.rootMultiplicity f with h_arg_5314
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos tan_101).mpr scaled_root_bound
  have eva_108 : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [h_arg_5314, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f tan_101)
  have hmb : m ≤ size L := by
    have exists_weighted_homogeneous_monic_relation : m ≤ q.natDegree := by
      by_contra h
      exact eva_108 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine exists_weighted_homogeneous_monic_relation.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hHs.1
  have h_loc_11490 : ∀ k, exists_homogeneous_dot_product y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderiv_homogeneous_representation, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := iterated_pderiv_degree_and_height_le none hHs.1 (m - 1)
    rw [size_succ]
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ (by unfold size; positivity)), h2.trans ?_⟩
    exact (Nat.mul_le_mul_left _ hHs.2).trans (iterate_product_le_iterate hX (by omega))
  · rw [← eval_option_specialization, h_loc_11490]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← eval_option_specialization, h_loc_11490, Nat.succ_eq_add_one, hsucc]
    exact eva_108

end Simple

section Point

private theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {w : K} (hw : w ∈ z.A) :
    z.val w = z.φ ⟨w, hw⟩ := by
  simp [FieldValuedPoint.val, hw]

private theorem specialize_mv_polynomial {K F ι : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {y : ι → K} (hy : ∀ i, y i ∈ z.A)
    (P : MvPolynomial ι ℤ) : aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  set shi_101 : ι → z.A := fun i => ⟨y i, hy i⟩
  have h1 : ∀ P : MvPolynomial ι ℤ, aeval y P = ((aeval shi_101 P : z.A) : K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, shi_101]
  have h2 : ∀ P : MvPolynomial ι ℤ, z.φ (aeval shi_101 P) = aeval (z.val ∘ y) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, shi_101, val_eq_hom_of_mem z (hy n)]
  rw [h1]
  exact ⟨(aeval shi_101 P).2, by rw [val_eq_hom_of_mem z (aeval shi_101 P).2]; exact h2 P⟩

private theorem sum_except_fiber_add {τ R : Type} [Fintype τ] [DecidableEq τ] [CommRing R] (U : Finset τ) (v B : τ → R)
    (wed_100 : ∀ l ∈ U, v l = 0) : ∑ l, v l * B l = ∑ l : {l // l ∉ U}, B l * v l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  rw [Finset.sum_eq_zero (fun l _ => by simp [wed_100 l l.2]), zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem linear_system_specialization_kernel {K F τ : Type} [Field K] [Field F] [Fintype τ] (z : FieldValuedPoint K F) (U : Finset τ)
    (A : τ → τ → K) (hA : ∀ i l, A i l ∈ z.A)
    (hF : ∀ v : τ → F, (∀ l ∈ U, v l = 0) → (∀ i ∉ U, ∑ l, v l * z.val (A i l) = 0) → v = 0)
    (w : τ → K) (hw : ∀ l ∈ U, w l = 0) (hs : ∀ i ∉ U, ∑ l, w l * A i l = 0) : w = 0 := by
  classical
  let tensor_action_measure_and_linearity : Matrix {l // l ∉ U} {l // l ∉ U} z.A := fun i l => ⟨A i l, hA i l⟩
  have dif_105 : tensor_action_measure_and_linearity.det ≠ 0 := by
    intro h0
    have hF0 : (z.φ.mapMatrix tensor_action_measure_and_linearity).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0
    set v : τ → F := fun l => if h : l ∈ U then 0 else u ⟨l, h⟩
    have height_cons_one_le_sum : ∀ l ∈ U, v l = 0 := fun l hl => by simp [v, hl]
    have wed_100 : v = 0 := by
      refine hF v height_cons_one_le_sum (fun i hi => ?_)
      rw [sum_except_fiber_add U v _ height_cons_one_le_sum]
      have height_bihomogeneous_le := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at height_bihomogeneous_le
      rw [← height_bihomogeneous_le]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, val_eq_hom_of_mem z (hA i l), tensor_action_measure_and_linearity]
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun wed_100 l)
  have hK : ((z.A.subtype).mapMatrix tensor_action_measure_and_linearity).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact dif_105 (Subtype.ext (by simpa using h))
  have hw' : (fun l : {l // l ∉ U} => w l) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hK (funext fun i => ?_)
    have h := hs i i.2
    rw [sum_except_fiber_add U w _ hw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact h
  funext l
  by_cases hl : l ∈ U
  · exact hw l hl
  · exact congrFun hw' ⟨l, hl⟩

end Point

private theorem sum_mul_pderiv_rename {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aeval_substitution {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem pderiv_aeval_sum_inr {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem is_algebraic_of_sized {σ K : Type} [Field K] [CharZero K] {y : σ → K} {X L : ℕ} {f : K}
    (hy : AlgebraicIndependent ℚ y) (hf : Sized_1 X L y f) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) f := by
  obtain ⟨H, hH, -, house_zero_2⟩ := hf
  by_contra hna
  have trace_bound_of_entry_bounds : Transcendental (Algebra.adjoin ℚ (Set.range y)) f := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy f).2 trace_bound_of_entry_bounds
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact house_zero_2)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

private theorem is_algebraic_map_of_maps_to {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {E : IntermediateField ℚ A} {E' : IntermediateField ℚ B} (h : ∀ y ∈ E, φ y ∈ E') {x : A}
    (hx : IsAlgebraic E x) : IsAlgebraic E' (φ x) := by
  obtain ⟨q, hq, h_loc_6467⟩ := hx
  let ψ : E →+* E' :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
  have hcomp : (algebraMap E' B).comp ψ = φ.comp (algebraMap E A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, h_loc_6467,
    map_zero]

private def rational_subfield_preimage {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end integral_abs_bound_1

open integral_abs_bound_1 in
theorem integral_abs_bound_holds : integral_abs_bound_1 := by
  intro h_loc_8440 hDE hDX h_mem_1776 F₀ F _ _ _ _ 𝒢 a X L π τ _ _ p U ρ ω hsa h_ne_zero_72 hX hcard hp hρ het
  classical
  let z₀ : FieldValuedPoint 𝒢.K F := ⟨𝒢.z.A, (algebraMap F₀ F).comp 𝒢.z.φ⟩
  have hz₀ : ∀ x, z₀.val x = algebraMap F₀ F (𝒢.z.val x) := by
    intro x
    by_cases hx : x ∈ 𝒢.z.A
    · rw [val_eq_hom_of_mem z₀ hx, val_eq_hom_of_mem 𝒢.z hx]
      rfl
    · simp [FieldValuedPoint.val, hx, z₀]
  have h_loc_21322 : polynomial_coordinate_family_condition U (fun i => subst (z₀.val ∘ p) (ρ i)) ω := by
    have hc : z₀.val ∘ p = fun k => algebraMap F₀ F (𝒢.z.val (p k)) := funext fun k => hz₀ (p k)
    rw [hc]
    exact het
  obtain ⟨K', hK', hA', x', z', hloc, com_102, hx', heq, hind, htop⟩ :=
    h_loc_8440 𝒢.K F π τ z₀ p U ρ ω (fun k => (hp k).1) 𝒢.exists_valuation_extension_adjoin h_loc_21322
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap 𝒢.K K').injective
  have hxA : ∀ t, x' t ∈ z'.A := fun t => (hx' t).1
  have h_mem_2162 : ∀ k, algebraMap 𝒢.K K' (p k) ∈ z'.A := fun k => (com_102 _ (hp k).1).1
  let eq : Fin 𝒢.s ⊕ U ≃ Fin (𝒢.s + U.card) := (Equiv.sumCongr (Equiv.refl _) U.equivFin).trans finSumFinEquiv
  let y₀ : Fin 𝒢.s ⊕ U → K' := Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) fun u => x' u
  let T' : Fin (𝒢.s + U.card) → K' := fun k => y₀ (eq.symm k)
  have h_loc_17865 : ∀ w, T' (eq w) = y₀ w := fun w => by simp [T']
  have h_mem_380 : ∀ k, T' k ∈ z'.A := by
    intro k
    show y₀ (eq.symm k) ∈ z'.A
    generalize eq.symm k = w
    rcases w with i | u
    · exact (com_102 _ (𝒢.mem i)).1
    · exact hxA u
  let A : τ → τ → K' := fun i l => aeval (Sum.elim (algebraMap 𝒢.K K' ∘ p) x') (pderiv (Sum.inr l) (ρ i))
  have hyA : ∀ l, Sum.elim (algebraMap 𝒢.K K' ∘ p) x' l ∈ z'.A := by
    rintro (k | t)
    · exact h_mem_2162 k
    · exact hxA t
  have hyV : z'.val ∘ Sum.elim (algebraMap 𝒢.K K' ∘ p) x' = Sum.elim (z₀.val ∘ p) ω := by
    funext l
    rcases l with k | t
    · exact (com_102 _ (hp k).1).2
    · exact (hx' t).2
  have exists_det_difference_representation : ∀ w : τ → K', (∀ l ∈ U, w l = 0) → (∀ i ∉ U, ∑ l, w l * A i l = 0) → w = 0 := by
    refine linear_system_specialization_kernel z' U A (fun i l => (specialize_mv_polynomial z' hyA _).1) fun v wed_100 hs => h_loc_21322.2 v wed_100 fun i hi => ?_
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (hs i hi)
    show v l * aeval ω (pderiv l (subst (z₀.val ∘ p) (ρ i))) = v l * z'.val (A i l)
    rw [pderiv_aeval_sum_inr, aeval_substitution, (specialize_mv_polynomial z' hyA _).2, hyV]
  have hQ : ∀ k, ∃ Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X (size (L + 1)) Q ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) Q = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) (pderiv none Q) ≠ 0 :=
    fun k => exists_polynomial_of_sized 𝒢.T 𝒢.basis.1 hX (hp k).2
  choose Q hQs h_ne_zero_368 h_loc_3705 using hQ
  let T₀ : Finset (Fin 𝒢.s ⊕ (π ⊕ τ)) := (Finset.univ : Finset (Fin 𝒢.s)).disjSum ((∅ : Finset π).disjSum U)
  let coordinate_bound_of_growth : π → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ (π ⊕ τ) := fun k o => o.elim (Sum.inr (Sum.inl k)) Sum.inl
  have h_inj_122 : ∀ k, Function.Injective (coordinate_bound_of_growth k) := by
    intro k o o' h
    cases o <;> cases o' <;> simp_all [coordinate_bound_of_growth]
  let ρ' : Fin 𝒢.s ⊕ (π ⊕ τ) → MvPolynomial (Fin 𝒢.s ⊕ (π ⊕ τ)) ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (coordinate_bound_of_growth k) (Q k)) fun t => rename Sum.inr (ρ t))
  let indexed_univariate_polynomial : Fin 𝒢.s ⊕ (π ⊕ τ) → K' :=
    Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) (Sum.elim (fun k => algebraMap 𝒢.K K' (p k)) x')
  have h_loc_16007 : ∀ k, indexed_univariate_polynomial ∘ coordinate_bound_of_growth k = algebraMap 𝒢.K K' ∘ fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T := by
    intro k
    funext o
    cases o <;> rfl
  have h_loc_9867 : indexed_univariate_polynomial ∘ Sum.inr = Sum.elim (algebraMap 𝒢.K K' ∘ p) x' := by
    funext l
    cases l <;> rfl
  have h_loc_523 : ∀ i, (Sum.inl i : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ := fun i => by simp [T₀]
  have h_loc_14138 : ∀ k, (Sum.inr (Sum.inl k) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∉ T₀ := fun k => by simp [T₀]
  have h_loc_22409 : ∀ t, (Sum.inr (Sum.inr t) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ ↔ t ∈ U := fun t => by simp [T₀]
  have h_loc_11860 : polynomial_coordinate_family_condition T₀ ρ' indexed_univariate_polynomial := by
    refine ⟨?_, fun v wed_100 hs => ?_⟩
    · rintro (i | k | t) hi
      · exact absurd (h_loc_523 i) hi
      · show aeval indexed_univariate_polynomial (rename (coordinate_bound_of_growth k) (Q k)) = 0
        rw [aeval_rename, h_loc_16007, MvPolynomial.aeval_algebraMap_apply, h_ne_zero_368, map_zero]
      · show aeval indexed_univariate_polynomial (rename Sum.inr (ρ t)) = 0
        rw [aeval_rename, h_loc_9867]
        exact heq t fun h => hi ((h_loc_22409 t).2 h)
    · have hk : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
        intro k
        have h := hs _ (h_loc_14138 k)
        change ∑ l, v l * aeval indexed_univariate_polynomial (pderiv l (rename (coordinate_bound_of_growth k) (Q k))) = 0 at h
        rw [sum_mul_pderiv_rename (h_inj_122 k), h_loc_16007, Fintype.sum_option] at h
        simp only [MvPolynomial.aeval_algebraMap_apply] at h
        rw [Finset.sum_eq_zero (fun i _ => by simp [coordinate_bound_of_growth, wed_100 _ (h_loc_523 i)]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right ((map_ne_zero _).2 (h_loc_3705 k))
      have ht : (fun t => v (Sum.inr (Sum.inr t))) = 0 := by
        refine exists_det_difference_representation _ (fun l hl => wed_100 _ ((h_loc_22409 l).2 hl)) fun i hi => ?_
        have h := hs _ fun h => hi ((h_loc_22409 i).1 h)
        change ∑ l, v l * aeval indexed_univariate_polynomial (pderiv l (rename Sum.inr (ρ i))) = 0 at h
        rw [sum_mul_pderiv_rename Sum.inr_injective, h_loc_9867, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun k _ => by simp [hk k]), zero_add] at h
        exact h
      funext l
      rcases l with i | k | t
      · exact wed_100 _ (h_loc_523 i)
      · exact hk k
      · exact congrFun ht t
  have h_loc_11165 : card (Fin 𝒢.s ⊕ (π ⊕ τ)) ≤ 2 ^ (a + 2) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 := a.lt_two_pow_self
    rw [show 2 ^ (a + 2) = 4 * 2 ^ a by ring]
    generalize 2 ^ a = N at h1 hcard ⊢
    omega
  have h_loc_18716 : ∀ i, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X (size (L + 1)) (ρ' i) := by
    rintro (i | k | t)
    · exact ⟨by simp [ρ'], by simp [ρ', coefficient_height]⟩
    · exact mul_108 (h_inj_122 k) (hQs k)
    · exact mul_108 Sum.inr_injective (projective_point_field_condition_mono_1 (by omega) (polynomial_size_bounds_mono_2 (by omega)) (hρ t))
  let φ : Fin 𝒢.s ⊕ U → T₀ :=
    Sum.elim (fun i => ⟨Sum.inl i, h_loc_523 i⟩) fun u => ⟨Sum.inr (Sum.inr u.1), (h_loc_22409 u).2 u.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | u) (i' | u') h <;> simp [φ] at h ⊢
      · exact h
      · exact h
    · rintro ⟨i | k | t, hm⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact absurd hm (h_loc_14138 k)
      · exact ⟨Sum.inr ⟨t, (h_loc_22409 t).1 hm⟩, rfl⟩
  let e₀ := Equiv.ofBijective φ hφ
  have hsize : ∀ t, Sized_1 X (L + submodule_dimension_bound_of_span a 1) T' (x' t) := by
    intro t
    have h := h_mem_1776 a X (L + 1) K' (Fin 𝒢.s ⊕ (π ⊕ τ)) T₀ ρ' (MvPolynomial.X (Sum.inr (Sum.inr t))) indexed_univariate_polynomial h_loc_11165
      (by omega) hX h_loc_18716 (projective_condition_variable_1 (by omega) (by unfold size; exact Nat.one_le_two_pow) _) h_loc_11860
    rw [aeval_X] at h
    refine sized_mono (by omega) (by simp only [submodule_dimension_bound_of_span, pow_one]; omega)
      (sized_of_injective_reindex (g := fun t => eq (e₀.symm t)) (fun t t' h => e₀.symm.injective (eq.injective h))
        (fun t => ?_) h)
    rw [h_loc_17865]
    conv_rhs => rw [← e₀.apply_symm_apply t]
    generalize e₀.symm t = w
    rcases w with i | u <;> rfl
  have h_loc_13195 : AlgebraicIndependent ℚ T' := by
    have hs := AlgebraicIndependent.sumElim_comp 𝒢.basis.1 hind
    convert hs.comp (fun k => (eq.symm k).swap) (fun k k' h => eq.symm.injective (by simpa using congrArg Sum.swap h))
      using 1
    funext k
    simp only [T', Function.comp_apply]
    generalize eq.symm k = w
    rcases w with i | u <;> rfl
  have hbasis : IsTranscendenceBasis ℚ T' := by
    refine h_loc_13195.isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun f => ?_⟩)
    let M : Subfield K' := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T')) K').toSubfield
    have hK : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ M := by
      intro f
      have hf : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range 𝒢.T)) f :=
        (IntermediateField.isAlgebraic_adjoin_iff_top.mpr 𝒢.basis.isAlgebraic).isAlgebraic f
      refine mem_algebraicClosure_iff.2 (is_algebraic_map_of_maps_to (algebraMap 𝒢.K K') (fun y hy => ?_) hf)
      have hle : IntermediateField.adjoin ℚ (Set.range 𝒢.T) ≤
          rational_subfield_preimage (algebraMap 𝒢.K K') (IntermediateField.adjoin ℚ (Set.range T')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨eq (Sum.inl i), h_loc_17865 _⟩
      exact hle hy
    have hN : IntermediateField.adjoin 𝒢.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact mem_algebraicClosure_iff.2 (is_algebraic_of_sized h_loc_13195 (hsize t))
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : f ∈ _))
  obtain ⟨D', -, hD'⟩ := hDE K' ⊥ (𝒢.s + U.card) T'
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K')).mp hbasis)
  have h_loc_19293 : Subfield.closure (z'.A : Set K') = ⊤ := by
    have h_loc_20812 : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ Subfield.closure (z'.A : Set K') := by
      have hle : Subfield.closure (𝒢.z.A : Set 𝒢.K) ≤
          (Subfield.closure (z'.A : Set K')).comap (algebraMap 𝒢.K K') := by
        rw [Subfield.closure_le]
        intro f hf
        exact Subfield.subset_closure (com_102 f hf).1
      intro f
      have hf : f ∈ Subfield.closure (𝒢.z.A : Set 𝒢.K) := by rw [𝒢.exists_valuation_extension_adjoin]; exact Subfield.mem_top f
      exact hle hf
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin 𝒢.K (Set.range x') := htop ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin 𝒢.K (Set.range x')).toSubfield ≤ Subfield.closure (z'.A : Set K') := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨g, rfl⟩ | ⟨t, rfl⟩)
      · exact h_loc_20812 g
      · exact Subfield.subset_closure (hxA t)
    exact hle hf
  let 𝒢' : Germ F :=
    { K := K', s := 𝒢.s + U.card, T := T', basis := hbasis, D := D', dual := hD', z := z', isLocal := hloc,
      exists_valuation_extension_adjoin := h_loc_19293, mem := h_mem_380 }
  have hderiv : ∀ (k : Fin (𝒢.s + U.card)) (δ : Derivation ℚ 𝒢.K 𝒢.K),
      (∀ l, D' k (T' (eq (Sum.inl l))) = algebraMap 𝒢.K K' (δ (𝒢.T l))) →
      ∀ x, D' k (algebraMap 𝒢.K K' x) = algebraMap 𝒢.K K' (δ x) := by
    intro k δ hT x
    let d : Derivation ℚ 𝒢.K K' := (D' k).compAlgebraMap 𝒢.K - (Algebra.linearMap 𝒢.K K').compDer δ
    have hd : d = 0 := hDX 𝒢.K ⊥ K' (Fin 𝒢.s) 𝒢.T
      ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis) d
      (fun y hy => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact d.map_algebraMap q)
      (fun l => by
        have h := hT l
        simp only [h_loc_17865, y₀, Sum.elim_inl] at h
        simp [d, h])
    have h := congrArg (fun d' : Derivation ℚ 𝒢.K K' => d' x) hd
    simp only [d, Derivation.zero_apply] at h
    simpa [sub_eq_zero] using h
  let ε : 𝒢.GermEmbedding 𝒢' :=
    { j := algebraMap 𝒢.K K'
      e := ⟨fun i => eq (Sum.inl i), fun i i' h => Sum.inl_injective (eq.injective h)⟩
      coord := fun i => h_loc_17865 (Sum.inl i)
      val := fun x hx => ⟨(com_102 x hx).1, (com_102 x hx).2.trans (hz₀ x)⟩
      deriv := fun x => ⟨fun i => hderiv (eq (Sum.inl i)) (𝒢.D i) (fun l => by
          rw [hD', 𝒢.dual]
          by_cases h : i = l
          · subst h
            simp
          · have h' : eq (Sum.inl i) ≠ eq (Sum.inl l) := fun h' => h (Sum.inl_injective (eq.injective h'))
            simp [h, h']) x,
        fun k hk => by
          have h := hderiv k 0 (fun l => by
            have exists_compatible_local_transform : k ≠ eq (Sum.inl l) := fun h' => hk ⟨l, h'.symm⟩
            simp [hD', exists_compatible_local_transform]) x
          simpa using h⟩ }
  exact ⟨𝒢', ε, x', eq, fun t => ⟨⟨hxA t, hsize t⟩, (hx' t).2⟩, fun i => rfl, fun u => h_loc_17865 (Sum.inr u),
    fun t ht => heq t ht⟩

end w_arith.V.number_field_polynomial_2
