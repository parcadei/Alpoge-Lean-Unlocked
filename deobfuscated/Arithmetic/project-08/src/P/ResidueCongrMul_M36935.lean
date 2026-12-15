module
public import P.ExistsPlaceOverSpecialization_M33301

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Module Polynomial IntermediateField Corollaries_1.Curves_1 w_arith.V

namespace specialization_preserves_basis

section Point
variable {R S : Type} [Field R] [Field S] (w : FieldValuedPoint R S)

theorem val_eq_hom_of_mem {x : R} (hx : x ∈ w.A) : w.val x = w.φ ⟨x, hx⟩ := by
  simp [FieldValuedPoint.val, hx]

theorem has_value_at_add {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x + y) = w.val x + w.val y := by
  rw [val_eq_hom_of_mem w hx, val_eq_hom_of_mem w hy, val_eq_hom_of_mem w (w.A.add_mem hx hy), ← map_add]; rfl

theorem residue_congr_mul {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x * y) = w.val x * w.val y := by
  rw [val_eq_hom_of_mem w hx, val_eq_hom_of_mem w hy, val_eq_hom_of_mem w (w.A.mul_mem hx hy), ← map_mul]; rfl

theorem val_100 : w.val 1 = 1 := by
  rw [val_eq_hom_of_mem w w.A.one_mem]; exact map_one w.φ

theorem place_val_zero : w.val 0 = 0 := by
  rw [val_eq_hom_of_mem w w.A.zero_mem]; exact map_zero w.φ

theorem valuation_bound_of_curve_expansion {x : R} (hx : x ∈ w.A) (n : ℕ) : w.val (x ^ n) = w.val x ^ n := by
  induction n with
  | zero => simp [val_100]
  | succ n ih => rw [pow_succ, residue_congr_mul w (w.A.pow_mem hx n) hx, ih, pow_succ]

theorem point_val_sum {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ w.A) :
    ∑ i ∈ s, f i ∈ w.A ∧ w.val (∑ i ∈ s, f i) = ∑ i ∈ s, w.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [place_val_zero, w.A.zero_mem]
  | insert a s ha ih =>
    have ih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have period_pairing_add_left_1 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨w.A.add_mem period_pairing_add_left_1 ih.1, by rw [has_value_at_add w period_pairing_add_left_1 ih.1, ih.2]⟩

theorem map_inv_of_mem {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x⁻¹ = (w.val x)⁻¹ := by
  have h := residue_congr_mul w hx hx'
  rw [mul_inv_cancel₀ h0, val_100] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem specialization_bound_of_alg_size {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x ≠ 0 := by
  intro h
  have h1 := residue_congr_mul w hx hx'
  rw [mul_inv_cancel₀ h0, val_100, h, zero_mul] at h1
  exact one_ne_zero h1

end Point

section Spec
variable {k F : Type} [Field k] [Field F] (z : FieldValuedPoint k F)

theorem coeff_map_polynomial_at_point (B : k[X]) (j : ℕ) : (map_polynomial_at_point z B).coeff j = z.val (B.coeff j) := by
  classical
  simp only [map_polynomial_at_point, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, place_val_zero]

theorem nat_degree_map_at_point (B : k[X]) : (map_polynomial_at_point z B).natDegree ≤ B.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [coeff_map_polynomial_at_point, coeff_eq_zero_of_natDegree_lt hj, place_val_zero]

theorem map_polynomial_at_point_zero : map_polynomial_at_point z 0 = 0 := by simp [map_polynomial_at_point]

theorem map_monic_at_point_ne_zero {B : k[X]} (h : z.val B.leadingCoeff ≠ 0) : map_polynomial_at_point z B ≠ 0 := fun h0 => h (by
  rw [Polynomial.leadingCoeff, ← coeff_map_polynomial_at_point, h0, coeff_zero])

theorem coeff_specialization_2 (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = map_polynomial_at_point z (G.coeff i) := by
  classical
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_polynomial_at_point_zero]

theorem nat_degree_specialization (G : k[X][X]) (h : z.val G.leadingCoeff.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [coeff_specialization_2, coeff_eq_zero_of_natDegree_lt hj, map_polynomial_at_point_zero])
    (by rw [coeff_specialization_2]; exact map_monic_at_point_ne_zero z h)

variable {K K' : Type} [Field K] [Algebra k K] [Field K'] [Algebra F K'] (w : FieldValuedPoint K K')

theorem specialize_mv_polynomial
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {B : k[X]} (hB : ∀ j, B.coeff j ∈ z.A) :
    aeval t B ∈ w.A ∧ w.val (aeval t B) = aeval (w.val t) (map_polynomial_at_point z B) := by
  have h_loc_5629 : ∀ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j ∈ w.A := fun j _ =>
    w.A.mul_mem (hz _ (hB j)).1 (w.A.pow_mem ht j)
  have hs := point_val_sum w B.support _ h_loc_5629
  have heq : aeval t B = ∑ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine ⟨heq ▸ hs.1, ?_⟩
  rw [heq, hs.2, map_polynomial_at_point, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_congr_mul w (hz _ (hB j)).1 (w.A.pow_mem ht j), (hz _ (hB j)).2, valuation_bound_of_curve_expansion w ht, aeval_monomial]

end Spec

section Basis
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

variable (F) in
def Specialises_1 (w : FieldValuedPoint K K') (t' : K') (x : K) : Prop := x ∈ w.A ∧ w.val x ∈ F⟮t'⟯

variable (F) in
def basis_specialization_condition {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K) (w : FieldValuedPoint K K') (t' : K') (x : K) : Prop :=
  ∀ a, Specialises_1 F w t' (b.repr x a : K)

variable {w : FieldValuedPoint K K'} {t' : K'}

theorem Specialises_1.add {x y : K} (hx : Specialises_1 F w t' x) (hy : Specialises_1 F w t' y) :
    Specialises_1 F w t' (x + y) :=
  ⟨w.A.add_mem hx.1 hy.1, by rw [has_value_at_add w hx.1 hy.1]; exact add_mem hx.2 hy.2⟩

theorem Specialises_1.mul {x y : K} (hx : Specialises_1 F w t' x) (hy : Specialises_1 F w t' y) :
    Specialises_1 F w t' (x * y) :=
  ⟨w.A.mul_mem hx.1 hy.1, by rw [residue_congr_mul w hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩

theorem specialises_zero : Specialises_1 F w t' 0 := ⟨w.A.zero_mem, by rw [place_val_zero]; exact zero_mem _⟩

theorem specialises_one : Specialises_1 F w t' 1 := ⟨w.A.one_mem, by rw [val_100]; exact one_mem _⟩

theorem specialises_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Specialises_1 F w t' (f i)) :
    Specialises_1 F w t' (∑ i ∈ s, f i) := by
  have hs := point_val_sum w s f fun i hi => (h i hi).1
  exact ⟨hs.1, by rw [hs.2]; exact sum_mem fun i hi => (h i hi).2⟩

variable {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K)

theorem generating_point_specialization [Fintype ι] (hb : ∀ a, b a ∈ w.A) {x : K} (hx : basis_specialization_condition F b w t' x) :
    x ∈ w.A ∧ w.val x = ∑ a, (⟨w.val (b.repr x a), (hx a).2⟩ : F⟮t'⟯) • w.val (b a) := by
  have h_loc_5629 : ∀ a ∈ Finset.univ, ((b.repr x a : k⟮t⟯) : K) * b a ∈ w.A := fun a _ =>
    w.A.mul_mem (hx a).1 (hb a)
  have hs := point_val_sum w Finset.univ _ h_loc_5629
  have heq : x = ∑ a, ((b.repr x a : k⟮t⟯) : K) * b a := by
    conv_lhs => rw [← b.sum_repr x]
    rfl
  refine ⟨heq ▸ hs.1, ?_⟩
  calc w.val x = w.val (∑ a, ((b.repr x a : k⟮t⟯) : K) * b a) := congrArg w.val heq
    _ = _ := by
      rw [hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [residue_congr_mul w (hx a).1 (hb a)]
      rfl

theorem repr_specialized_basis [Fintype ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a)) {x : K}
    (hx : basis_specialization_condition F b w t' x) (a : ι) : (b'.repr (w.val x) a : K') = w.val (b.repr x a) := by
  rw [(generating_point_specialization b hb hx).2]
  simp_rw [← hb']
  rw [b'.repr_sum_self]

theorem basis_specialization_self [DecidableEq ι] (l : ι) : basis_specialization_condition F b w t' (b l) := fun a => by
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact specialises_one
  · exact specialises_zero

theorem basis_specialization_condition.add {x y : K} (hx : basis_specialization_condition F b w t' x) (hy : basis_specialization_condition F b w t' y) :
    basis_specialization_condition F b w t' (x + y) := fun a => by
  rw [map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact (hx a).add (hy a)

theorem basis_specialization_condition.smul {x : K} (hx : basis_specialization_condition F b w t' x) {s : k⟮t⟯}
    (hs : Specialises_1 F w t' (s : K)) : basis_specialization_condition F b w t' (s • x) := fun a => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  exact hs.mul (hx a)

theorem basis_specialization_sum_1 {κ : Type} (s : Finset κ) (f : κ → K) (h : ∀ i ∈ s, basis_specialization_condition F b w t' (f i)) :
    basis_specialization_condition F b w t' (∑ i ∈ s, f i) := fun a => by
  rw [map_sum, Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact specialises_sum s _ fun i hi => h i hi a

theorem basis_specialization_sum [Fintype ι] (c : ι → K) (hc : ∀ a, c a ∈ k⟮t⟯) (hs : ∀ a, Specialises_1 F w t' (c a)) :
    basis_specialization_condition F b w t' (∑ a, c a * b a) := by
  classical
  refine basis_specialization_sum_1 b _ _ fun a _ => ?_
  have h := (basis_specialization_self (w := w) (t' := t') (F := F) b a).smul b (s := ⟨c a, hc a⟩) (hs a)
  exact h

theorem basis_specialization_condition.mul [Fintype ι] (h_loc_11017 : ∀ l l', basis_specialization_condition F b w t' (b l * b l')) {x y : K}
    (hx : basis_specialization_condition F b w t' x) (hy : basis_specialization_condition F b w t' y) : basis_specialization_condition F b w t' (x * y) := by
  have hbx : ∀ l, basis_specialization_condition F b w t' (b l * y) := by
    intro l
    rw [← b.sum_repr y, Finset.mul_sum]
    refine basis_specialization_sum_1 b _ _ fun l' _ => ?_
    rw [mul_smul_comm]
    exact (h_loc_11017 l l').smul b (hy l')
  rw [← b.sum_repr x, Finset.sum_mul]
  refine basis_specialization_sum_1 b _ _ fun l _ => ?_
  rw [smul_mul_assoc]
  exact (hbx l).smul b (hx l)

end Basis

section Trace
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']
  {w : FieldValuedPoint K K'} {t' : K'} {t : K} {ι : Type} [Fintype ι] (b : Basis ι k⟮t⟯ K)

theorem specialization_preserves_trace [DecidableEq ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a))
    (h_loc_11017 : ∀ l l', basis_specialization_condition F b w t' (b l * b l')) {x : K} (hx : basis_specialization_condition F b w t' x) :
    w.val (Algebra.trace k⟮t⟯ K x : K) = (Algebra.trace F⟮t'⟯ K' (w.val x) : K') := by
  have hxa : ∀ a, basis_specialization_condition F b w t' (x * b a) := fun a => hx.mul b h_loc_11017 (basis_specialization_self b a)
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
    (point_val_sum w _ _ fun a _ => (hxa a a).1).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hb' a, ← residue_congr_mul w (generating_point_specialization b hb hx).1 (hb a), repr_specialized_basis b hb b' hb' (hxa a)]

theorem span_top_of_specialized_generator (hb : ∀ a, b a ∈ w.A) (h_loc_11017 : ∀ l l', basis_specialization_condition F b w t' (b l * b l'))
    (h1 : basis_specialization_condition F b w t' 1) {y : K} (hy : basis_specialization_condition F b w t' y) {y' : K'} (hyv : w.val y = y')
    (hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤) :
    ⊤ ≤ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
  have ten_101 : ∀ n : ℕ, basis_specialization_condition F b w t' (y ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact ih.mul b h_loc_11017 hy
  have hmem : ∀ n : ℕ, y' ^ n ∈ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
    intro n
    rw [← hyv, ← valuation_bound_of_curve_expansion w (generating_point_specialization b hb hy).1, (generating_point_specialization b hb (ten_101 n)).2]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  intro v _
  have wed_100 : v ∈ Algebra.adjoin F⟮t'⟯ {y'} := hadj ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at wed_100
  obtain ⟨p, rfl⟩ := wed_100
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)

end Trace

section Rational
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

theorem exists_denominator_of_mem_map {t : K} (s : k⟮t⟯) :
    ∃ p q : k[X], aeval t q ≠ 0 ∧ (s : K) = aeval t p * (aeval t q)⁻¹ := by
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (s : K)).mp s.2
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by rw [h, hq, div_zero]; simp⟩
  · exact ⟨p, q, hq, by rw [h, div_eq_mul_inv]⟩

theorem specialises_polynomial_quotient (z : FieldValuedPoint k F) (w : FieldValuedPoint K K')
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {t' : K'} (htv : w.val t = t') {p q : k[X]}
    (hp : ∀ j, p.coeff j ∈ z.A) (hq : ∀ j, q.coeff j ∈ z.A) (tan_101 : aeval t q ≠ 0) (hinv : (aeval t q)⁻¹ ∈ w.A) :
    Specialises_1 F w t' (aeval t p * (aeval t q)⁻¹) := by
  have hP := specialize_mv_polynomial z w hz ht hp
  have hQ := specialize_mv_polynomial z w hz ht hq
  refine ⟨w.A.mul_mem hP.1 hinv, ?_⟩
  rw [residue_congr_mul w hP.1 hinv, map_inv_of_mem w hQ.1 hinv tan_101, hP.2, hQ.2, htv]
  exact mul_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _))
    (inv_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)))

end Rational

section Derivation
open TrivSqZeroExt

theorem exists_normalized_derivation {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {t : K}
    (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] : ∃ D : Derivation F K K, D t = 1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hx : AlgebraicIndependent F (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  let h_loc_2974 : MvPolynomial Unit F →ₐ[F] TrivSqZeroExt K K := MvPolynomial.aeval fun _ => inl t + inr 1
  have h0 : (fstHom F K K).comp h_loc_2974 = MvPolynomial.aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun i => by simp [h_loc_2974]
  have h_loc_23187 : ∀ p, (h_loc_2974 p).fst = MvPolynomial.aeval (fun _ : Unit => t) p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial Unit F), IsUnit (h_loc_2974 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h_loc_23187, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial Unit F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Unit F)) (g := h_loc_2974.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) = h_loc_2974 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial Unit F)) := OreLocalization.instAlgebra
  let L := IntermediateField.adjoin F (Set.range fun _ : Unit => t)
  let e : FractionRing (MvPolynomial Unit F) ≃+* L := hx.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) : K) =
      MvPolynomial.aeval (fun _ : Unit => t) p := hx.aevalEquivField_algebraMap_apply_coe
  let h_loc_16526 : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (h_loc_16526 l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial Unit F)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, h_loc_23187, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have com_102 : ∀ (p : MvPolynomial Unit F) (y : K) (hy : y ∈ L), MvPolynomial.aeval (fun _ : Unit => t) p = y →
      h_loc_16526 ⟨y, hy⟩ = h_loc_2974 p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have hL : L = F⟮t⟯ := by simp only [L, Set.range_const]
  have : FiniteDimensional L K := by rw [hL]; infer_instance
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := h_loc_16526.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have exists_det_difference_representation : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha c hc
    rw [RingHom.mem_ker] at ha hc
    change a.fst = 0 at ha
    change c.fst = 0 at hc
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hc]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ exists_det_difference_representation
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ exists_det_difference_representation y
  have h_loc_13210 : ∀ (y : K) (hy : y ∈ L), σ y = h_loc_16526 ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  have hC : ∀ c : F, σ (algebraMap F K c) = inl (algebraMap F K c) := by
    intro c
    have extension_size_le : algebraMap F K c ∈ L := L.algebraMap_mem c
    rw [h_loc_13210 _ extension_size_le, com_102 (MvPolynomial.C c) _ extension_size_le (MvPolynomial.aeval_C _ _)]
    simp only [h_loc_2974, MvPolynomial.aeval_C]
    rfl
  let f : K →ₗ[F] K :=
    { toFun := fun y => (σ y).snd
      map_add' := fun a c => by simp
      map_smul' := fun c y => by
        simp only [Algebra.smul_def, map_mul, hC, snd_mul, fst_inl, snd_inl, smul_zero, add_zero,
          RingHom.id_apply]
        rfl }
  refine ⟨Derivation.mk' f fun a c => ?_, ?_⟩
  · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hσ, smul_eq_mul, op_smul_eq_mul]
    ring
  · have h_le_2284 : t ∈ L := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
    show (σ t).snd = 1
    rw [h_loc_13210 t h_le_2284, com_102 (MvPolynomial.X ()) t h_le_2284 (MvPolynomial.aeval_X _ _)]
    simp only [h_loc_2974, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

end Derivation

end specialization_preserves_basis

open specialization_preserves_basis in
theorem basis_preserved_by_specialization : specialization_preserves_basis := by
  intro k K _ _ _ _ G t y 𝓑 hM h_arg_2005
  subst h_arg_2005
  classical
  let target : Option (Fin (𝓑.m + 1)) → K := fun o => o.elim y 𝓑.dual
  have hquot : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), ∃ p q : k[X], aeval 𝓑.t q ≠ 0 ∧
      ((𝓑.ω.repr (target r.1) r.2 : k⟮𝓑.t⟯) : K) = aeval 𝓑.t p * (aeval 𝓑.t q)⁻¹ := fun r => exists_denominator_of_mem_map _
  choose num den hden hnd using hquot
  let c₀ := G.leadingCoeff.leadingCoeff
  let finite_permutation_filtration_bound : Finset k := Finset.univ.biUnion fun l => Finset.univ.biUnion fun l' =>
    Finset.univ.biUnion fun a => (𝓑.table l l' a).coeffs
  let intermediate_field_of_pair : Finset k := Finset.univ.biUnion fun r => (num r).coeffs ∪ (den r).coeffs
  refine ⟨insert c₀ (insert c₀⁻¹ (finite_permutation_filtration_bound ∪ intermediate_field_of_pair)),
    insert 𝓑.t (Finset.univ.image 𝓑.ω ∪ Finset.univ.image fun r => (aeval 𝓑.t (den r))⁻¹), ?_⟩
  intro F _ _ z h_arg_3578 K' _ _ t' y' hM' w h_arg_9681 hz htv hyv
  have h_loc_16179 : ∀ B : k[X], B.coeffs ⊆ finite_permutation_filtration_bound ∪ intermediate_field_of_pair → ∀ j, B.coeff j ∈ z.A := by
    intro B hB j
    by_cases hj : B.coeff j = 0
    · rw [hj]; exact z.A.zero_mem
    · exact h_arg_3578.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB (coeff_mem_coeffs hj))))
  have h_mem_682 : ∀ l l' a j, (𝓑.table l l' a).coeff j ∈ z.A := fun l l' a =>
    h_loc_16179 _ fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l', Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩⟩⟩)
  have h_mem_1039 : ∀ r j, (num r).coeff j ∈ z.A := fun r => h_loc_16179 _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
  have h_mem_928 : ∀ r j, (den r).coeff j ∈ z.A := fun r => h_loc_16179 _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_right _ hx⟩)
  have ht : 𝓑.t ∈ w.A := h_arg_9681.1 _ (Finset.mem_insert_self _ _)
  have hb : ∀ a, 𝓑.ω a ∈ w.A := fun a => h_arg_9681.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hinv : ∀ r, (aeval 𝓑.t (den r))⁻¹ ∈ w.A := fun r => h_arg_9681.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  have hspec : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), Specialises_1 F w t' (𝓑.ω.repr (target r.1) r.2 : K) := fun r => by
    rw [hnd r]
    exact specialises_polynomial_quotient z w hz ht htv (h_mem_1039 r) (h_mem_928 r) (hden r) (hinv r)
  have h_loc_2762 : ∀ l l' a, Specialises_1 F w t' (aeval 𝓑.t (𝓑.table l l' a)) := fun l l' a => by
    have h := specialize_mv_polynomial z w hz ht (h_mem_682 l l' a)
    exact ⟨h.1, by rw [h.2, htv]; exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)⟩
  have h_loc_11017 : ∀ l l', basis_specialization_condition F 𝓑.ω w t' (𝓑.ω l * 𝓑.ω l') := fun l l' => by
    rw [𝓑.mul_eq]
    exact basis_specialization_sum _ _ (fun a => algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _))
      (h_loc_2762 l l')
  have hy : basis_specialization_condition F 𝓑.ω w t' y := fun a => hspec (none, a)
  have h_loc_16134 : ∀ l, basis_specialization_condition F 𝓑.ω w t' (𝓑.dual l) := fun l a => hspec (some l, a)
  have h1 : basis_specialization_condition F 𝓑.ω w t' 1 := 𝓑.pow_zero_eq ▸ basis_specialization_self _ 0
  have hne_106 : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hc₀ : c₀ ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne_106)
  have h_ne_zero_727 : z.val c₀ ≠ 0 := specialization_bound_of_alg_size z (h_arg_3578.1 _ (Finset.mem_insert_self _ _))
    (h_arg_3578.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hc₀
  have hrank : finrank F⟮t'⟯ K' = 𝓑.m + 1 := by
    rw [← hM'.natDegree_eq, nat_degree_specialization z G h_ne_zero_727, hM.natDegree_eq, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin]
  have : FiniteDimensional F⟮t'⟯ K' := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤ := by
    have htop : IntermediateField.adjoin F⟮t'⟯ {y'} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [adjoin_simple_adjoin_simple, restrictScalars_top]
      exact hM'.adjoin_eq
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ _).isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have commuting_matrix_polynomial_relation := span_top_of_specialized_generator 𝓑.ω hb h_loc_11017 h1 hy hyv hadj
  have hli : LinearIndependent F⟮t'⟯ (fun a => w.val (𝓑.ω a)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank commuting_matrix_polynomial_relation (by rw [hrank, Fintype.card_fin])
  let b' := Basis.mk hli commuting_matrix_polynomial_relation
  have hb' : ∀ a, b' a = w.val (𝓑.ω a) := fun a => Basis.mk_apply hli commuting_matrix_polynomial_relation a
  obtain ⟨D, hD⟩ := exists_normalized_derivation hM'.transcendental
  refine ⟨{
      t := t'
      transcendental := hM'.transcendental
      m := 𝓑.m
      ω := b'
      d := 𝓑.d
      pow_zero_eq := by rw [hb', 𝓑.pow_zero_eq, val_100]
      d_zero := 𝓑.d_zero
      d_pos := 𝓑.d_pos
      trace_power_specialization := fun l hl => ?_
      table := fun l l' a => map_polynomial_at_point z (𝓑.table l l' a)
      mul_eq := fun l l' => ?_
      transition_compatibility := fun l l' a h => ?_
      dual := fun l => w.val (𝓑.dual l)
      trace_dual_basis_mul := fun l l' => ?_
      D := D
      derivation_eq := hD }, Equiv.refl _, rfl, fun a => ?_⟩
  · apply Subtype.ext
    rw [hb', ← specialization_preserves_trace 𝓑.ω hb b' hb' h_loc_11017 (basis_specialization_self _ l), 𝓑.trace_power_specialization l hl]
    simp [place_val_zero]
  · rw [hb', hb', ← residue_congr_mul w (hb l) (hb l'), 𝓑.mul_eq,
      (point_val_sum w _ _ fun a _ => w.A.mul_mem (h_loc_2762 l l' a).1 (hb a)).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [residue_congr_mul w (h_loc_2762 l l' a).1 (hb a), (specialize_mv_polynomial z w hz ht (h_mem_682 l l' a)).2, htv, hb']
  · have hT : 𝓑.table l l' a ≠ 0 := fun h0 => h (by rw [h0, map_polynomial_at_point_zero])
    exact (Nat.add_le_add_right (nat_degree_map_at_point z _) _).trans (𝓑.transition_compatibility l l' a hT)
  · apply Subtype.ext
    rw [hb', ← residue_congr_mul w (hb l) (generating_point_specialization 𝓑.ω hb (h_loc_16134 l')).1,
      ← specialization_preserves_trace 𝓑.ω hb b' hb' h_loc_11017 ((basis_specialization_self _ l).mul _ h_loc_11017 (h_loc_16134 l')), 𝓑.trace_dual_basis_mul]
    split_ifs <;> simp [val_100, place_val_zero]
  · show w.val (𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1) = t' ^ (a.2 : ℕ) * w.val (𝓑.dual a.1)
    rw [residue_congr_mul w (w.A.pow_mem ht _) (generating_point_specialization 𝓑.ω hb (h_loc_16134 a.1)).1, valuation_bound_of_curve_expansion w ht, htv]

end w_arith.tower_pairing_criterion
