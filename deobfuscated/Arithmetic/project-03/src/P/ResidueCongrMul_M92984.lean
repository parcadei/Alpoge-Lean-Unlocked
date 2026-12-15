module
public import P.TangentMinorCrossIdentity_M43764

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial IntermediateField w_arith.V

namespace FieldAdjunction_1

section Values
variable {K L : Type} [Field K] [Field L]

theorem val_eq_hom_of_mem (z : FieldValuedPoint K L) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [FieldValuedPoint.val, hx]

theorem place_val_zero (z : FieldValuedPoint K L) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]
  exact map_zero z.φ

theorem val_100 (z : FieldValuedPoint K L) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem _)]
  exact map_one z.φ

def push {F : Type} [Field F] (L : Type) [Field L] [Algebra F L] (z : FieldValuedPoint K F) : FieldValuedPoint K L :=
  ⟨z.A, (algebraMap F L).comp z.φ⟩

theorem push_val {F : Type} [Field F] [Algebra F L] (z : FieldValuedPoint K F) (x : K) :
    (push L z).val x = algebraMap F L (z.val x) := by
  by_cases h : x ∈ z.A
  · simp [FieldValuedPoint.val, push, h]; rfl
  · simp [FieldValuedPoint.val, push, h]
end Values

section Spec
variable {k F : Type} [Field k] [Field F]

theorem coeff_map_polynomial_at_point (z : FieldValuedPoint k F) (B : k[X]) (j : ℕ) : (map_polynomial_at_point z B).coeff j = z.val (B.coeff j) := by
  rw [map_polynomial_at_point, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, place_val_zero]

theorem coeff_specialization_2 (z : FieldValuedPoint k F) (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = map_polynomial_at_point z (G.coeff i) := by
  rw [spec, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    ext j
    rw [coeff_map_polynomial_at_point, coeff_zero, coeff_zero, place_val_zero]

variable {L : Type} [Field L] [Algebra F L]

theorem map_polynomial_at_point_push (z : FieldValuedPoint k F) (B : k[X]) : map_polynomial_at_point (push L z) B = (map_polynomial_at_point z B).map (algebraMap F L) := by
  ext j
  rw [coeff_map_polynomial_at_point, coeff_map, coeff_map_polynomial_at_point, push_val]

theorem spec_push (z : FieldValuedPoint k F) (G : k[X][X]) :
    spec (push L z) G = (spec z G).map (mapRingHom (algebraMap F L)) := by
  ext1 i
  rw [coeff_specialization_2, coeff_map, coeff_specialization_2, map_polynomial_at_point_push]
  rfl

theorem eval_map_eq_eval_ring_hom (P : F[X][X]) (a b : L) :
    (P.map (mapRingHom (algebraMap F L))).evalEval a b = P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b := by
  rw [evalEval, eval_map, ← coe_evalRingHom, hom_eval₂]
  congr 1
  · refine ringHom_ext (fun c => ?_) ?_ <;> simp
  · simp

theorem eval_eval_eq_sum_support (z : FieldValuedPoint k L) (P : k[X][X]) (a b : L) :
    (spec z P).evalEval a b = ∑ i ∈ P.support, (map_polynomial_at_point z (P.coeff i)).eval a * b ^ i := by
  simp [spec, evalEval, eval_finsetSum, eval_monomial]
end Spec


section Eval
variable {k E L : Type} [Field k] [Field E] [Algebra k E] [Field L]

theorem place_aeval {z : FieldValuedPoint E L} {z₀ : FieldValuedPoint k L} (hO : Over z z₀) (B : k[X]) (hB : ∀ j, B.coeff j ∈ z₀.A)
    {u : E} (hu : u ∈ z.A) : aeval u B ∈ z.A ∧ z.val (aeval u B) = (map_polynomial_at_point z₀ B).eval (z.val u) := by
  let s : z.A := ∑ j ∈ B.support, ⟨algebraMap k E (B.coeff j), (hO _ (hB j)).1⟩ * ⟨u, hu⟩ ^ j
  have hs : (s : E) = aeval u B := by
    simp only [s, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [val_eq_hom_of_mem z (hs ▸ s.2)]
  have : (⟨aeval u B, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, map_polynomial_at_point, eval_finsetSum]
  simp only [s, map_sum, map_mul, map_pow, eval_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← val_eq_hom_of_mem, ← val_eq_hom_of_mem, (hO _ (hB j)).2]

theorem eval_mem_and_val {z : FieldValuedPoint E L} {z₀ : FieldValuedPoint k L} (hO : Over z z₀) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ z₀.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧
      z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) = (spec z₀ P).evalEval (z.val t) (z.val y) := by
  have hc := fun i => place_aeval hO (P.coeff i) (hP i) ht
  let s : z.A := ∑ i ∈ P.support, ⟨aeval t (P.coeff i), (hc i).1⟩ * ⟨y, hy⟩ ^ i
  have hs : (s : E) = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
    simp only [s, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [val_eq_hom_of_mem z (hs ▸ s.2)]
  have : (⟨_, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, eval_eval_eq_sum_support]
  simp only [s, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← val_eq_hom_of_mem, ← val_eq_hom_of_mem, (hc i).2]
end Eval

section Ring
variable {K L : Type} [Field K] [Field L]

theorem residue_congr_mul (z : FieldValuedPoint K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (mul_mem ha hb), ← map_mul]
  rfl

theorem specialization_bound_of_alg_size (z : FieldValuedPoint K L) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := residue_congr_mul z hx hx'
  rw [mul_inv_cancel₀ h0, val_100, h, zero_mul] at this
  exact one_ne_zero this

theorem val_aeval_div (z : FieldValuedPoint K L) {x p q : K} (hx : x ∈ z.A) (hq : q ∈ z.A) (hq' : q⁻¹ ∈ z.A) (h0 : q ≠ 0)
    (h : x = p / q) : z.val x = z.val (p) / z.val q := by
  have hp : p = x * q := by rw [h, div_mul_cancel₀ _ h0]
  rw [hp, residue_congr_mul z hx hq, mul_div_cancel_right₀ _ (specialization_bound_of_alg_size z hq hq' h0)]
end Ring

section Adjoin
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_bivariate_eval_of_mem_adjoin {t y x : E} (hx : x ∈ Algebra.adjoin k {t, y}) :
    ∃ P : k[X][X], x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨C X, by simp⟩
    · exact ⟨X, by simp⟩
  | algebraMap c => exact ⟨C (C c), by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P + Q, by rw [eval₂_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P * Q, by rw [eval₂_mul]⟩

theorem exists_factor_of_residue_zero {t y x : E} (hx : x ∈ k⟮t, y⟯) : ∃ P Q : k[X][X],
    Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ≠ 0 ∧
      x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y / Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.mp hx
  obtain ⟨P, rfl⟩ := exists_bivariate_eval_of_mem_adjoin hr
  obtain ⟨Q, rfl⟩ := exists_bivariate_eval_of_mem_adjoin hs
  by_cases h : Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [h, div_zero, eval₂_zero, zero_div]
  · exact ⟨P, Q, h, rfl⟩

open Classical in
def exceptional_specializations (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).support.image (P.coeff i).coeff

theorem coeff_mem_of_exceptional_mem {S : Subring k} (P : k[X][X]) (h : ∀ c ∈ exceptional_specializations P, c ∈ S) (i j : ℕ) :
    (P.coeff i).coeff j ∈ S := by
  classical
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · refine h _ ?_
      simp only [exceptional_specializations, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨i, hi, j, hj, rfl⟩
    · rw [notMem_support_iff.mp hj]
      exact zero_mem S
  · rw [notMem_support_iff.mp hi, coeff_zero]
    exact zero_mem S
end Adjoin

section Derivative
variable {k F : Type} [Field k] [Field F]

theorem map_polynomial_at_point_zero (z : FieldValuedPoint k F) : map_polynomial_at_point z 0 = 0 := by
  simp [map_polynomial_at_point]

theorem specialize_derivative (z : FieldValuedPoint k F) (P : k[X][X]) (hP : ∀ i j, (P.coeff i).coeff j ∈ z.A) :
    spec z (derivative P) = derivative (spec z P) := by
  ext i j
  have hn : ∀ (R : Type) [CommRing R] (q : R[X]), (q * ((i : R[X]) + 1)).coeff j = q.coeff j * ((i : R) + 1) :=
    fun R _ q => by rw [show ((i : R[X]) + 1) = C ((i : R) + 1) by simp, coeff_mul_C]
  rw [coeff_specialization_2, coeff_derivative, coeff_derivative, coeff_specialization_2, coeff_map_polynomial_at_point, hn, hn, coeff_map_polynomial_at_point]
  have hc := hP (i + 1) j
  have hi : ((i : k) + 1) ∈ z.A := add_mem (natCast_mem _ i) (one_mem _)
  rw [residue_congr_mul z hc hi, val_eq_hom_of_mem z hi]
  congr 1
  have : (⟨(i : k) + 1, hi⟩ : z.A) = (i : z.A) + 1 := Subtype.ext (by push_cast; rfl)
  rw [this, map_add, map_natCast, map_one]
end Derivative

section Hom
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

theorem derivation_aeval_eq_sum (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (p : F[X]) (a : K) :
    σ (aeval a p) = aeval (σ a) p := by
  rw [aeval_def, hom_eval₂, aeval_def]
  congr 1
  exact RingHom.ext hσ

theorem map_eval₂ (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (P : F[X][X]) (a b : K) :
    σ (P.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b) = P.eval₂ (aeval (σ a) : F[X] →ₐ[F] L).toRingHom (σ b) := by
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => derivation_aeval_eq_sum σ hσ p a

theorem eq_on_adjoin_simple (σ τ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c)
    (hτ : ∀ c : F, τ (algebraMap F K c) = algebraMap F L c) {s : K} (hs : σ s = τ s) {x : K} (hx : x ∈ F⟮s⟯) :
    σ x = τ x := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff F x).mp hx
  rw [map_div₀, map_div₀, derivation_aeval_eq_sum σ hσ, derivation_aeval_eq_sum σ hσ, derivation_aeval_eq_sum τ hτ, derivation_aeval_eq_sum τ hτ, hs]
end Hom

section Algebraic
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem eval₂_mem {S : IntermediateField F L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) (P : F[X][X]) :
    P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b ∈ S := by
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hb _)
  change aeval a (P.coeff i) ∈ S
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => smul_mem _ (pow_mem ha _)

theorem is_algebraic_of_specialized_root {a b : L} (ha : IsAlgebraic F a) (P : F[X][X])
    (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0) (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0) :
    IsAlgebraic F b := by
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  let f : F[X] →+* algebraicClosure F L := (aeval (⟨a, haS⟩ : algebraicClosure F L)).toRingHom
  have hf : (algebraMap (algebraicClosure F L) L).comp f = (aeval a : F[X] →ₐ[F] L).toRingHom :=
    ringHom_ext (fun c => by simp [f]) (by simp [f])
  refine IsAlgebraic.restrictScalars F (S := algebraicClosure F L) ⟨P.map f, fun h => hP ?_, ?_⟩
  · rw [← hf, ← Polynomial.map_map, h, Polynomial.map_zero]
  · rw [aeval_def, eval₂_map, hf]
    exact hb

theorem transcendental_ratio_specialization {a b : L} (P Q R : F[X][X]) (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0)
    (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0)
    (hx : Transcendental F (Q.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b /
      R.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b)) : Transcendental F a := by
  intro ha
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  have h_le_3715 : b ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr (is_algebraic_of_specialized_root ha P hP hb)
  exact hx (mem_algebraicClosure_iff.mp (div_mem (eval₂_mem haS h_le_3715 Q) (eval₂_mem haS h_le_3715 R)))
end Algebraic

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def eval_adjoin_simple (s : K) : F[X] →+* F⟮s⟯ := (aeval (AdjoinSimple.gen F s)).toRingHom

theorem coe_adjoin_polynomial (s : K) (g : F[X]) : ((eval_adjoin_simple s g : F⟮s⟯) : K) = aeval s g := by
  simp [eval_adjoin_simple]

theorem adjoin_map_injective_of_transcendental {s : K} (hs : Transcendental F s) : Function.Injective (eval_adjoin_simple (F := F) s) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra eva_108
  have hg' : aeval s g = 0 := by rw [← coe_adjoin_polynomial, hg]; rfl
  exact hs ⟨g, eva_108, hg'⟩

def transcendental_adjoin_equiv {L : Type} [Field L] [Algebra F L] {s : K} {s' : L} (hs : Transcendental F s)
    (hs' : Transcendental F s') : F⟮s⟯ ≃ₐ[F] F⟮s'⟯ :=
  (RatFunc.algEquivOfTranscendental s hs).symm.trans (RatFunc.algEquivOfTranscendental s' hs')

theorem adjoin_map_polynomial {L : Type} [Field L] [Algebra F L] {s : K} {s' : L}
    (hs : Transcendental F s) (hs' : Transcendental F s') (g : F[X]) :
    transcendental_adjoin_equiv hs hs' (eval_adjoin_simple s g) = eval_adjoin_simple s' g := by
  simp [transcendental_adjoin_equiv, eval_adjoin_simple, RatFunc.algEquivOfTranscendental_symm_aeval,
    RatFunc.algEquivOfTranscendental_algebraMap]

theorem aeval_map_adjoin (P : F[X][X]) (s w : K) :
    aeval w (P.map (eval_adjoin_simple s)) = P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext fun g => coe_adjoin_polynomial s g

theorem adjoin_top_of_base_extension {s w : K} (h : F⟮s, w⟯ = ⊤) : (↥F⟮s⟯)⟮w⟯ = ⊤ := by
  apply restrictScalars_injective F
  rw [adjoin_simple_adjoin_simple, restrictScalars_top]
  exact h

theorem is_integral_of_monic_relation {P : F[X][X]} {s w : K} (hP : P.map (eval_adjoin_simple s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : IsIntegral F⟮s⟯ w :=
  IsAlgebraic.isIntegral ⟨_, hP, by rw [aeval_map_adjoin, hw]⟩

theorem linear_independent_smul_generator {s w : K} (h : F⟮s, w⟯ = ⊤) (hw : IsIntegral F⟮s⟯ w) :
    Module.finrank F⟮s⟯ K = (minpoly F⟮s⟯ w).natDegree := by
  rw [← adjoin.finrank hw, adjoin_top_of_base_extension h, finrank_top']

theorem algebraic_size_bound {P : F[X][X]} {s w : K} (hP : P.map (eval_adjoin_simple s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : (minpoly F⟮s⟯ w).natDegree ≤ P.natDegree :=
  (natDegree_le_of_dvd (minpoly.dvd _ _ (by rw [aeval_map_adjoin, hw])) hP).trans natDegree_map_le

variable {G : F[X][X]} {t y : K}

theorem finite_dimensional_of_algebraic_subextension (h : IntegralProjectiveFamily G t y) : FiniteDimensional F⟮t⟯ K :=
  Module.finite_of_finrank_pos (h.natDegree_eq ▸ h.natDegree_pos)

theorem integral_of_projective_family (h : IntegralProjectiveFamily G t y) : IsIntegral F⟮t⟯ y := by
  have := finite_dimensional_of_algebraic_subextension h
  exact IsIntegral.of_finite _ _

theorem nat_degree_map_of_projective_family (h : IntegralProjectiveFamily G t y) : (G.map (eval_adjoin_simple t)).natDegree = G.natDegree := by
  refine natDegree_map_of_leadingCoeff_ne_zero _ ?_
  rw [map_ne_zero_iff _ (adjoin_map_injective_of_transcendental h.transcendental)]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h.natDegree_pos)

theorem map_eq_minpoly_mul_constant (h : IntegralProjectiveFamily G t y) :
    ∃ c : F⟮t⟯, c ≠ 0 ∧ G.map (eval_adjoin_simple t) = minpoly F⟮t⟯ y * C c := by
  obtain ⟨Q, hQ⟩ := minpoly.dvd F⟮t⟯ y (by rw [aeval_map_adjoin]; exact h.root)
  have hP : G.map (eval_adjoin_simple t) ≠ 0 := by
    intro h0
    have hd := nat_degree_map_of_projective_family h
    rw [h0, natDegree_zero] at hd
    have := h.natDegree_pos
    omega
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have exists_weighted_homogeneous_monic_relation : Q.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    have hm : (minpoly F⟮t⟯ y).natDegree = G.natDegree := by
      rw [h.natDegree_eq, ← linear_independent_smul_generator h.adjoin_eq (integral_of_projective_family h)]
    rw [natDegree_mul (minpoly.ne_zero (integral_of_projective_family h)) h_ne_zero_368, nat_degree_map_of_projective_family h, hm] at hd
    omega
  refine ⟨Q.coeff 0, fun h0 => h_ne_zero_368 ?_, ?_⟩
  · rw [eq_C_of_natDegree_eq_zero exists_weighted_homogeneous_monic_relation, h0, C_0]
  · rw [hQ, ← eq_C_of_natDegree_eq_zero exists_weighted_homogeneous_monic_relation]

theorem eval_of_nested_relation [CharZero F] (h : IntegralProjectiveFamily G t y) :
    (derivative G).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  obtain ⟨c, hc, hG⟩ := map_eq_minpoly_mul_constant h
  have hsep : (minpoly F⟮t⟯ y).Separable := (minpoly.irreducible (integral_of_projective_family h)).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ y)
  rw [← aeval_map_adjoin, ← Polynomial.derivative_map, hG, derivative_mul, derivative_C, mul_zero,
    add_zero, map_mul, aeval_C]
  exact mul_ne_zero hd ((_root_.map_ne_zero _).mpr hc)

theorem minpoly_eval_eq_zero (h : IntegralProjectiveFamily G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (G.map (eval_adjoin_simple t)).eval₂ φ x = 0) : (minpoly F⟮t⟯ y).eval₂ φ x = 0 := by
  obtain ⟨c, hc, hG⟩ := map_eq_minpoly_mul_constant h
  rw [hG, eval₂_mul, eval₂_C] at hx
  exact (mul_eq_zero.mp hx).resolve_right ((_root_.map_ne_zero φ).mpr hc)

def projective_adjoin_root_equiv (h : IntegralProjectiveFamily G t y) : K ≃ₐ[F⟮t⟯] AdjoinRoot (minpoly F⟮t⟯ y) :=
  (topEquiv.symm.trans (equivOfEq (adjoin_top_of_base_extension h.adjoin_eq).symm)).trans
    (adjoinRootEquivAdjoin F⟮t⟯ (integral_of_projective_family h)).symm

theorem minpoly_map_eq_root (h : IntegralProjectiveFamily G t y) : projective_adjoin_root_equiv h y = AdjoinRoot.root (minpoly F⟮t⟯ y) := by
  have hy : equivOfEq (adjoin_top_of_base_extension h.adjoin_eq).symm (topEquiv.symm y) = AdjoinSimple.gen F⟮t⟯ y := rfl
  simp only [projective_adjoin_root_equiv, AlgEquiv.trans_apply, hy, adjoinRootEquivAdjoin_symm_apply_gen]

def exists_countable_compatible_extension (h : IntegralProjectiveFamily G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : K →+* L :=
  (AdjoinRoot.lift φ x hx).comp (projective_adjoin_root_equiv h : K →+* AdjoinRoot (minpoly F⟮t⟯ y))

theorem extension_algebra_map (h : IntegralProjectiveFamily G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) (a : F⟮t⟯) :
    exists_countable_compatible_extension h φ x hx (algebraMap F⟮t⟯ K a) = φ a := by
  have hc : (projective_adjoin_root_equiv h : K →+* AdjoinRoot (minpoly F⟮t⟯ y)) (algebraMap F⟮t⟯ K a) =
      AdjoinRoot.of _ a :=
    (projective_adjoin_root_equiv h).commutes a
  simp only [exists_countable_compatible_extension, RingHom.coe_comp, Function.comp_apply, hc, AdjoinRoot.lift_of]

theorem extension_apply_generator (h : IntegralProjectiveFamily G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : exists_countable_compatible_extension h φ x hx y = x := by
  simp [exists_countable_compatible_extension, minpoly_map_eq_root]
end Model

section Push
variable {k E F L : Type} [Field k] [Field E] [Algebra k E] [Field F] [Field L] [Algebra F L]

theorem aeval_mem_and_value {z : FieldValuedPoint E L} {irreducibility_scalar : FieldValuedPoint k F} (hO : Over z (push L irreducibility_scalar)) (B : k[X])
    (hB : ∀ j, B.coeff j ∈ irreducibility_scalar.A) {u : E} (hu : u ∈ z.A) :
    aeval u B ∈ z.A ∧ z.val (aeval u B) = aeval (z.val u) (map_polynomial_at_point irreducibility_scalar B) := by
  obtain ⟨h1, h2⟩ := place_aeval hO B hB hu
  rw [map_polynomial_at_point_push, eval_map, ← aeval_def] at h2
  exact ⟨h1, h2⟩

theorem eval_eval_mem_point_ring {z : FieldValuedPoint E L} {irreducibility_scalar : FieldValuedPoint k F} (hO : Over z (push L irreducibility_scalar)) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ irreducibility_scalar.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧ z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) =
      (spec irreducibility_scalar P).eval₂ (aeval (z.val t) : F[X] →ₐ[F] L).toRingHom (z.val y) := by
  obtain ⟨h1, h2⟩ := eval_mem_and_val hO P hP ht hy
  rw [spec_push, eval_map_eq_eval_ring_hom] at h2
  exact ⟨h1, h2⟩
end Push

section Degree
variable {k F L : Type} [Field k] [Field F] [Field L]

theorem map_monic_at_point_ne_zero (z : FieldValuedPoint k F) {B : k[X]} (hB : B.Monic) : map_polynomial_at_point z B ≠ 0 := by
  intro h
  have := coeff_map_polynomial_at_point z B B.natDegree
  rw [h, coeff_zero, hB.coeff_natDegree, val_100] at this
  exact zero_ne_one this

theorem nat_degree_specialization (z : FieldValuedPoint k F) {G : k[X][X]} (h : map_polynomial_at_point z G.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · rw [coeff_specialization_2, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_polynomial_at_point_zero]
  · rwa [coeff_specialization_2]

theorem spec_map_ne_zero_of_leading_coeff (z : FieldValuedPoint k F) {G : k[X][X]} (f : F[X] →+* L) (h : f (map_polynomial_at_point z G.leadingCoeff) ≠ 0) :
    (spec z G).map f ≠ 0 := by
  intro h0
  apply h
  rw [leadingCoeff, ← coeff_specialization_2, ← coeff_map, h0, coeff_zero]

theorem rational_eval_of_projective_valuation [Algebra F L] {x : L} (hx : Transcendental F x) {p : F[X]} (hp : p ≠ 0) : aeval x p ≠ 0 :=
  fun h => hx ⟨p, hp, h⟩
end Degree

theorem degree_le_of_simple_root_subset {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g μ : Polynomial Ω} (hg : g ≠ 0) (hμ : μ ≠ 0)
    (h : ∀ x, g.IsRoot x → (derivative g).eval x ≠ 0 ∧ μ.IsRoot x) : g.natDegree ≤ μ.natDegree := by
  classical
  have hnd : g.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [count_roots]
    by_cases hr : g.IsRoot x
    · exact not_lt.mp fun hlt => (h x hr).1 ((one_lt_rootMultiplicity_iff_isRoot hg).mp hlt).2
    · rw [rootMultiplicity_eq_zero hr]
      exact zero_le_one
  calc g.natDegree = g.roots.card := IsAlgClosed.card_roots_eq_natDegree.symm
    _ = g.roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnd).symm
    _ ≤ μ.roots.toFinset.card := Finset.card_le_card fun x hx => by
        rw [Multiset.mem_toFinset, mem_roots hg] at hx
        rw [Multiset.mem_toFinset, mem_roots hμ]
        exact (h x hx).2
    _ ≤ μ.roots.card := Multiset.toFinset_card_le _
    _ ≤ μ.natDegree := card_roots' _

end FieldAdjunction_1
end Corollaries_1.Curves_1
