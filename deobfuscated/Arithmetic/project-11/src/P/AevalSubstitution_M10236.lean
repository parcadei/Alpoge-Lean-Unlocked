import P.ArithmeticPolynomialFamilyCondition_M68366

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith MvPolynomial Matrix w_arith.V w_arith.V.EffectiveForm_1

namespace FieldTuple

def complement_jacobian {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_eq_sum_compl_of_zero {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (wed_100 : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [wed_100 l l.2, zero_mul]),
    zero_add]

theorem coordinate_condition_iff {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    polynomial_coordinate_family_condition T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (complement_jacobian T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (complement_jacobian T ρ x *ᵥ fun l => v l) i := by
    intro v wed_100 i
    rw [sum_eq_sum_compl_of_zero T v _ wed_100]
    simp only [complement_jacobian, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h dif_105 => ?_, fun dif_105 v wed_100 hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have h_loc_17048 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have wed_100 : v = 0 := h v h_loc_17048 fun i hi => by rw [key v h_loc_17048 ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun wed_100 j)
  · have hw : (complement_jacobian T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v wed_100 i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra eva_108
      exact dif_105 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, eva_108, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact wed_100 l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aeval_substitution {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (MultivariateArithmetic.exponential_integrability_inequality.subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add f g hf hg => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem map_polynomial_substitution_3 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : MultivariateArithmetic.exponential_integrability_inequality.subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (MultivariateArithmetic.exponential_integrability_inequality.subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add f g hf hg => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem specialize_mv_polynomial {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : w_arith.V.FieldValuedPoint K F)
    (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have com_102 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [w_arith.V.FieldValuedPoint.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← com_102]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← com_102]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, com_102, e2]
  exact ⟨(ev P).2, rfl⟩

def canonical_field_point (F : Type) [Field F] : w_arith.V.FieldValuedPoint F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem field_inclusion_apply {F : Type} [Field F] (f : F) : (canonical_field_point F).val f = f := by
  unfold w_arith.V.FieldValuedPoint.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem subfield_closure_generators_eq_top (F : Type) [Field F] : Subfield.closure ((canonical_field_point F).A : Set F) = ⊤ := by
  simp [canonical_field_point]

theorem valuation_eval_congr {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : w_arith.V.FieldValuedPoint K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (house_zero_2 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : polynomial_coordinate_family_condition T (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) x) :
    polynomial_coordinate_family_condition T (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [coordinate_condition_iff] at hx ⊢
  refine ⟨fun i hi => by rw [aeval_substitution]; exact house_zero_2 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i))
  have hJ' : complement_jacobian T (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [complement_jacobian, Q, map_polynomial_substitution_3, pderiv_map, aeval_map_algebraMap]
  have blo_104 : complement_jacobian T
      (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [complement_jacobian, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [blo_104, ← AlgHom.map_det, ← (specialize_mv_polynomial z x x' hc hx' Q.det).2, h]
  simp only [w_arith.V.FieldValuedPoint.val, zero_mem, dite_true]
  exact z.φ.map_zero

end FieldTuple

theorem number_field_polynomial_condition_holds_12 : exists_algebraically_independent_lift := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (FieldTuple.canonical_field_point F).val ∘ c = c :=
      funext fun k => FieldTuple.field_inclusion_apply (c k)
  obtain ⟨K, kappa3_1, h_arg_417, x', z, hloc, hconst, h_loc_18213, house_zero_2, hind, -⟩ :=
    hlift F F γ ι (FieldTuple.canonical_field_point F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (FieldTuple.subfield_closure_generators_eq_top F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [FieldTuple.field_inclusion_apply] using hconst f (Subring.mem_top _)
  have h_loc_11860 := FieldTuple.valuation_eval_congr z c ρ x x' hconst' h_loc_18213 house_zero_2 hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have h_inj_21 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have h_loc_24996 : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [h_loc_24996] at h_inj_21
  exact ⟨K, kappa3_1, h_arg_417, x', z, hloc, hconst', h_loc_18213, h_loc_11860, h_inj_21⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
