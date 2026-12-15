import P.BoundedOfVariableOrConstant_M22686
import P.ValuationExtensionBound_M13424

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial

namespace bounded_monic_presentation

theorem eval_eq_zero_of_factor {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (h_loc_22702 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (h_arg_9529 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have stable_subspace_of_commuting_span := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact h_loc_22702)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact h_arg_9529)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← stable_subspace_of_commuting_span, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem exists_irreducible_dvd_map_zero {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem eval_two_option_equiv_left_eq_aeval_1 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end bounded_monic_presentation

open bounded_monic_presentation in
theorem bounded_monic_presentation_holds : bounded_monic_presentation := by
  intro s F K _ _ _ W ϑ t hW ht h_ne_zero_73
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, h_arg_10073, h_loc_6378, h_ne_zero_1096⟩ := exists_irreducible_dvd_map_zero φ.toRingHom hW h_ne_zero_73
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h_arg_10073.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with h_arg_13208
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 h_arg_10073
  have h_loc_25072 : φ V = 0 := by
    rw [h_arg_13208, map_mul]
    exact mul_eq_zero_of_right _ h_ne_zero_1096
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have h_loc_22702 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, eval_two_option_equiv_left_eq_aeval_1]; exact h_loc_25072
  have h_irred_14 : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at h_loc_22702
    have hc : p.coeff 0 = 0 := hinj (by simpa using h_loc_22702)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact h_irred_14.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, h_loc_25072, hpos, fun b h_loc_7657 h_arg_9529 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ h_loc_6378
    rw [h_arg_13208, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [h_arg_13208, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := eval_eq_zero_of_factor (aeval t).toRingHom hinj h_irred_14 (hpdeg ▸ hpos) h_loc_22702 hb h_arg_9529
    omega

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.local_taylor_congruence w_arith.V.ParametricPolynomialPresentation
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open w_arith.V.EffectiveHeightBounds (ChartedDeformationData)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

def exists_algebraically_independent_lift : Prop := section_frame_intermediate_field_condition →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : FieldValuedPoint K F), ChartedDeformationData z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      polynomial_coordinate_family_condition (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def arithmetic_polynomial_family_condition_1 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded_1 g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    bounded_field_coordinates g ((g + 1) * (1 + ∑ k, ht (c k))) t

def bounded_specialization_preserving_vanishing (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded_1 g θ →
      height_polynomial_bound g W →
  height_polynomial_bound g B → (∀ l, height_polynomial_bound g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded_1 g (num f) ∧ Bounded_1 g (den f) ∧ eval_nested_mv_polynomial (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    eval_nested_mv_polynomial (algebraMap F K ∘ c) x (den f) ≠ 0) →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) W = 0 →
  nested_polynomial_relation (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) W →
  eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) B * x l =
    eval_polynomial_mv_polynomial (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      theta_value_entry_nonvanishing (G^[4] g) 𝓜 (witt_constraint_polynomials c) ∧ 𝓜.W = W ∧
      DifferentialGenericPoint 𝓜 (algebraMap F K ∘ c) (x ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          graded_configuration_bound (witt_constraint_polynomials c) c'' →
        DifferentialGenericPoint 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (eval_nested_mv_polynomial c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * eval_nested_mv_polynomial c'' (v' ∘ co) (den f) = eval_nested_mv_polynomial c'' (v' ∘ co) (num f)) ∧
          ∀ h, eval_nested_mv_polynomial (algebraMap F K ∘ c) x h = 0 → eval_nested_mv_polynomial c'' (v' ∘ co) h = 0

def growth_of_integral_polynomial_bound : Prop := intermediate_field_polynomial_condition_57 → field_elimination_condition → ∀ a G, is_monotone_majorant a G →
    integral_mv_polynomial_bound G → bounded_specialization_preserving_vanishing G

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial Matrix w_arith.V w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open w_arith.V.EffectiveHeightBounds (ChartedDeformationData)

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
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem map_polynomial_substitution_3 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem specialize_mv_polynomial {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : FieldValuedPoint K F) (x : ι → F)
    (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have com_102 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [FieldValuedPoint.val]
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

def canonical_field_point (F : Type) [Field F] : FieldValuedPoint F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem field_inclusion_apply {F : Type} [Field F] (f : F) : (canonical_field_point F).val f = f := by
  unfold FieldValuedPoint.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem subfield_closure_generators_eq_top (F : Type) [Field F] : Subfield.closure ((canonical_field_point F).A : Set F) = ⊤ := by
  simp [canonical_field_point]

theorem valuation_eval_congr {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : FieldValuedPoint K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (house_zero_2 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : polynomial_coordinate_family_condition T (fun i => subst c (ρ i)) x) :
    polynomial_coordinate_family_condition T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [coordinate_condition_iff] at hx ⊢
  refine ⟨fun i hi => by rw [aeval_substitution]; exact house_zero_2 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : complement_jacobian T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [complement_jacobian, Q, map_polynomial_substitution_3, pderiv_map, aeval_map_algebraMap]
  have blo_104 : complement_jacobian T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [complement_jacobian, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [blo_104, ← AlgHom.map_det, ← (specialize_mv_polynomial z x x' hc hx' Q.det).2, h]
  simp only [FieldValuedPoint.val, zero_mem, dite_true]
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

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

end

end
