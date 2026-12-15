import P.AevalSubstitution_M98525
import P.EffectiveFormBoundMono_M51896

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.local_taylor_congruence w_arith.V.ParametricPolynomialPresentation
  w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open w_arith.V.EffectiveHeightBounds (ChartedDeformationData)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

namespace ArithmeticPolynomials_7

section Point
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_eq_hom (y : z.A) : z.val y = z.φ y := by
  simp [FieldValuedPoint.val]

theorem place_val_zero : z.val 0 = 0 := by
  simpa using val_eq_hom z 0

theorem residue_congr_mul {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := val_eq_hom z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← val_eq_hom, ← val_eq_hom] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def affine_point_eval {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def eval_subring_hom {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem coe_comp_affine_eval {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (affine_point_eval z hF c u hu) = eval_nested_mv_polynomial (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [affine_point_eval, eval_nested_mv_polynomial]
  · rintro (k | i) <;> simp [affine_point_eval, eval_nested_mv_polynomial]

theorem residue_comp_affine_eval {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (affine_point_eval z hF c u hu) = eval_nested_mv_polynomial c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [affine_point_eval, eval_nested_mv_polynomial]
  · rintro (k | i)
    · simp only [affine_point_eval, RingHom.comp_apply, eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_eq_hom]
      exact (hF _).2
    · simp only [affine_point_eval, RingHom.comp_apply, eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← val_eq_hom]

theorem subtype_comp_restricted_aeval {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (eval_subring_hom z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [eval_subring_hom]
  · intro i; simp [eval_subring_hom]

theorem specialization_comp_restricted_aeval {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (eval_subring_hom z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [eval_subring_hom, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_eq_hom]
    exact (hF f).2
  · intro i
    simp only [eval_subring_hom, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← val_eq_hom]

theorem eval_nested_map_specialize {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    eval_nested_mv_polynomial (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (eval_nested_mv_polynomial (algebraMap F K ∘ c) u P) =
        eval_nested_mv_polynomial c (z.val ∘ u) P := by
  have e1 : eval_nested_mv_polynomial (algebraMap F K ∘ c) u P = (affine_point_eval z hF c u hu P : K) :=
    (RingHom.congr_fun (coe_comp_affine_eval z hF c u hu) P).symm
  refine ⟨e1 ▸ (affine_point_eval z hF c u hu P).2, ?_⟩
  rw [e1, val_eq_hom, ← RingHom.comp_apply, residue_comp_affine_eval z hF c u hu]

theorem nested_eval_mem_and_residue {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    eval_polynomial_mv_polynomial (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (eval_polynomial_mv_polynomial (algebraMap F K ∘ c) u Θ q) = eval_polynomial_mv_polynomial c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (affine_point_eval z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (eval_nested_mv_polynomial (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← coe_comp_affine_eval z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (eval_nested_mv_polynomial c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← residue_comp_affine_eval z hF c u hu]
    · simp [ψ, val_eq_hom z ⟨Θ, hΘ⟩]
  have e1 : eval_polynomial_mv_polynomial (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_eq_hom, ← RingHom.comp_apply, h2]
  rfl

theorem polynomial_eval_mem_and_residue {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (eval_subring_hom z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtype_comp_restricted_aeval z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (specialization_comp_restricted_aeval z hF u hu) p
    · simp [ψ, val_eq_hom z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, val_eq_hom, ← RingHom.comp_apply, h2]
  rfl

end Point

section h_arg_6098
variable {γ σ F : Type} [Field F]

theorem eval_nested_clear_denominators {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    eval_nested_mv_polynomial c x P = aeval (Sum.elim c x) P := by
  rw [eval_nested_mv_polynomial, aeval_def, algebraMap_int_eq]
  rfl

theorem eval_nested_rename_left {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : eval_nested_mv_polynomial c x (rename (Sum.map j id) P) = eval_nested_mv_polynomial (c ∘ j) x P := by
  rw [eval_nested_clear_denominators, eval_nested_clear_denominators, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aeval_substitution {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = eval_nested_mv_polynomial (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, eval_nested_mv_polynomial]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [eval_nested_mv_polynomial]

theorem eval_subst_eq_eval_sum_vars (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = eval_nested_mv_polynomial c u P :=
  aeval_substitution c u P

theorem map_polynomial_substitution_3 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem coordinate_condition_subst_1 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : polynomial_coordinate_family_condition T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        polynomial_coordinate_family_condition T (fun i => subst c (ρ i)) x := by
  simpa only [polynomial_coordinate_family_condition, map_polynomial_substitution_3, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end h_arg_6098

section h_arg_768
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem embedding_index_eq (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def filtration_estimate_of_indep : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def homogeneous_matrix_action {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def specialize_to_univariate_1 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (filtration_estimate_of_indep e) P)).map (homogeneous_matrix_action c)

theorem eval_subst_eq_specialized_eval {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (specialize_to_univariate_1 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, specialize_to_univariate_1, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, specialize_to_univariate_1] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, specialize_to_univariate_1] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [filtration_estimate_of_indep, homogeneous_matrix_action, optionEquivLeft_X_some]
    · simp [filtration_estimate_of_indep, homogeneous_matrix_action, optionEquivLeft_X_none]
    · simp [filtration_estimate_of_indep, homogeneous_matrix_action, optionEquivLeft_X_some]

end h_arg_768

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem arithmetic_tuple_bound_mono {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : bounded_field_coordinates d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : bounded_field_coordinates d' r' t :=
  let ⟨H, h0, exists_weighted_homogeneous_monic_relation, hc, wed_100⟩ := h
  ⟨H, h0, exists_weighted_homogeneous_monic_relation.trans hd, fun α => (hc α).trans hr, wed_100⟩

theorem bounded_field_coordinates_of_specialization (relation : arithmetic_polynomial_family_condition_1) (z : FieldValuedPoint K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded_1 g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    bounded_field_coordinates g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set InseparableResidueComparison := specialize_to_univariate_1 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [embedding_index_eq]
  have hgen : InseparableResidueComparison.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← eval_subst_eq_specialized_eval, hw]
    exact hrel
  have eva_108 : InseparableResidueComparison ≠ 0 := by
    intro h0
    apply hP0
    have h1 := eval_subst_eq_specialized_eval e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (embedding_index_eq e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := InseparableResidueComparison.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ InseparableResidueComparison :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have matrix_comparison_of_local_data : InseparableResidueComparison.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr eva_108
  have hlo_118 : R.coeff 0 = InseparableResidueComparison.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have h_loc_19013 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, com_102⟩ := polynomial_eval_mem_and_residue z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [h_loc_19013, place_val_zero, hxe, hyv, Polynomial.eval₂_at_zero, hlo_118] at com_102
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (filtration_estimate_of_indep e) P)).coeff k
  have hq : InseparableResidueComparison.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((height_bound_option_equiv_left_1 (bounded_rename_of_le hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact matrix_comparison_of_local_data
  · rw [← hq]
    simpa using com_102.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem cube_le_majorant (hG : is_monotone_majorant a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold power_growth_bound
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem lem_100 (hG : is_monotone_majorant a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (cube_le_majorant hG b)

theorem le_iterate_of_growth (hG : is_monotone_majorant a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((lem_100 hG _).trans' (by omega))

theorem maj_100 (hG : is_monotone_majorant a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (le_iterate_of_growth hG d b')

theorem quadratic_product_le_majorant (hG : is_monotone_majorant a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (cube_le_majorant hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem mul_add_bound_of_quadratic {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

theorem normalized_gap_basis_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (wed_100 : theta_value_entry_nonvanishing g 𝓜 I) : theta_value_entry_nonvanishing g' 𝓜 I :=
  ⟨wed_100.1, wed_100.2.1, wed_100.2.2.1.trans h, effective_form_bound_mono h wed_100.2.2.2.1, height_polynomial_bound_mono h wed_100.2.2.2.2.1,
    fun f => height_polynomial_bound_mono h (wed_100.2.2.2.2.2.1 f), fun β => effective_form_bound_mono h (wed_100.2.2.2.2.2.2 β)⟩

theorem ht_nonneg_5 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem bounded_polynomial_height_estimate_1 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded_1 N θ) (h_le_2620 : height_polynomial_bound N el) (hdl : Bounded_1 N dl) {v : F}
    (hD : eval_nested_mv_polynomial c (x ∘ e) dl ≠ 0)
    (wed_100 : eval_nested_mv_polynomial c (x ∘ e) dl * v = eval_polynomial_mv_polynomial c (x ∘ e) (eval_nested_mv_polynomial c x θ) el) :
    Quo_100 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_loc_25116 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = eval_nested_mv_polynomial c (x ∘ e) P := by
    intro P
    rw [aeval_rename, eval_nested_clear_denominators, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      eval_nested_mv_polynomial c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_loc_25116 P
  have exists_weighted_homogeneous_monic_relation := h_le_2620.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine effective_form_bound_mono ?_ (bounded_sum_of_card_le_pow_two _ _ fun i hi =>
      effective_form_bound_mono (?_ : N + i * N ≤ N + N * N)
          (mv_polynomial_mul_bounded_add (bounded_rename_of_le (h_le_2620.2 i) _) (bounded_pow_1 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact effective_form_bound_mono (by nlinarith) (bounded_rename_of_le hdl _)
  · rw [h_loc_25116]
    exact hD
  · rw [h_loc_25116, wed_100]
    unfold eval_polynomial_mv_polynomial
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← eval_nested_clear_denominators]

end Model

end ArithmeticPolynomials_7

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.local_taylor_congruence w_arith.V.ParametricPolynomialPresentation
  w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1 w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel.ArithmeticPolynomials_7
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst section_frame_intermediate_field_condition)
open Fintype (card)

theorem arithmetic_condition_of_tangent_rank (tangent_finrank_eq_trdeg_of_adjoin_eq_top : exists_algebraically_independent_lift) (relation : arithmetic_polynomial_family_condition_1)
    (model : growth_of_integral_polynomial_bound) :
    arithmetic_polynomial_of_siegel_step := by
  intro hlift hme_109 hcover a G G' exists_square_parameter_configuration hquot h_loc_11860 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_arg_10512 hρ
    het hx0 hnd
  obtain ⟨h_le_3110, h_loc_102⟩ := exists_square_parameter_configuration
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_loc_21322, hind⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top hlift F γ ι s c e ρ x het
  have h_loc_18839 := coordinate_condition_subst_1 _ c ρ x' h_loc_21322
  obtain ⟨γ', _, c', j, θ, W, B, A, h_loc_1323, hθ, hW, hB, hA, h_monic_17, h_mem_588⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ h_loc_18839 hind
  dsimp only at h_mem_588
  obtain ⟨h_ne_zero_73, stable_subspace_of_commuting_span, h_arg_3744, hBA⟩ := h_mem_588
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_loc_22699 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, eval_nested_mv_polynomial (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (eval_nested_mv_polynomial (algebraMap F K ∘ c) x' P) = eval_nested_mv_polynomial c x P := by
    intro P
    have h := eval_nested_map_specialize z hF c x' hxA P
    rwa [hvx] at h
  have h_loc_25116 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      eval_nested_mv_polynomial (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          eval_nested_mv_polynomial (algebraMap F K ∘ c) x' P := by
    intro P
    rw [eval_nested_rename_left, Function.comp_assoc, h_loc_1323.1]
  have eva_108 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, eval_nested_mv_polynomial c x P ≠ 0 →
      eval_nested_mv_polynomial (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_loc_25116] at h0
    apply hP
    rw [← (hspec P).2, h0, place_val_zero]
  have h_le_2045 : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, place_val_zero])
  set g₁ := G g + a + g with hg₁
  have h_le_422 := lem_100 h_le_3110 g
  have h_le_5052 : g₁ ≤ G^[2] g := by
    have h := cube_le_majorant h_le_3110 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_loc_1323.2.1
    omega
  obtain ⟨Φ, _, 𝓜, eq_of_power_products_eq, co, sym, h_arg_12357, -, exists_ad_nilpotent_eigenvector_of_row_pairings, h_arg_7323, huniv⟩ :=
      model hme_109 hcover a G h_le_3110 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (effective_form_bound_mono (by omega) hθ) (height_polynomial_bound_mono (by omega) hW) (height_polynomial_bound_mono (by omega) hB)
    (fun l => height_polynomial_bound_mono (by omega) (hA l)) h_monic_17 hind h_le_2045
    (fun f => ⟨effective_form_bound_mono (by omega) (bounded_rename_of_le (hnd f).1 _),
      effective_form_bound_mono (by omega) (bounded_rename_of_le (hnd f).2.1 _), eva_108 _ (hnd f).2.2.1,
          eva_108 _ (hnd f).2.2.2⟩)
    h_ne_zero_73 stable_subspace_of_commuting_span h_arg_3744 hBA
  set N := G^[4] g₁ with hN
  have h_le_5182 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact maj_100 h_le_3110 le_rfl h_le_5052
  have exists_strip_exp_power : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (maj_100 h_le_3110 hi le_rfl).trans (h_loc_102 g)
  have h_le_4422 : G g ≤ N := by
    have h := maj_100 h_le_3110 (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have polynomial_matrix_identity_2 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact exists_strip_exp_power 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => ht_nonneg_5 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_loc_1323.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_1323.2.1) (by positivity)
  by_cases h_loc_19869 : eval_nested_mv_polynomial c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply exists_ad_nilpotent_eigenvector_of_row_pairings.1.ne_zero
      rw [← aeval_substitution, h0, map_zero]
    have h_mem_816 : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [eval_subst_eq_eval_sum_vars]
      exact h_loc_19869
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) h_arg_12357.2.2.2.1 hsub h_mem_816
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (quadratic_product_le_majorant h_le_3110 (by omega) (h_le_4422.trans h_le_5182)).trans polynomial_matrix_identity_2
    refine arithmetic_tuple_bound_mono hrel (h_le_5182.trans (exists_strip_exp_power 6 (by omega))) ?_
    have := mul_add_bound_of_quadratic (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_le_1518 : G g ≤ G' g := by
    have h := exists_strip_exp_power 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_arg_1714 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 g h ∧ eval_nested_mv_polynomial c x h = 0 ∧
      eval_nested_mv_polynomial (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, log_height_linear_family, hh'⟩ := h_arg_1714
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, h_loc_15554⟩ := h_loc_11860 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh h_loc_18839
    rw [aeval_substitution c x' h] at h_loc_15554
    have hrel := bounded_field_coordinates_of_specialization relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, log_height_linear_family]) h_loc_15554
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := lem_100 h_le_3110 (G g); omega)
      (exists_strip_exp_power 2 (by omega))
    refine arithmetic_tuple_bound_mono hrel h_le_1518 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_arg_1714
    obtain ⟨h_mem_2477, h_loc_18413⟩ := eval_nested_map_specialize z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [h_loc_22699] at h_loc_18413
    obtain ⟨h_loc_6425, h_arg_2762⟩ := eval_nested_map_specialize z hF c' x' hxA θ
    rw [hvx] at h_arg_2762
    have h_loc_4404 : ∀ f, eq_of_power_products_eq f ∈ z.A ∧
        eval_nested_mv_polynomial c' (x ∘ e) 𝓜.dl * z.val (eq_of_power_products_eq f) = eval_polynomial_mv_polynomial c' (x ∘ e) (eval_nested_mv_polynomial c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_mem_1426, h_loc_15349⟩ := nested_eval_mem_and_residue z hF c' (x' ∘ e) (fun i => hxA _) h_loc_6425 (𝓜.el f)
      rw [h_loc_22699, h_arg_2762] at h_loc_15349
      have hinv : (eval_nested_mv_polynomial (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_mem_2477 (by rw [h_loc_18413]; exact h_loc_19869)
      have hmem : eq_of_power_products_eq f ∈ z.A := by
        have h := exists_ad_nilpotent_eigenvector_of_row_pairings.2.2 f
        have hq : eq_of_power_products_eq f = (eval_nested_mv_polynomial (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            eval_polynomial_mv_polynomial (algebraMap F K ∘ c') (x' ∘ e) (eval_nested_mv_polynomial (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ exists_ad_nilpotent_eigenvector_of_row_pairings.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_mem_1426
      refine ⟨hmem, ?_⟩
      rw [← h_loc_18413, ← residue_congr_mul z h_mem_2477 hmem, exists_ad_nilpotent_eigenvector_of_row_pairings.2.2 f, h_loc_15349]
    have hWx : eval_polynomial_mv_polynomial c' (x ∘ e) (eval_nested_mv_polynomial c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_loc_13454⟩ := nested_eval_mem_and_residue z hF c' (x' ∘ e) (fun i => hxA _) h_loc_6425 𝓜.W
      rw [h_loc_22699, h_arg_2762, exists_ad_nilpotent_eigenvector_of_row_pairings.2.1, place_val_zero] at h_loc_13454
      exact h_loc_13454.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, eval_nested_mv_polynomial c' x θ, fun f => z.val (eq_of_power_products_eq f),
        co, sym,
      ⟨h_loc_1323.1, h_loc_1323.2.1.trans h_le_1518, fun k => (h_loc_1323.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_1518) (by positivity))⟩,
      normalized_gap_basis_mono (h_le_5182.trans (exists_strip_exp_power 6 (by omega))) h_arg_12357,
          ⟨isUnit_iff_ne_zero.mpr h_loc_19869, hWx, fun f => (h_loc_4404 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show eq_of_power_products_eq (co l) = x' l from congrFun h_arg_7323 l, (hx l).2]
    · intro f
      have hq := bounded_polynomial_height_estimate_1 c' x e θ (𝓜.el f) 𝓜.dl (effective_form_bound_mono h_le_4422 hθ)
          (h_arg_12357.2.2.2.2.2.1 f)
        h_arg_12357.2.2.2.1 h_loc_19869 (h_loc_4404 f).2
      have h_loc_19600 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_loc_19600
      simp only [Sum.elim_inl, Sum.elim_inr] at h_loc_19600
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (cube_le_majorant h_le_3110 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := maj_100 h_le_3110 (i := 2) (j := 2) le_rfl h_le_5182
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_le_3110.1 hsq) h
      have polynomial_matrix_identity : G g ≤ G^[8] g := by
        have h := maj_100 h_le_3110 (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have rational_field_compatibility : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_loc_102 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (quadratic_product_le_majorant h_le_3110 (by omega) polynomial_matrix_identity).trans rational_field_compatibility
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => ht_nonneg_5 _
      rw [← add_assoc] at h_loc_19600
      exact h_loc_19600.trans (mul_add_bound_of_quadratic hS hX hC hM)
    · intro S _ c'' T Θ v' h_exists_135 h_loc_14615
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_exists_135 h_loc_14615
      refine ⟨h1, fun f => ?_, fun h hh log_height_linear_family => ?_⟩
      · simpa only [eval_nested_rename_left] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_loc_25116]; exact h_arg_1714 h hh log_height_linear_family)
        rwa [eval_nested_rename_left] at h4

end w_arith.V.CoprimeSumHypotheses
