import P.ArithmeticPolynomialFamilyCondition_M68366
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith MvPolynomial NumberField _root_.AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints
open Fintype (card)

namespace ArithmeticPolynomials_7

section Point
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom (y : z.A) : z.val y = z.φ y := by
  simp [w_arith.V.FieldValuedPoint.val]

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
    z.A.subtype.comp (affine_point_eval z hF c u hu) = eval_sum_vars (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [affine_point_eval, eval_sum_vars]
  · rintro (k | i) <;> simp [affine_point_eval, eval_sum_vars]

theorem residue_comp_affine_eval {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (affine_point_eval z hF c u hu) = eval_sum_vars c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [affine_point_eval, eval_sum_vars]
  · rintro (k | i)
    · simp only [affine_point_eval, RingHom.comp_apply, eval_sum_vars, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_eq_hom]
      exact (hF _).2
    · simp only [affine_point_eval, RingHom.comp_apply, eval_sum_vars, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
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
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_eq_hom]
    exact (hF f).2
  · intro i
    simp only [eval_subring_hom, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← val_eq_hom]

theorem eval_nested_map_specialize {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    eval_sum_vars (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (eval_sum_vars (algebraMap F K ∘ c) u
        P) =
        eval_sum_vars c (z.val ∘ u) P := by
  have e1 : eval_sum_vars (algebraMap F K ∘ c) u P = (affine_point_eval z hF c u hu P : K) :=
    (RingHom.congr_fun (coe_comp_affine_eval z hF c u hu) P).symm
  refine ⟨e1 ▸ (affine_point_eval z hF c u hu P).2, ?_⟩
  rw [e1, val_eq_hom, ← RingHom.comp_apply, residue_comp_affine_eval z hF c u hu]

theorem nested_eval_mem_and_residue {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    eval_parameter_polynomial (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (eval_parameter_polynomial (algebraMap F K ∘ c) u Θ q) = eval_parameter_polynomial c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (affine_point_eval z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (eval_sum_vars (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← coe_comp_affine_eval z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (eval_sum_vars c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← residue_comp_affine_eval z hF c u hu]
    · simp [ψ, val_eq_hom z ⟨Θ, hΘ⟩]
  have e1 : eval_parameter_polynomial (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_eq_hom, ← RingHom.comp_apply, h2]
  rfl

theorem polynomial_eval_mem_and_residue {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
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
    eval_sum_vars c x P = aeval (Sum.elim c x) P := by
  rw [eval_sum_vars, aeval_def, algebraMap_int_eq]
  rfl

theorem eval_nested_rename_left {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : eval_sum_vars c x (rename (Sum.map j id) P) = eval_sum_vars (c
        ∘ j) x P := by
  rw [eval_nested_clear_denominators, eval_nested_clear_denominators, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aeval_substitution {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = eval_sum_vars (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [MultivariateArithmetic.exponential_integrability_inequality.subst, eval_sum_vars]
  | add p q hp hq => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [eval_sum_vars]

theorem eval_subst_eq_eval_sum_vars (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = eval_sum_vars c u P :=
  aeval_substitution c u P

theorem map_polynomial_substitution_3 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    MultivariateArithmetic.exponential_integrability_inequality.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (MultivariateArithmetic.exponential_integrability_inequality.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem coordinate_condition_subst_1 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : polynomial_coordinate_family_condition T (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst (algebraMap F K ∘ c) (ρ i)) x) :
        polynomial_coordinate_family_condition T (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) x := by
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
    aeval (fun o => o.elim y fun t => w (index e t)) (MultivariateArithmetic.exponential_integrability_inequality.subst c P) =
        (specialize_to_univariate_1 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, specialize_to_univariate_1, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        specialize_to_univariate_1] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        specialize_to_univariate_1] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [filtration_estimate_of_indep, homogeneous_matrix_action, optionEquivLeft_X_some]
    · simp [filtration_estimate_of_indep, homogeneous_matrix_action, optionEquivLeft_X_none]
    · simp [filtration_estimate_of_indep, homogeneous_matrix_action, optionEquivLeft_X_some]

end h_arg_768

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem arithmetic_tuple_bound_mono {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : tuple_height_bound_1 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : tuple_height_bound_1 d' r' t :=
  let ⟨H, h0, exists_weighted_homogeneous_monic_relation, hc, wed_100⟩ := h
  ⟨H, h0, exists_weighted_homogeneous_monic_relation.trans hd, fun α => (hc α).trans hr, wed_100⟩

theorem bounded_field_coordinates_of_specialization (relation : arithmetic_polynomial_family_condition_1) (z : w_arith.V.FieldValuedPoint K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded_1 g P) (hP0 :
        MultivariateArithmetic.exponential_integrability_inequality.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = 0) :
    tuple_height_bound_1 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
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
  have hq : InseparableResidueComparison.coeff k = MultivariateArithmetic.exponential_integrability_inequality.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1
      (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le hP _)).2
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
  ⟨hq.1.trans h, fun k => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono h (hq.2 k)⟩

theorem normalized_gap_basis_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (wed_100 : theta_value_entry_nonvanishing g 𝓜 I) : theta_value_entry_nonvanishing g' 𝓜 I :=
  ⟨wed_100.1, wed_100.2.1, wed_100.2.2.1.trans h, MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono h wed_100.2.2.2.1,
      height_polynomial_bound_mono h wed_100.2.2.2.2.1,
    fun f => height_polynomial_bound_mono h (wed_100.2.2.2.2.2.1 f), fun β =>
        MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono h (wed_100.2.2.2.2.2.2 β)⟩

theorem ht_nonneg_5 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem bounded_polynomial_height_estimate_1 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded_1 N θ) (h_le_2620 : height_polynomial_bound N el) (hdl : Bounded_1 N dl) {v : F}
    (hD : eval_sum_vars c (x ∘ e) dl ≠ 0)
    (wed_100 : eval_sum_vars c (x ∘ e) dl * v = eval_parameter_polynomial c (x ∘ e) (eval_sum_vars c x θ) el)
             :
    Quo_100 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_loc_25116 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = eval_sum_vars c (x ∘ e) P := by
    intro P
    rw [aeval_rename, eval_nested_clear_denominators, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      eval_sum_vars c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_loc_25116 P
  have exists_weighted_homogeneous_monic_relation := h_le_2620.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono ?_ (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two
        _ _ fun i hi =>
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (?_ : N + i * N ≤ N + N * N)
          (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.mv_polynomial_mul_bounded_add (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le
              (h_le_2620.2 i) _) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_pow_1 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono
      (by nlinarith) (MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_rename_of_le hdl _)
  · rw [h_loc_25116]
    exact hD
  · rw [h_loc_25116, wed_100]
    unfold eval_parameter_polynomial
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← eval_nested_clear_denominators]

end Model

end ArithmeticPolynomials_7

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
