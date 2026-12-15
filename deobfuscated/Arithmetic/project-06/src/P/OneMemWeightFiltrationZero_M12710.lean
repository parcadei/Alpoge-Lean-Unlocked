module
public import P.PolynomialSizeBounds_M02302
import P.ContDiffClmApplyOfContDiff_M74472

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_bound_11
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.local_taylor_congruence
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem mem_weight_filtration_mono {x y : ℝ} (h : x ≤ y) {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 x) :
    Q ∈ weight_filtration_1 p dep K 1 y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem constant_mem_unit_weight_filtration (r : K) : (C r : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 :=
  mem_iff_support_weight_le.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [finrank_adjoin_le_card_of_galois_labels]

theorem one_mem_weight_filtration_zero_1 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 := by
  simpa using constant_mem_unit_weight_filtration (p := p) (dep := dep) (1 : K)

theorem variable_mem_weight_filtration_const_two (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 (exists_monic_division_degree_bound p v) :=
  mem_iff_support_weight_le.2 fun a ha => by
    have e : (X v : Pol_101 K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]

theorem prod_pow_mem_weight_filtration_1 {κ : Type} (s : Finset κ) (x : κ → Pol_101 K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ weight_filtration_1 p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ weight_filtration_1 p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_weight_filtration_1 {ι' : Type} {h_loc_2562 : ι' → ℕ} (x : RelationTerm dep → Pol_101 K h_loc_2562)
    (hx : ∀ v, x v ∈ weight_filtration_1 p h_loc_2562 K 1 (exists_monic_division_degree_bound p v)) {β : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 β) :
    aeval x Q ∈ weight_filtration_1 p h_loc_2562 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration (p := p) (dep := h_loc_2562) (Q.coeff a))
    (prod_pow_mem_weight_filtration_1 a.support x (fun v => a v) (fun v => exists_monic_division_degree_bound p v) fun v _ => hx v)
  refine mem_weight_filtration_mono ?_ h1
  have h2 := mem_iff_support_weight_le.1 hQ a ha
  simpa [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum] using h2

theorem eval_mem_weight_filtration_1 {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → Pol_101 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ weight_filtration_1 p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ weight_filtration_1 p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (Pol_101 K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := mul_mem_weight_filtration_add_2 (constant_mem_unit_weight_filtration (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (prod_pow_mem_weight_filtration_1 a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine mem_weight_filtration_mono ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem mul_coeff_mem_weight_filtration_1 {c c' : ℝ} {f g : Polynomial (Pol_101 K dep)}
    (hf : ∀ k, f.coeff k ∈ weight_filtration_1 p dep K 1 c) (hg : ∀ k, g.coeff k ∈ weight_filtration_1 p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ weight_filtration_1 p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_weight_filtration_add_2 (hf _) (hg _)

theorem prod_coeff_mem_weight_filtration {κ : Type} (s : Finset κ) (f : κ → Polynomial (Pol_101 K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ weight_filtration_1 p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ weight_filtration_1 p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact one_mem_weight_filtration_zero_1
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine mem_weight_filtration_mono (le_of_eq (by push_cast; ring)) (mul_coeff_mem_weight_filtration_1 (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem det_coeff_mem_weight_filtration {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (Pol_101 K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ weight_filtration_1 p dep K 1 c) : ∀ k, A.det.coeff k ∈ weight_filtration_1 p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := prod_coeff_mem_weight_filtration Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem charpoly_coeff_mem_weight_filtration {m : ℕ} (M : Matrix (Fin m) (Fin m) (Pol_101 K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ weight_filtration_1 p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ weight_filtration_1 p dep K 1 (m * c) :=
  det_coeff_mem_weight_filtration M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact mem_weight_filtration_mono hc one_mem_weight_filtration_zero_1
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def coordinate_relation_term_3 {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : RelationTerm fun _ : ι => n := ⟨(i, 0), hn⟩

def reindex_relation_term_2 {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : RelationTerm fun _ : ι => n) : RelationTerm fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem coordinate_relation_weight_eq {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    exists_monic_division_degree_bound p (coordinate_relation_term_3 hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [exists_monic_division_degree_bound, coordinate_relation_term_3]

theorem weight_preserved_by_reindex {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : RelationTerm fun _ : ι => n) :
    exists_monic_division_degree_bound p (reindex_relation_term_2 f u) = exists_monic_division_degree_bound p u := by
  simp [exists_monic_division_degree_bound, reindex_relation_term_2]

theorem aeval_mul_vec_of_mul_vec_eq_smul {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring


section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B)

theorem coeff_zero_nested_eval {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (eval_nested_mv_polynomial c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (eval_nested_mv_polynomial c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [eval_nested_mv_polynomial, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem map_eval_nested_mv_polynomial_1 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial (fun g => f (c g)) (fun i => f (x i)) P = f (eval_nested_mv_polynomial c x
        P) := by
  rw [eval_nested_mv_polynomial, eval_nested_mv_polynomial, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem eval_nested_map {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (eval_polynomial_mv_polynomial c x Θ a) := by
  rw [eval_polynomial_mv_polynomial, eval_polynomial_mv_polynomial, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (map_eval_nested_mv_polynomial_1 f c x)

theorem graded_configuration_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : graded_configuration_bound I c) : graded_configuration_bound I fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem satisfies_presentation_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : DifferentialGenericPoint 𝓜 c T Θ v) :
    DifferentialGenericPoint 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [map_eval_nested_mv_polynomial_1]; exact h1.map f, by rw [eval_nested_map, h2, map_zero],
    fun g => by rw [map_eval_nested_mv_polynomial_1, eval_nested_map, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (padic_matrix_set_transform p))

def constant_degree_atlas : MvPolynomial (γ ⊕ Fin s) ℤ →+* Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (coordinate_relation_term_3 hn
      i))

variable {p n hn c}

theorem eval_nested_witt_polynomial {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T (constant_degree_atlas p n hn c P) =
      (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T P).coeff 0 := by
  rw [coeff_zero_nested_eval]
  have h : (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T).toRingHom.comp (constant_degree_atlas p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [constant_degree_atlas, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact ev_variable T _
  exact DFunLike.congr_fun h P

theorem eval_constant_coeff_nested_polynomial {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (T : WittCoordinateLift p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (constant_degree_atlas p n hn c)).map (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (eval_polynomial_mv_polynomial (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T).toRingHom.comp (constant_degree_atlas p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (eval_nested_mv_polynomial (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact eval_nested_witt_polynomial T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, eval_polynomial_mv_polynomial, ← WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n)
  (c : γ → WittVector p (padic_matrix_set_transform p))

def localized_polynomial : Polynomial (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) :=
  (𝓜.W.map (constant_degree_atlas p n hn c)).map (algebraMap _ _)

theorem localized_polynomial_monic : (localized_polynomial 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem witt_lift_of_adjoin_root {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I) (hc : graded_configuration_bound
    I c) :
    ∃ (coordinate_comparison : WittCoordinateLift p (Fin s) (AdjoinRoot (localized_polynomial 𝓜 hn c)))
      (h_arg_11531 : WittVector p (AdjoinRoot (localized_polynomial 𝓜 hn c))) (valuation_eq_one_iff_mem_and_inv : WittCoordinateLift p Φ (AdjoinRoot
               (localized_polynomial 𝓜 hn c))),
      DifferentialGenericPoint 𝓜 (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) _) (c g)) coordinate_comparison h_arg_11531 valuation_eq_one_iff_mem_and_inv ∧
      (∀ P, ev (padic_matrix_set_transform p) (fun _ : Fin s => n) coordinate_comparison P =
        algebraMap _ _ (algebraMap _ (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) P)) ∧
      h_arg_11531.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (localized_polynomial 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (localized_polynomial 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (localized_polynomial 𝓜 hn c)
  set δ := constant_degree_atlas p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) A).injective p
  let ι : (Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let coordinate_comparison : WittCoordinateLift p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have h_loc_23 : ∀ P, ev (padic_matrix_set_transform p) (fun _ : Fin s => n) coordinate_comparison P =
      algebraMap _ A (algebraMap (Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (padic_matrix_set_transform p) (fun _ : Fin s => n) coordinate_comparison = (IsScalarTower.toAlgHom (padic_matrix_set_transform p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (padic_matrix_set_transform p) (Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [ev_variable]
      simp [coordinate_comparison, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) A) (c g)
  have hc' : graded_configuration_bound I c' := graded_configuration_map (WittVector.map (algebraMap (padic_matrix_set_transform p) A)) hc
  have hc0 : graded_configuration_bound I fun g => cc (c' g) := graded_configuration_map cc hc'
  set D := eval_nested_mv_polynomial c' coordinate_comparison 𝓜.dl with hD
  have h_loc_14607 : IsUnit (cc D) := by
    have h := eval_nested_witt_polynomial (hn := hn) (c := c) coordinate_comparison 𝓜.dl
    rw [h_loc_23] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have h_ne_zero_1249 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have h_loc_24324 : cc (eval_polynomial_mv_polynomial c' coordinate_comparison θ 𝓜.W) = 0 := by
    have h := eval_constant_coeff_nested_polynomial 𝓜 (hn := hn) (c := c) coordinate_comparison θ
    have exi_115 : (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) coordinate_comparison).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext h_loc_23
    rw [exi_115, ← Polynomial.map_map, h_ne_zero_1249] at h
    rw [show cc (eval_polynomial_mv_polynomial c' coordinate_comparison θ 𝓜.W) = (eval_polynomial_mv_polynomial c' coordinate_comparison θ 𝓜.W).coeff 0 from rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (localized_polynomial 𝓜 hn c)
  have hW' : IsUnit (cc (eval_polynomial_mv_polynomial c' coordinate_comparison θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := h_loc_14607
    have exists_ad_nilpotent_eigenvector_of_row_pairings := hM A (fun g => cc (c' g)) (fun i => cc (coordinate_comparison i)) (cc θ)
      (fun f => eval_polynomial_mv_polynomial (fun g => cc (c' g)) (fun i => cc (coordinate_comparison i)) (cc θ) (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [map_eval_nested_mv_polynomial_1, ← hu]; exact u.isUnit) (by rw [eval_nested_map, h_loc_24324])
      (fun f => by rw [map_eval_nested_mv_polynomial_1, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← eval_nested_map]
    exact exists_ad_nilpotent_eigenvector_of_row_pairings.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (eval_nested_mv_polynomial c' coordinate_comparison)
  obtain ⟨h_arg_11531, h_le_5124, h_arg_10130⟩ := intermediate_field_integrality_condition.local_taylor_congruence_1 p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact h_loc_24324)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have h_loc_23688 : IsUnit (D.coeff 0) := h_loc_14607
  obtain ⟨u, hu⟩ := h_loc_14607
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := intermediate_field_integrality_condition.local_taylor_congruence_1 p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using h_loc_23688)
  have hlo_117 : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨coordinate_comparison, h_arg_11531, fun f => y * eval_polynomial_mv_polynomial c' coordinate_comparison h_arg_11531 (𝓜.el f),
    ⟨⟨⟨D, y, hlo_117, by rw [mul_comm]; exact hlo_117⟩, rfl⟩,
      (by rw [eval_polynomial_mv_polynomial, ← Polynomial.eval_map]; exact h_le_5124),
      fun f => by rw [← mul_assoc, hlo_117, one_mul]⟩, h_loc_23, ?_⟩
  rw [h_arg_10130 0 one_pos, h_ne_zero_1249]

theorem localization_comparison_eq (hδ : constant_degree_atlas p n hn c 𝓜.dl ≠ 0)
    (coordinate_comparison : WittCoordinateLift p (Fin s) (AdjoinRoot (localized_polynomial 𝓜 hn c)))
    (h_loc_23 : ∀ P, ev (padic_matrix_set_transform p) (fun _ : Fin s => n) coordinate_comparison P =
      algebraMap _ _ (algebraMap _ (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (localized_polynomial 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (padic_matrix_set_transform p) Ω] (ψ : AdjoinRoot (localized_polynomial 𝓜 hn c) →ₐ[padic_matrix_set_transform p]
        Ω),
      Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (coordinate_comparison
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (localized_polynomial_monic 𝓜 hn c)
  have : Module.Free (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) (AdjoinRoot (localized_polynomial 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) (AdjoinRoot (localized_polynomial 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)))
  let WeightedIrreducibilityBounds := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (localized_polynomial 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := WeightedIrreducibilityBounds) y
  rw [hN, map_zero] at hL
  have h_loc_6260 : ¬ IsUnit (algebraMap (AdjoinRoot (localized_polynomial 𝓜 hn c)) WeightedIrreducibilityBounds y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (localized_polynomial
      𝓜 hn c)) WeightedIrreducibilityBounds y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (WeightedIrreducibilityBounds ⧸ m)
  let ψ : AdjoinRoot (localized_polynomial 𝓜 hn c) →+* Ω := (algebraMap (WeightedIrreducibilityBounds ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (localized_polynomial 𝓜 hn c)) WeightedIrreducibilityBounds))
  have h_loc_18357 : ψ y = 0 := by
    change algebraMap (WeightedIrreducibilityBounds ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (localized_polynomial 𝓜 hn
        c)) WeightedIrreducibilityBounds y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (padic_matrix_set_transform p) Ω := (ψ.comp (algebraMap (padic_matrix_set_transform p) (AdjoinRoot (localized_polynomial 𝓜 hn
      c)))).toAlgebra
  let h_loc_7732 : AdjoinRoot (localized_polynomial 𝓜 hn c) →ₐ[padic_matrix_set_transform p] Ω := { ψ with commutes' := fun r => rfl }
  have exi_115 : ∀ P, ev (padic_matrix_set_transform p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (coordinate_comparison i)) P =
      ψ (algebraMap _ (AdjoinRoot (localized_polynomial 𝓜 hn c)) (algebraMap _ (Localization.Away
          (constant_degree_atlas p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← h_loc_23]
    exact (map_coordinate_eval h_loc_7732 coordinate_comparison P).symm
  have hinj : Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) fun i => WittVector.map ψ (coordinate_comparison i))
      := by
    have h1 : Function.Injective (algebraMap (Pol_101 (padic_matrix_set_transform p) fun _ : Fin s => n) (Localization.Away
        (constant_degree_atlas p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (WeightedIrreducibilityBounds ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L WeightedIrreducibilityBounds))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (localized_polynomial 𝓜 hn c)) r) = ((algebraMap (WeightedIrreducibilityBounds ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L WeightedIrreducibilityBounds))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl))
          (AdjoinRoot (localized_polynomial 𝓜 hn c)) WeightedIrreducibilityBounds,
        ← IsScalarTower.algebraMap_apply (Localization.Away (constant_degree_atlas p n hn c 𝓜.dl)) L WeightedIrreducibilityBounds]
    intro P P' h_loc_18133
    rw [exi_115, exi_115, h4, h4] at h_loc_18133
    exact h1 (h2 (h3 h_loc_18133))
  exact hy Ω h_loc_7732 hinj h_loc_18357

end Universal

end w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_bound_11
