import P.PointNeZeroOfHomogeneousRelations_M83732
import P.ExistsAlgClosedValuationExtension_M81951
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace ValuedFieldExtensions_6.ValuationExtension_4
open MvPolynomial IntermediateField E291425
noncomputable section
variable {κ Ψ Ω L ι A σ : Type} [Field κ] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

def ad_kernel_stable {R : Type} [CommRing R] (y : ι → R) (p : A × ι) : MvPolynomial (A × ι × ι) R :=
  ∑ j, (X (p.1, p.2, j) - X (p.1, j, p.2)) * C (y j)
def padic_matrix_polynomial_condition {R : Type} [CommRing R] (y : ι → R) (P : MvPolynomial (A × ι) R) : Prop := aeval (ad_kernel_stable y) P = 0
def tensor_subspace_condition (u : A × ι → L) (z : ι → L) : Prop := ∀ a, ∑ i, u (a, i) * z i = 0
def isi_100 (O : ValuationSubring L) (P : MvPolynomial σ L) : O.ValueGroup := P.support.sup fun α => O.valuation (P.coeff α)

theorem map_aeval_coordinates {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (y : ι → R) (P : MvPolynomial (A × ι) R) :
    map f (aeval (ad_kernel_stable y) P) = aeval (ad_kernel_stable (f ∘ y)) (map f P) := by
  have hs : ∀ p : A × ι, map f (ad_kernel_stable y p) = ad_kernel_stable (f ∘ y) p := fun p => by
    simp [ad_kernel_stable, map_sum, map_mul, map_sub, map_X, map_C]
  induction P using MvPolynomial.induction_on with
  | C a => simp [map_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, aeval_X, map_X, hs]
theorem padic_polynomial_map_iff (f : Ω →+* L) (y : ι → Ω) (P : MvPolynomial (A × ι) Ω) : padic_matrix_polynomial_condition (f ∘ y) (map f P) ↔ padic_matrix_polynomial_condition y P := by
  unfold padic_matrix_polynomial_condition
  rw [← map_aeval_coordinates]
  exact map_eq_zero_iff _ (map_injective f f.injective)
theorem padic_condition_specialize [Algebra κ Ω] [Algebra κ L] {x : σ → Ω} {x' : σ → L} (h : eval_eq_zero_of_mapped_theta_vanishing κ x ≤ eval_eq_zero_of_mapped_theta_vanishing κ x') (f : ι → MvPolynomial σ κ)
    (P : MvPolynomial (A × ι) (MvPolynomial σ κ))
    (wed_100 : padic_matrix_polynomial_condition (fun i => aeval x (f i)) (map (aeval x : MvPolynomial σ κ →ₐ[κ] Ω).toRingHom P)) :
    padic_matrix_polynomial_condition (fun i => aeval x' (f i)) (map (aeval x' : MvPolynomial σ κ →ₐ[κ] L).toRingHom P) := by
  unfold padic_matrix_polynomial_condition at wed_100 ⊢
  have e1 := map_aeval_coordinates (aeval x : MvPolynomial σ κ →ₐ[κ] Ω).toRingHom f P
  have e2 := map_aeval_coordinates (aeval x' : MvPolynomial σ κ →ₐ[κ] L).toRingHom f P
  rw [show (fun i => aeval x' (f i)) = (aeval x' : MvPolynomial σ κ →ₐ[κ] L).toRingHom ∘ f from rfl, ← e2]
  rw [show (fun i => aeval x (f i)) = (aeval x : MvPolynomial σ κ →ₐ[κ] Ω).toRingHom ∘ f from rfl, ← e1] at wed_100
  ext α
  rw [coeff_map, MvPolynomial.coeff_zero]
  have hx : (aeval (ad_kernel_stable f) P).coeff α ∈ eval_eq_zero_of_mapped_theta_vanishing κ x := by
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
    have := congrArg (fun Q => Q.coeff α) wed_100
    rwa [coeff_map, MvPolynomial.coeff_zero] at this
  have hx' := h hx
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at hx'
  exact hx'
theorem eval_kernel_polynomial_eq_coordinate [DecidableEq ι] {z : ι → L} {j₀ : ι} (degree_budget : z j₀ ≠ 0) {u : A × ι → L} (hu : tensor_subspace_condition u z) (p : A × ι) :
    eval (fun s : A × ι × ι => if s.2.2 = j₀ then u (s.1, s.2.1) / z j₀ else 0) (ad_kernel_stable z p) = u p := by
  obtain ⟨a, i⟩ := p
  simp only [ad_kernel_stable, map_sum, map_mul, map_sub, eval_X, eval_C, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [div_mul_cancel₀ _ degree_budget]
  by_cases hi : i = j₀
  · subst hi
    simp only [ite_true, div_mul_eq_mul_div, ← Finset.sum_div, hu a, zero_div, sub_zero]
  · simp [hi]
theorem eval_eq_zero_of_tensor_subspace {z : ι → L} (hz : z ≠ 0) {P : MvPolynomial (A × ι) L} (h : padic_matrix_polynomial_condition z P) {u : A × ι → L} (hu : tensor_subspace_condition u z) :
    eval u P = 0 := by
  classical
  obtain ⟨j₀, degree_budget⟩ := Function.ne_iff.mp hz
  set w : A × ι × ι → L := fun s => if s.2.2 = j₀ then u (s.1, s.2.1) / z j₀ else 0
  have key : eval w (aeval (ad_kernel_stable z) P) = eval u P := by
    rw [aeval_eq_bind₁]
    change aeval w (bind₁ (ad_kernel_stable z) P) = _
    have hwu : (fun p => aeval w (ad_kernel_stable z p)) = u := funext fun p => eval_kernel_polynomial_eq_coordinate degree_budget hu p
    rw [aeval_bind₁, hwu]
    rfl
  rw [← key]
  unfold padic_matrix_polynomial_condition at h
  rw [h, map_zero]
theorem kernel_evaluation_satisfies_tensor_condition (z : ι → L) (s : A × ι × ι → L) :
    tensor_subspace_condition (fun p => eval s (ad_kernel_stable z p)) z := by
  intro a
  simp only [ad_kernel_stable, map_sum, map_mul, map_sub, eval_X, eval_C, Finset.sum_mul, sub_mul,
    Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem polynomial_condition_of_vanishing [Infinite L] {z : ι → L} {P : MvPolynomial (A × ι) L} (h : ∀ u, tensor_subspace_condition u z → eval u P = 0) :
    padic_matrix_polynomial_condition z P := by
  refine MvPolynomial.funext fun s => ?_
  rw [map_zero]
  exact (comp_aeval_apply (R := L) (ad_kernel_stable z) (aeval s) P).trans (h _ (kernel_evaluation_satisfies_tensor_condition z s))
theorem padic_condition_smul_iff {z : ι → L} {P : MvPolynomial (A × ι) L} (h : padic_matrix_polynomial_condition z P) (c : L) : padic_matrix_polynomial_condition (c • z) P := by
  unfold padic_matrix_polynomial_condition at h ⊢
  have hs : (fun p => aeval (fun s => C c * X s) (ad_kernel_stable z p)) = ad_kernel_stable (A := A) (c • z) := by
    funext p
    simp only [ad_kernel_stable, map_sum, map_mul, map_sub, aeval_X, aeval_C, Pi.smul_apply, smul_eq_mul, algebraMap_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hs, ← comp_aeval_apply, h, map_zero]

omit [Fintype ι] in
theorem aeval_smul_eq_aeval_homogeneous_sum [Algebra Ψ Ω] {K : Type} [Field K] [Algebra Ψ K] [Algebra Ω K]
    [IsScalarTower Ψ Ω K] (T : K) (y : ι → Ω) (P : MvPolynomial ι Ψ) :
    aeval (fun i => T * algebraMap Ω K (y i)) P = Polynomial.aeval T
      (∑ n ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial n (aeval y (homogeneousComponent n P))) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_homogeneous_scale_1 (homogeneousComponent_isHomogeneous n P) T (fun i => algebraMap Ω K (y i)),
    Polynomial.aeval_monomial, mul_comm]
  exact congrArg (· * T ^ n) (aeval_algebraMap_apply K y _)

omit [Fintype ι] in
theorem aeval_smul_eq_zero_iff_components [Algebra Ψ Ω] {K : Type} [Field K] [Algebra Ψ K] [Algebra Ω K]
    [IsScalarTower Ψ Ω K] {T : K} (hT : Transcendental Ω T) (y : ι → Ω) (P : MvPolynomial ι Ψ) :
    aeval (fun i => T * algebraMap Ω K (y i)) P = 0 ↔ ∀ n, aeval y (homogeneousComponent n P) = 0 := by
  rw [aeval_smul_eq_aeval_homogeneous_sum]
  constructor
  · intro h n
    have h0 := congrArg (Polynomial.coeff · n) (transcendental_iff.1 hT _ h)
    by_cases hn : n ≤ P.totalDegree
    · simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hn] using h0
    · rw [homogeneousComponent_eq_zero n P (not_le.1 hn), map_zero]
  · intro h
    simp [h]

theorem homogeneous_relations_iff_generic_scaling [Algebra Ψ Ω] [Algebra Ψ L] {K : Type} [Field K] [Algebra Ψ K] [Algebra Ω K] [IsScalarTower Ψ Ω K] {T : K}
    (hT : Transcendental Ω T) (y : ι → Ω) (z : ι → L) :
    homogeneous_family_principle Ψ y z ↔ eval_eq_zero_of_mapped_theta_vanishing Ψ (fun i => T * algebraMap Ω K (y i)) ≤ eval_eq_zero_of_mapped_theta_vanishing Ψ z := by
  constructor
  · intro h P hP
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at hP ⊢
    have hn := (aeval_smul_eq_zero_iff_components hT y P).1 hP
    rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun n _ => h n _ (homogeneousComponent_isHomogeneous n P) (hn n)
  · intro h m P hP hy
    have hmem : P ∈ eval_eq_zero_of_mapped_theta_vanishing Ψ (fun i => T * algebraMap Ω K (y i)) := by
      simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
      rw [aeval_homogeneous_scale_1 hP T (fun i => algebraMap Ω K (y i))]
      rw [show (fun i => algebraMap Ω K (y i)) = algebraMap Ω K ∘ y from rfl, aeval_algebraMap_apply, hy,
        map_zero, mul_zero]
    simpa only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] using h hmem
theorem homogeneous_family_smul [Algebra Ψ Ω] (y : ι → Ω) (c : Ω) : homogeneous_family_principle Ψ y (c • y) := by
  intro m P hP h0
  have h : aeval (fun i => c * y i) P = c ^ m * aeval y P := aeval_homogeneous_scale_1 hP c y
  change aeval (fun i => c * y i) P = 0
  rw [h, h0, mul_zero]
theorem homogeneous_family_trans [Algebra Ψ Ω] [Algebra Ψ L] {K : Type} [Field K] [Algebra Ψ K] {y : ι → Ω} {z : ι → L} {w : ι → K}
    (h : homogeneous_family_principle Ψ y z) (h' : homogeneous_family_principle Ψ z w) : homogeneous_family_principle Ψ y w := fun m P hP h0 => h' m P hP (h m P hP h0)
theorem homogeneous_family_equiv [Algebra Ψ Ω] [Algebra Ψ L] (j : Ω →ₐ[Ψ] L) (y : ι → Ω) : homogeneous_family_principle Ψ y (j ∘ y) ∧ homogeneous_family_principle Ψ (j ∘ y) y := by
  have key : ∀ P : MvPolynomial ι Ψ, aeval (j ∘ y) P = j (aeval y P) := fun P => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  refine ⟨fun m P _ h0 => ?_, fun m P _ h0 => ?_⟩
  · rw [key, h0, map_zero]
  · rw [key] at h0
    exact (map_eq_zero_iff j j.toRingHom.injective).1 h0
theorem padic_condition_of_base_change [Algebra Ψ Ω] [Algebra Ψ L] {y : ι → Ω} {z : ι → L} (h : homogeneous_family_principle Ψ y z) {P : MvPolynomial (A × ι) Ψ}
    (wed_100 : padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) P)) : padic_matrix_polynomial_condition z (map (algebraMap Ψ L) P) := by
  have hT : Transcendental Ω (RatFunc.X : RatFunc Ω) := by
    rw [← RatFunc.algebraMap_X]
    exact (transcendental_algebraMap_iff (R := Ω) (RatFunc.algebraMap_injective Ω)).2 (Polynomial.transcendental_X Ω)
  have local_valuation_transfer_of_variable_family := (homogeneous_relations_iff_generic_scaling (K := RatFunc Ω) hT y z).1 h
  have hK : padic_matrix_polynomial_condition ((RatFunc.X : RatFunc Ω) • (algebraMap Ω (RatFunc Ω) ∘ y)) (map (algebraMap Ψ (RatFunc Ω)) P) := by
    have h1 := (padic_polynomial_map_iff (algebraMap Ω (RatFunc Ω)) y _).2 wed_100
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq] at h1
    exact padic_condition_smul_iff h1 _
  have key := padic_condition_specialize (κ := Ψ) (x := fun i => (RatFunc.X : RatFunc Ω) * algebraMap Ω (RatFunc Ω) (y i))
    (x' := z) local_valuation_transfer_of_variable_family X (map C P)
  simp only [aeval_X, MvPolynomial.map_map] at key
  have hc : ∀ {M : Type} [Field M] [Algebra Ψ M] (x : ι → M),
      (aeval x : MvPolynomial ι Ψ →ₐ[Ψ] M).toRingHom.comp C = algebraMap Ψ M := fun x => by
    ext; simp
  rw [hc, hc] at key
  exact key hK

section count
variable [Fintype A] [Algebra κ L]
theorem algebraic_over_adjoin_of_top {F : Type} [Field F] [Algebra κ F] {s : Set F}
    (hs : IntermediateField.adjoin κ s = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin κ s) F := by
  refine ⟨fun a => ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff]
  have ha : a ∈ IntermediateField.adjoin κ s := hs ▸ IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨a, ha⟩ : IntermediateField.adjoin κ s)

theorem algebraic_independent_of_integral_generators {F : Type} [Field F] [Algebra κ F] {y : σ → F}
    (hy : IntermediateField.adjoin κ (Set.range y) = ⊤) {m : ℕ} (hm : Algebra.trdeg κ F = m)
    (l : Fin m → F) (hl : ∀ i, IsIntegral (Algebra.adjoin κ (Set.range l)) (y i)) :
    AlgebraicIndependent κ l := by
  have hF := algebraic_over_adjoin_of_top hy
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range l)) F := ⟨fun a =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (fun z hz => by
      obtain ⟨i, rfl⟩ := hz.1
      exact (hl i).isAlgebraic) (hF.isAlgebraic a)⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ l (by simp [hm])).1

theorem eq_zero_of_valuation_independence [Infinite κ] {y : ι → L} (h : (Fintype.card A : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators y)) {P : MvPolynomial (A × ι) κ}
    (wed_100 : padic_matrix_polynomial_condition y (map (algebraMap κ L) P)) : P = 0 := by
  classical
  by_cases hy : y = 0
  · subst hy
    have h0 : trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators (0 : ι → L)) = 0 := by
      have : Algebra.IsAlgebraic κ (IntermediateField.adjoin κ (exists_intermediate_field_with_indep_generators (0 : ι → L))) :=
        IntermediateField.isAlgebraic_adjoin fun x ⟨i, j, hx⟩ => by simp [hx, isIntegral_zero]
      exact trdeg_eq_zero
    have hA : Fintype.card A = 0 := by exact_mod_cast le_zero_iff.mp (h0 ▸ h)
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
    rw [eq_C_of_isEmpty P] at wed_100 ⊢
    unfold padic_matrix_polynomial_condition at wed_100
    simpa using wed_100
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  set F := IntermediateField.adjoin κ (exists_intermediate_field_with_indep_generators y)
  let z : ι → F := fun i => ⟨y i / y j, IntermediateField.subset_adjoin κ _ ⟨i, j, rfl⟩⟩
  have coordinate_height_bound_one : z j = 1 := Subtype.ext (div_self hj)
  have htop : IntermediateField.adjoin κ (Set.range z) = ⊤ := by
    refine eq_top_iff.mpr fun a _ => ?_
    have is_unit_of_matrix_base_change : (IntermediateField.adjoin κ (Set.range z)).map F.val = F := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        exact (z i).2
      · rintro _ ⟨i, k, rfl⟩
        rw [← div_div_div_cancel_right₀ hj (y i) (y k)]
        exact div_mem (IntermediateField.subset_adjoin κ _ ⟨i, rfl⟩)
          (IntermediateField.subset_adjoin κ _ ⟨k, rfl⟩)
    have : (a : L) ∈ (IntermediateField.adjoin κ (Set.range z)).map F.val := by
      rw [is_unit_of_matrix_base_change]
      exact a.2
    simp only [IntermediateField.mem_map] at this
    obtain ⟨b, hb, hba⟩ := this
    exact (Subtype.ext hba : b = a) ▸ hb
  have hfin : Algebra.trdeg κ F < Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (alg := algebraic_over_adjoin_of_top htop) κ (Set.range z)).trans_lt
      (Set.finite_range z).lt_aleph0
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
  have hm' : trdeg_of_independent_coordinate_polynomials κ (Set.range z) = m := by
    unfold trdeg_of_independent_coordinate_polynomials
    rw [htop, IntermediateField.topEquiv.trdeg_eq]
    exact hm
  have hcard : Fintype.card A ≤ m := by
    have h' : (Fintype.card A : Cardinal) ≤ m := hm ▸ h
    exact_mod_cast h'
  let g : A × ι → Fin m × ι := Prod.map ((Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb hcard)) id
  have hg : Function.Injective g := (Function.Embedding.injective _).prodMap Function.injective_id
  by_contra hP
  have hP' : map (algebraMap κ F) (rename g P) ≠ 0 := by
    intro h0
    apply hP
    apply rename_injective g hg
    apply map_injective (algebraMap κ F) (algebraMap κ F).injective
    simpa using h0
  obtain ⟨c, hc, hint⟩ := homogeneous_ideal_dependence (k := κ) (K := κ) z m hm' _ hP'
  let l : Fin m → F := fun b => ∑ i, c (b, i) • z i
  have hind : AlgebraicIndependent κ l := algebraic_independent_of_integral_generators htop hm l hint
  have h_loc_12225 : padic_matrix_polynomial_condition z (map (algebraMap κ F) P) := by
    rw [← padic_polynomial_map_iff F.val.toRingHom]
    have hyz : (F.val.toRingHom ∘ z) = (y j)⁻¹ • y := by
      funext i
      simp [z, div_eq_inv_mul]
    have hcomp : F.val.toRingHom.comp (algebraMap κ F) = algebraMap κ L := RingHom.ext fun _ => rfl
    rw [hyz, MvPolynomial.map_map, hcomp]
    exact padic_condition_smul_iff wed_100 _
  let u : A × ι → F := fun p => algebraMap κ F (c (g p)) - if p.2 = j then l (g p).1 else 0
  have hu : tensor_subspace_condition u z := by
    intro a
    simp [u, l, sub_mul, Finset.sum_sub_distrib, coordinate_height_bound_one, Algebra.smul_def, g]
  have hz : z ≠ 0 := fun h0 => by simpa [coordinate_height_bound_one] using congrFun h0 j
  have h0 := eval_eq_zero_of_tensor_subspace hz h_loc_12225 hu
  let f : A × ι → MvPolynomial (Fin m) κ := fun p => C (c (g p)) - if p.2 = j then X (g p).1 else 0
  have hQ : aeval l (bind₁ f P) = 0 := by
    rw [aeval_bind₁]
    rw [eval_map, ← aeval_def] at h0
    convert h0 using 2
    congr 1
    funext p
    by_cases hp : p.2 = j <;> simp [f, u, hp]
  have h_ne_zero_368 := congrArg (aeval (0 : Fin m → κ)) ((algebraicIndependent_iff.mp hind) _ hQ)
  rw [aeval_bind₁, map_zero] at h_ne_zero_368
  have com_102 : (fun p => aeval (0 : Fin m → κ) (f p)) = c ∘ g := by
    funext p
    by_cases hp : p.2 = j <;> simp [f, hp]
  rw [com_102] at h_ne_zero_368
  apply hc
  rw [eval_map, eval₂_rename]
  calc eval₂ (algebraMap κ F) ((fun a => algebraMap κ F (c a)) ∘ g) P
      = algebraMap κ F (eval₂ (RingHom.id κ) (c ∘ g) P) := by
        rw [eval₂_comp_left, RingHom.comp_id]
        rfl
    _ = 0 := by
      rw [show eval₂ (RingHom.id κ) (c ∘ g) P = aeval (c ∘ g) P from rfl, h_ne_zero_368, map_zero]
theorem trdeg_eq_matroid_rank (E : IntermediateField κ L) :
    Algebra.trdeg κ E = (AlgebraicIndependent.matroid κ L).cRk (E : Set L) := by
  have hE : AlgebraicIndependent.matroid κ E = (AlgebraicIndependent.matroid κ L).comap (Subtype.val : E → L) := by
    refine Matroid.ext_indep (by simp) fun I _ => ?_
    rw [Matroid.comap_indep_iff, AlgebraicIndependent.matroid_indep_iff,
      AlgebraicIndependent.matroid_indep_iff]
    have hinj : Set.InjOn (Subtype.val : E → L) I := Subtype.val_injective.injOn
    have key := (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective (x := fun x : I => (x : E))).symm.trans
      (algebraicIndependent_image hinj)
    exact ⟨fun hI => ⟨key.mp hI, hinj⟩, fun hI => key.mpr hI.1⟩
  rw [← AlgebraicIndependent.matroid_cRank_eq, hE, ← Matroid.cRk_ground, Matroid.cRk_comap,
    Matroid.comap_ground_eq, AlgebraicIndependent.matroid_e, Set.preimage_univ, Set.image_univ,
    Subtype.range_coe]

theorem adjoin_subset_matroid_closure (s : Set L) :
    (adjoin κ s : Set L) ⊆ (AlgebraicIndependent.matroid κ L).closure s := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  let F : IntermediateField κ L :=
    { (Subalgebra.algebraicClosure (Algebra.adjoin κ s) L).restrictScalars κ with
      inv_mem' := fun x hx => IsAlgebraic.inv_iff.mpr hx }
  have hF : adjoin κ s ≤ F := adjoin_le_iff.mpr fun x hx =>
    show IsAlgebraic (Algebra.adjoin κ s) x from
      isAlgebraic_algebraMap (A := L) (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin κ s)
  exact fun x hx => hF hx

theorem coordinate_rank_bound {z : ι → L} (hz : z ≠ 0) {u : A × ι → L} (hu : tensor_subspace_condition u z) :
    trdeg_of_independent_coordinate_polynomials κ (Set.range u) + Fintype.card A ≤ trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z) + Fintype.card A * Fintype.card ι := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  set M := AlgebraicIndependent.matroid κ L
  let W : Set L := Set.range fun p : A × {i // i ≠ j} => u (p.1, p.2)
  have h_loc_10605 : ∀ a, u (a, j) = -∑ i ∈ Finset.univ.erase j, u (a, i) * (z i / z j) := by
    intro a
    have h := hu a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
    have h' : (u (a, j) + ∑ i ∈ Finset.univ.erase j, u (a, i) * (z i / z j)) * z j = 0 := by
      rw [add_mul, Finset.sum_mul, ← h]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, div_mul_cancel₀ _ hj]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h').resolve_right hj)
  have hrange : Set.range u ⊆ (adjoin κ (exists_intermediate_field_with_indep_generators z ∪ W) : Set L) := by
    rintro _ ⟨⟨a, i⟩, rfl⟩
    have hW : ∀ i, i ≠ j → u (a, i) ∈ adjoin κ (exists_intermediate_field_with_indep_generators z ∪ W) := fun i hi =>
      subset_adjoin κ _ (Or.inr ⟨(a, ⟨i, hi⟩), rfl⟩)
    by_cases hi : i = j
    · subst hi
      rw [h_loc_10605 a]
      refine neg_mem (sum_mem fun i hi => mul_mem (hW i (Finset.ne_of_mem_erase hi)) ?_)
      exact subset_adjoin κ _ (Or.inl ⟨i, _, rfl⟩)
    · exact hW i hi
  have hle : trdeg_of_independent_coordinate_polynomials κ (Set.range u) ≤ trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z) + Cardinal.mk W := by
    calc trdeg_of_independent_coordinate_polynomials κ (Set.range u) = M.cRk (adjoin κ (Set.range u) : Set L) := trdeg_eq_matroid_rank _
      _ ≤ M.cRk (M.closure (exists_intermediate_field_with_indep_generators z ∪ W)) := M.cRk_le_of_subset
          fun x hx => adjoin_subset_matroid_closure _ (adjoin_le_iff.mpr hrange hx)
      _ = M.cRk (exists_intermediate_field_with_indep_generators z ∪ W) := Matroid.cRk_closure_congr (M.closure_closure _)
      _ ≤ M.cRk (exists_intermediate_field_with_indep_generators z) + M.cRk W := le_add_self.trans (M.cRk_inter_add_cRk_union_le _ _)
      _ ≤ M.cRk (adjoin κ (exists_intermediate_field_with_indep_generators z) : Set L) + Cardinal.mk W :=
          add_le_add (M.cRk_le_of_subset (subset_adjoin κ _)) (M.cRk_le_cardinalMk W)
      _ = trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z) + Cardinal.mk W := by rw [← trdeg_eq_matroid_rank]; rfl
  have hW : Cardinal.mk W ≤ Fintype.card A * Fintype.card {i // i ≠ j} := by
    refine Cardinal.mk_range_le.trans ?_
    simp
  have hcard : Fintype.card {i // i ≠ j} + 1 = Fintype.card ι := by
    have h1 := Fintype.card_subtype_compl (fun i => i = j)
    rw [Fintype.card_subtype_eq] at h1
    have := Fintype.card_pos_iff.mpr ⟨j⟩
    change Fintype.card {i // ¬ i = j} + 1 = _
    omega
  calc trdeg_of_independent_coordinate_polynomials κ (Set.range u) + Fintype.card A
        ≤ trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z) + Cardinal.mk W + Fintype.card A := by gcongr
    _ ≤ trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z) + (Fintype.card A * Fintype.card {i // i ≠ j} : ℕ) + Fintype.card A := by
        gcongr
        exact_mod_cast hW
    _ = trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z) + Fintype.card A * Fintype.card ι := by
        rw [add_assoc, ← hcard]
        push_cast
        ring
theorem trdeg_le_rank_of_le_adjoin {E : IntermediateField κ L} {Y : Set L} (h : E ≤ adjoin κ Y) :
    Algebra.trdeg κ E ≤ (AlgebraicIndependent.matroid κ L).cRk Y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ E
  rw [← hs.cardinalMk_eq_trdeg]
  have hind : (AlgebraicIndependent.matroid κ L).Indep ((fun x : E => (x : L)) '' s) :=
    (hs.1.map' (f := E.val) Subtype.val_injective).image
  have hsub : (fun x : E => (x : L)) '' s ⊆ (AlgebraicIndependent.matroid κ L).closure Y := by
    rintro _ ⟨x, -, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, h x.2⟩ : adjoin κ Y)).algebraMap (A := L)
  rw [← Cardinal.mk_image_eq Subtype.val_injective, ← (AlgebraicIndependent.matroid κ L).cRk_closure Y]
  exact hind.cardinalMk_le_cRk_of_subset hsub

theorem rank_le_trdeg_of_subset {E : IntermediateField κ L} {Y : Set L} (h : Y ⊆ E) :
    (AlgebraicIndependent.matroid κ L).cRk Y ≤ Algebra.trdeg κ E := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid κ L).exists_isBasis' Y
  rw [← hI.cardinalMk_eq_cRk]
  have hind : AlgebraicIndependent κ (fun x : I => (x : L)) := hI.indep
  exact (AlgebraicIndependent.of_comp (x := fun x : I => (⟨x, h (hI.subset x.2)⟩ : E)) E.val hind).cardinalMk_le_trdeg

theorem height_bound_add_twice_card_le {z : ι → κ} (hz : z ≠ 0) {z' : ι → L} (hz' : ¬ ∃ c : L, z' = c • (algebraMap κ L ∘ z)) {u : A × ι → L}
    (hu : tensor_subspace_condition u (algebraMap κ L ∘ z)) (hu' : tensor_subspace_condition u z') :
    trdeg_of_independent_coordinate_polynomials κ (Set.range u) + 2 * Fintype.card A ≤ trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z') + Fintype.card A * Fintype.card ι := by
  classical
  have h_ne_zero_822 : z' ≠ 0 := fun h => hz' ⟨0, by rw [h, zero_smul]⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h_ne_zero_822
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  have hj0 : algebraMap κ L (z j) ≠ 0 := (map_ne_zero _).2 hj
  obtain ⟨j', hD⟩ : ∃ j', algebraMap κ L (z j) * z' j' - algebraMap κ L (z j') * z' j ≠ 0 := by
    by_contra! H
    refine hz' ⟨z' j / algebraMap κ L (z j), funext fun i => ?_⟩
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    field_simp
    linear_combination H i
  have h_loc_15441 : j ≠ j' := by
    rintro rfl
    exact hD (by ring)
  set w : ι → L := fun i => z' i / z' k
  have hw : ∀ i, w i ∈ exists_intermediate_field_with_indep_generators z' := fun i => ⟨i, k, rfl⟩
  have h_loc_14480 : ∀ a, ∑ i, u (a, i) * w i = 0 := fun a => by
    simp only [w, mul_div_assoc']
    rw [← Finset.sum_div, hu' a, zero_div]
  have hΔ : algebraMap κ L (z j) * w j' - algebraMap κ L (z j') * w j ≠ 0 := by
    simp only [w]
    rw [mul_div_assoc', mul_div_assoc', ← sub_div]
    exact div_ne_zero hD hk
  set e := ((Finset.univ : Finset ι).erase j).erase j' with h_arg_13085
  have h_mem_2137 : j' ∈ (Finset.univ : Finset ι).erase j := Finset.mem_erase.2 ⟨h_loc_15441.symm, Finset.mem_univ j'⟩
  have hmem : ∀ i, i ∈ e ↔ i ≠ j' ∧ i ≠ j := fun i => by simp [e]
  have hsum : ∀ f : ι → L, ∑ i, f i = f j + f j' + ∑ i ∈ e, f i := fun f => by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ j), ← Finset.add_sum_erase _ f h_mem_2137, add_assoc]
  have hcard : e.card + 2 = Fintype.card ι := by
    have h1 : e.card + 1 = ((Finset.univ : Finset ι).erase j).card := Finset.card_erase_add_one h_mem_2137
    have h2 := Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.card_univ] at h2
    omega
  set T : Set L := Set.range fun p : A × e => u (p.1, p.2)
  have hY : Set.range u ⊆ adjoin κ (exists_intermediate_field_with_indep_generators z' ∪ T) := by
    rintro _ ⟨⟨a, i⟩, rfl⟩
    set N := adjoin κ (exists_intermediate_field_with_indep_generators z' ∪ T)
    have h_le_7404 : ∀ i, algebraMap κ L (z i) ∈ N := fun i => N.algebraMap_mem _
    have h_le_5601 : ∀ i, w i ∈ N := fun i => subset_adjoin κ _ (Or.inl (hw i))
    have h_loc_12846 : ∀ i ∈ e, u (a, i) ∈ N := fun i hi => subset_adjoin κ _ (Or.inr ⟨(a, ⟨i, hi⟩), rfl⟩)
    set s := ∑ i ∈ e, u (a, i) * algebraMap κ L (z i) with h_arg_4937
    set s' := ∑ i ∈ e, u (a, i) * w i with h_arg_12730
    have hs : s ∈ N := N.sum_mem fun i hi => N.mul_mem (h_loc_12846 i hi) (h_le_7404 i)
    have hs' : s' ∈ N := N.sum_mem fun i hi => N.mul_mem (h_loc_12846 i hi) (h_le_5601 i)
    have e1 : u (a, j) * algebraMap κ L (z j) + u (a, j') * algebraMap κ L (z j') + s = 0 := by
      rw [h_arg_4937, ← hsum (fun i => u (a, i) * algebraMap κ L (z i))]
      exact hu a
    have e2 : u (a, j) * w j + u (a, j') * w j' + s' = 0 := by
      rw [h_arg_12730, ← hsum (fun i => u (a, i) * w i)]
      exact h_loc_14480 a
    have h_mem_1866 : algebraMap κ L (z j) * w j' - algebraMap κ L (z j') * w j ∈ N :=
      N.sub_mem (N.mul_mem (h_le_7404 j) (h_le_5601 j')) (N.mul_mem (h_le_7404 j') (h_le_5601 j))
    by_cases hi : i ∈ e
    · exact h_loc_12846 i hi
    · have hi' : i = j' ∨ i = j := by
        rw [hmem] at hi
        tauto
      rcases hi' with h | h <;> rw [h]
      · have : u (a, j') = (s * w j - s' * algebraMap κ L (z j)) /
            (algebraMap κ L (z j) * w j' - algebraMap κ L (z j') * w j) := by
          rw [eq_div_iff hΔ]
          linear_combination algebraMap κ L (z j) * e2 - w j * e1
        rw [this]
        exact N.div_mem (N.sub_mem (N.mul_mem hs (h_le_5601 j)) (N.mul_mem hs' (h_le_7404 j))) h_mem_1866
      · have : u (a, j) = (s' * algebraMap κ L (z j') - s * w j') /
            (algebraMap κ L (z j) * w j' - algebraMap κ L (z j') * w j) := by
          rw [eq_div_iff hΔ]
          linear_combination w j' * e1 - algebraMap κ L (z j') * e2
        rw [this]
        exact N.div_mem (N.sub_mem (N.mul_mem hs' (h_le_7404 j')) (N.mul_mem hs (h_le_5601 j'))) h_mem_1866
  have h1 : trdeg_of_independent_coordinate_polynomials κ (Set.range u) ≤ (AlgebraicIndependent.matroid κ L).cRk (exists_intermediate_field_with_indep_generators z' ∪ T) :=
    trdeg_le_rank_of_le_adjoin (adjoin_le_iff.2 hY)
  have h2 : (AlgebraicIndependent.matroid κ L).cRk (exists_intermediate_field_with_indep_generators z' ∪ T) ≤
      (AlgebraicIndependent.matroid κ L).cRk (exists_intermediate_field_with_indep_generators z') + (AlgebraicIndependent.matroid κ L).cRk T :=
    le_add_self.trans ((AlgebraicIndependent.matroid κ L).cRk_inter_add_cRk_union_le (exists_intermediate_field_with_indep_generators z') T)
  have h3 : (AlgebraicIndependent.matroid κ L).cRk (exists_intermediate_field_with_indep_generators z') ≤ trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators z') :=
    rank_le_trdeg_of_subset (subset_adjoin κ _)
  have h4 : (AlgebraicIndependent.matroid κ L).cRk T ≤ ((Fintype.card A * e.card : ℕ) : Cardinal) := by
    refine ((AlgebraicIndependent.matroid κ L).cRk_le_cardinalMk T).trans (Cardinal.mk_range_le.trans (le_of_eq ?_))
    rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_coe]
  have key := add_le_add (h1.trans (h2.trans (add_le_add h3 h4))) (le_refl (2 * (Fintype.card A : Cardinal)))
  refine key.trans (le_of_eq ?_)
  rw [← hcard]
  push_cast
  ring
end count
omit [Fintype ι] in
theorem height_bound_base_frame_eq_zero [Algebra κ L] (z : ι → κ) :
    trdeg_of_independent_coordinate_polynomials κ (exists_intermediate_field_with_indep_generators (algebraMap κ L ∘ z)) = 0 := by
  have h : adjoin κ (exists_intermediate_field_with_indep_generators (algebraMap κ L ∘ z)) = ⊥ := by
    rw [adjoin_eq_bot_iff]
    rintro _ ⟨i, k, rfl⟩
    rw [SetLike.mem_coe, mem_bot]
    exact ⟨z i / z k, by simp⟩
  unfold trdeg_of_independent_coordinate_polynomials
  rw [h, (botEquiv κ L).trdeg_eq]
  exact trdeg_eq_zero

theorem exists_generic_evaluation (A : Type) [Fintype A] [Infinite κ] {z : ι → κ} (hz : z ≠ 0) : ∃ (K : Type) (_ : Field K) (_ : Algebra κ K)
    (_ : IsAlgClosed K) (u : A × ι → K), tensor_subspace_condition u (algebraMap κ K ∘ z) ∧
      trdeg_of_independent_coordinate_polynomials κ (Set.range u) + Fintype.card A = Fintype.card A * Fintype.card ι ∧
      ∀ P : MvPolynomial (A × ι) κ, aeval u P = 0 ↔ padic_matrix_polynomial_condition z P := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  simp only [Pi.zero_apply] at hj
  let R := MvPolynomial (A × ι) κ
  let K := AlgebraicClosure (FractionRing R)
  let f : R →ₐ[κ] K := IsScalarTower.toAlgHom κ R K
  have hf : Function.Injective f := by
    intro p q h
    have h' : algebraMap (FractionRing R) K (algebraMap R (FractionRing R) p) =
        algebraMap (FractionRing R) K (algebraMap R (FractionRing R) q) := by
      simpa [f, ← IsScalarTower.algebraMap_apply] using h
    exact IsFractionRing.injective R (FractionRing R) ((algebraMap (FractionRing R) K).injective h')
  let S : A → R := fun a => ∑ i, X (a, i) * C (z i)
  let U : A × ι → R := fun p => X p - C (z j)⁻¹ * if p.2 = j then S p.1 else 0
  have hU : ∀ p : A × ι, p.2 ≠ j → U p = X p := fun p hp => by simp [U, hp]
  have h_loc_3588 : ∀ a, ∑ i, U (a, i) * C (z i) = 0 := by
    intro a
    have h1 : ∑ i, (C (z j)⁻¹ * if i = j then S a else 0) * C (z i) = S a := by
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp only [↓reduceIte]
      rw [mul_comm, ← mul_assoc,
        ← C_mul, mul_inv_cancel₀ hj, C_1, one_mul]
    simp only [U, sub_mul, Finset.sum_sub_distrib, h1]
    exact sub_self _
  have h_loc_20045 : ∀ v : A × ι → κ, tensor_subspace_condition v z → ∀ p, eval v (U p) = v p := by
    intro v wed_100 p
    simp only [U, S, map_sub, map_mul, eval_C, eval_X]
    split_ifs
    · simp [wed_100 p.1]
    · simp
  have h_loc_14619 : tensor_subspace_condition (f ∘ U) (algebraMap κ K ∘ z) := by
    intro a
    have hC : ∀ c, f (C c) = algebraMap κ K c := fun c => f.commutes c
    show ∑ i, f (U (a, i)) * algebraMap κ K (z i) = 0
    simp only [← hC, ← map_mul, ← map_sum, h_loc_3588, map_zero]
  have hz' : algebraMap κ K ∘ z ≠ 0 := fun h => hj (by simpa using congrFun h j)
  clear_value U S
  refine ⟨K, inferInstance, inferInstance, inferInstance, f ∘ U, h_loc_14619, ?_, ?_⟩
  · let g : A × {i // i ≠ j} → A × ι := fun q => (q.1, q.2.1)
    have hg : Function.Injective g := fun q q' h => by
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
    let x : A × {i // i ≠ j} → adjoin κ (Set.range (f ∘ U)) :=
      fun q => ⟨f (U (g q)), IntermediateField.subset_adjoin κ _ ⟨g q, rfl⟩⟩
    have hx : AlgebraicIndependent κ x := by
      apply AlgebraicIndependent.of_comp (adjoin κ (Set.range (f ∘ U))).val
      have h1 : (adjoin κ (Set.range (f ∘ U))).val ∘ x = f ∘ (X ∘ g) :=
        funext fun q => by simp [x, g, hU (q.1, q.2.1) q.2.2]
      rw [h1]
      exact ((algebraicIndependent_X (A × ι) κ).comp g hg).map' hf
    have hlo : ((Fintype.card A * (Fintype.card ι - 1) : ℕ) : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials κ (Set.range (f ∘ U)) := by
      have h1 := hx.cardinalMk_le_trdeg
      rw [Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h1
      exact h1
    have height_linear_forms_le := coordinate_rank_bound (κ := κ) hz' h_loc_14619
    rw [height_bound_base_frame_eq_zero, zero_add] at height_linear_forms_le
    have hfin : trdeg_of_independent_coordinate_polynomials κ (Set.range (f ∘ U)) < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_self_add.trans height_linear_forms_le) (by exact_mod_cast Cardinal.natCast_lt_aleph0)
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hn] at height_linear_forms_le hlo ⊢
    norm_cast at height_linear_forms_le hlo ⊢
    have hm : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
    have h2 := Nat.mul_sub_one (Fintype.card A) (Fintype.card ι)
    have h3 := Nat.le_mul_of_pos_right (Fintype.card A) hm
    omega
  · intro P
    constructor
    · intro h
      have h0 : aeval U P = 0 := by
        apply hf
        rw [map_zero, comp_aeval_apply]
        exact h
      refine polynomial_condition_of_vanishing fun v wed_100 => ?_
      have hae : ∀ q : R, aeval v q = eval v q := fun q => rfl
      have h1 : aeval v (aeval U P) = aeval v P := by
        have h2 : (fun p => aeval v (U p)) = v :=
          funext fun p => (hae (U p)).trans (h_loc_20045 v wed_100 p)
        rw [comp_aeval_apply, h2]
      rw [h0, map_zero] at h1
      exact (hae P).symm.trans h1.symm
    · intro h
      have h1 := eval_eq_zero_of_tensor_subspace hz' ((padic_polynomial_map_iff (algebraMap κ K) z P).mpr h) h_loc_14619
      rw [aeval_def, ← eval_map]
      exact h1

theorem exists_irreducible_generator_of_prime {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (q : Ideal (Polynomial R)) (hq : q.IsPrime) (h0 : q ≠ ⊥) (h : ∀ r : R, Polynomial.C r ∈ q → r = 0) :
    ∃ f, Irreducible f ∧ ∀ g, g ∈ q ↔ f ∣ g := by
  classical
  obtain ⟨f, hfq, hf⟩ := hq.exists_mem_prime_of_ne_bot h0
  have exists_weighted_homogeneous_monic_relation : f.natDegree ≠ 0 := by
    intro hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hfq hf
    exact hf.ne_zero (by rw [h _ hfq, map_zero])
  have hprim : f.IsPrimitive := hf.irreducible.isPrimitive exists_weighted_homogeneous_monic_relation
  have hirr : Irreducible (f.map (algebraMap R (FractionRing R))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.1 hf.irreducible
  refine ⟨f, hf.irreducible, fun g => ⟨fun hg => ?_, fun hd => Ideal.mem_of_dvd _ hd hfq⟩⟩
  rcases dvd_or_isCoprime _ (g.map (algebraMap R (FractionRing R))) hirr with hd | ⟨a, b, hab⟩
  · exact hprim.dvd_of_fraction_map_dvd_fraction_map hd
  · exfalso
    obtain ⟨c, hc, hca⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
    obtain ⟨d, hd, hdb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
    have key : Polynomial.C d * IsLocalization.integerNormalization (nonZeroDivisors R) a * f +
        Polynomial.C c * IsLocalization.integerNormalization (nonZeroDivisors R) b * g =
        Polynomial.C (c * d) := by
      apply Polynomial.map_injective (algebraMap R (FractionRing R)) (IsFractionRing.injective R _)
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hca hdb
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hca, hdb, map_mul]
      linear_combination (Polynomial.C (algebraMap R (FractionRing R) c) *
        Polynomial.C (algebraMap R (FractionRing R) d)) * hab
    have hmem : Polynomial.C (c * d) ∈ q := key ▸
      q.add_mem (q.mul_mem_left _ hfq) (q.mul_mem_left _ hg)
    exact mul_ne_zero (nonZeroDivisors.ne_zero hc) (nonZeroDivisors.ne_zero hd) (h _ hmem)

theorem exists_irreducible_generator [Finite σ] (p : Ideal (MvPolynomial σ κ)) (hp : p.IsPrime) (h0 : p ≠ ⊥) (s : σ)
    (h : ∀ P ∈ p, s ∉ P.vars → P = 0) : ∃ C, Irreducible C ∧ ∀ P, P ∈ p ↔ C ∣ P := by
  classical
  let e : MvPolynomial σ κ ≃ₐ[κ] Polynomial (MvPolynomial {t // t ≠ s} κ) :=
    (renameEquiv κ (Equiv.optionSubtypeNe s)).symm.trans (optionEquivLeft κ {t // t ≠ s})
  have he : ∀ r, e.symm (Polynomial.C r) = rename Subtype.val r := by
    intro r
    simp only [e, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, optionEquivLeft_symm_apply,
      Polynomial.aevalTower_C, renameEquiv_apply, rename_rename]
    rfl
  have hC : ∀ r, Polynomial.C r ∈ p.comap e.symm.toRingHom → r = 0 := by
    intro r hr
    have hr' : rename Subtype.val r ∈ p := by simpa [he] using hr
    have hs : s ∉ (rename Subtype.val r).vars := by
      intro hs
      obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (vars_rename _ _ hs)
      exact t.2 ht
    exact rename_injective _ Subtype.val_injective (by simpa using h _ hr' hs)
  have eva_108 : p.comap e.symm.toRingHom ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine fun hb => hx0 (e.injective ?_)
    have : e x ∈ p.comap e.symm.toRingHom := by simpa using hx
    rw [hb, Ideal.mem_bot] at this
    rw [this, map_zero]
  obtain ⟨f, hf, hq⟩ := exists_irreducible_generator_of_prime _ (Ideal.comap_isPrime _ _) eva_108 hC
  refine ⟨e.symm f, (MulEquiv.irreducible_iff e.symm.toMulEquiv).2 hf, fun P => ?_⟩
  have := hq (e P)
  rw [Ideal.mem_comap] at this
  change e.symm (e P) ∈ p ↔ _ at this
  rw [AlgEquiv.symm_apply_apply] at this
  rw [this, ← map_dvd_iff e.symm, AlgEquiv.symm_apply_apply]
theorem dvd_pow_of_zero_locus [Finite σ] [Algebra κ L] [IsAlgClosed L] {P Q : MvPolynomial σ κ}
    (h : ∀ u : σ → L, aeval u Q = 0 → aeval u P = 0) : ∃ n : ℕ, Q ∣ P ^ n := by
  have hP : P ∈ MvPolynomial.vanishingIdeal κ (MvPolynomial.zeroLocus L (Ideal.span {Q})) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro u hu
    rw [MvPolynomial.mem_zeroLocus_iff] at hu
    exact h u (hu Q (Ideal.subset_span rfl))
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hP
  obtain ⟨n, hn⟩ := hP
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
theorem eq_smul_pow_of_same_zero_locus [Finite σ] [Algebra κ L] [IsAlgClosed L] {C R : MvPolynomial σ κ} (hC : Irreducible C)
    (h : ∀ u : σ → L, aeval u R = 0 ↔ aeval u C = 0) : ∃ (t : κ) (μ : ℕ), t ≠ 0 ∧ 0 < μ ∧ R = t • C ^ μ := by
  have h_loc_5678 : Prime C := hC.prime
  obtain ⟨n, hn⟩ := dvd_pow_of_zero_locus (L := L) (P := R) (Q := C) fun u hu => (h u).2 hu
  obtain ⟨m, hm⟩ := dvd_pow_of_zero_locus (L := L) (P := C) (Q := R) fun u hu => (h u).1 hu
  have projective_scalar_extension : C ∣ R := h_loc_5678.dvd_of_dvd_pow hn
  obtain ⟨i, -, v, wed_100⟩ := (dvd_prime_pow h_loc_5678 m).1 hm
  obtain ⟨t, ht, htv⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (v⁻¹).isUnit
  refine ⟨t, i, ht.ne_zero, Nat.pos_of_ne_zero fun hi => ?_, ?_⟩
  · rw [hi, pow_zero] at wed_100
    exact hC.not_isUnit (isUnit_of_dvd_unit projective_scalar_extension (isUnit_iff_exists_inv.2 ⟨_, wed_100⟩))
  · rw [MvPolynomial.smul_eq_C_mul, ← htv, ← wed_100, mul_comm R, ← mul_assoc, Units.inv_mul, one_mul]
theorem valuation_algebra_map_eq_one [Algebra κ L] (O : ValuationSubring L) (hO : ∀ c : κ, algebraMap κ L c ∈ O)
    {c : κ} (hc : c ≠ 0) : O.valuation (algebraMap κ L c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hO c)
  have h2 := (O.valuation_le_one_iff _).mpr (hO c⁻¹)
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = O.valuation (algebraMap κ L c) * O.valuation (algebraMap κ L c⁻¹) := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    _ ≤ O.valuation (algebraMap κ L c) * 1 := by gcongr
    _ = O.valuation (algebraMap κ L c) := mul_one _

theorem exists_algebraic_coefficients_after_scaling [Finite σ] [Algebra κ L] {P : MvPolynomial σ κ} (hP : P ≠ 0) {Q : MvPolynomial σ L}
    (h : Q ∣ map (algebraMap κ L) P) : ∃ t : L, t ≠ 0 ∧ ∀ α, IsAlgebraic κ (t * Q.coeff α) := by
  classical
  obtain ⟨R, hR⟩ := h
  have hPL : map (algebraMap κ L) P ≠ 0 := by
    intro h0
    exact hP (map_injective _ (algebraMap κ L).injective (by rw [h0, map_zero]))
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hPL (by rw [hR, zero_mul])
  have : Fintype σ := Fintype.ofFinite σ
  let _ : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  have hq : m.leadingCoeff Q ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hQ
  refine ⟨(m.leadingCoeff Q)⁻¹, inv_ne_zero hq, fun α => ?_⟩
  have hc : algebraMap κ L (P.coeff (m.degree (map (algebraMap κ L) P))) =
      m.leadingCoeff (map (algebraMap κ L) P) := by
    rw [MonomialOrder.leadingCoeff, coeff_map]
  have hc0 : P.coeff (m.degree (map (algebraMap κ L) P)) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact m.leadingCoeff_ne_zero_iff.mpr hPL hc.symm
  have hQR : map (algebraMap κ L) P = (C (m.leadingCoeff Q)⁻¹ * Q) * (C (m.leadingCoeff Q) * R) := by
    rw [hR]
    calc Q * R = C ((m.leadingCoeff Q)⁻¹ * m.leadingCoeff Q) * (Q * R) := by
          rw [inv_mul_cancel₀ hq, C_1, one_mul]
      _ = _ := by rw [C_mul]; ring
  have h_loc_8213 : m.leadingCoeff (C (m.leadingCoeff Q) * R) = m.leadingCoeff (map (algebraMap κ L) P) := by
    rw [hR, m.leadingCoeff_mul, m.leadingCoeff_mul, m.leadingCoeff_C]
  apply IsIntegral.isAlgebraic
  have hbot : IsIntegral (⊥ : Subalgebra κ L) ((m.leadingCoeff Q)⁻¹ * Q.coeff α) := by
    rw [ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion]
    intro O hO
    have h_loc_12522 : ∀ c : κ, algebraMap κ L c ∈ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    have hle : ∀ (F : MvPolynomial σ L) (β : σ →₀ ℕ),
        O.valuation (F.coeff β) ≤ F.support.sup fun γ => O.valuation (F.coeff γ) := by
      intro F β
      by_cases hβ : β ∈ F.support
      · exact Finset.le_sup (f := fun γ => O.valuation (F.coeff γ)) hβ
      · rw [notMem_support_iff.mp hβ, map_zero]
        exact zero_le
    have hP1 : ((map (algebraMap κ L) P).support.sup fun γ => O.valuation ((map (algebraMap κ L) P).coeff γ)) ≤ 1 :=
      Finset.sup_le fun β _ => by
        rw [coeff_map]
        exact (O.valuation_le_one_iff _).mpr (h_loc_12522 _)
    have hR1 : (1 : O.ValueGroup) ≤ (C (m.leadingCoeff Q) * R).support.sup
        fun γ => O.valuation ((C (m.leadingCoeff Q) * R).coeff γ) := by
      rw [← valuation_algebra_map_eq_one O h_loc_12522 hc0, hc, ← h_loc_8213]
      exact hle _ _
    rw [← O.valuation_le_one_iff, ← coeff_C_mul]
    calc O.valuation ((C (m.leadingCoeff Q)⁻¹ * Q).coeff α)
        ≤ (C (m.leadingCoeff Q)⁻¹ * Q).support.sup
          (fun γ => O.valuation ((C (m.leadingCoeff Q)⁻¹ * Q).coeff γ)) * 1 := by
          rw [mul_one]; exact hle _ _
      _ ≤ (C (m.leadingCoeff Q)⁻¹ * Q).support.sup
          (fun γ => O.valuation ((C (m.leadingCoeff Q)⁻¹ * Q).coeff γ)) *
          (C (m.leadingCoeff Q) * R).support.sup
          (fun γ => O.valuation ((C (m.leadingCoeff Q) * R).coeff γ)) := by gcongr
      _ = (map (algebraMap κ L) P).support.sup fun γ => O.valuation ((map (algebraMap κ L) P).coeff γ) := by
          rw [hQR]; exact (coefficient_valuation_sup_mul O _ _).symm
      _ ≤ 1 := hP1
  exact isIntegral_trans _ hbot
theorem exists_scalar_descent [Finite σ] [Algebra κ L] [IsAlgClosed κ] {P : MvPolynomial σ κ}
    (hP : P ≠ 0) {Q : MvPolynomial σ L} (h : Q ∣ map (algebraMap κ L) P) :
    ∃ (t : L) (Q₀ : MvPolynomial σ κ), t ≠ 0 ∧ map (algebraMap κ L) Q₀ = C t * Q := by
  obtain ⟨t, ht, halg⟩ := exists_algebraic_coefficients_after_scaling hP h
  have hmem : C t * Q ∈ Set.range (map (algebraMap κ L)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.mp hx
    rw [coeff_C_mul]
    exact minpoly.mem_range_of_degree_eq_one κ _
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible (halg α).isIntegral))
  obtain ⟨Q₀, h_monic_37⟩ := hmem
  exact ⟨t, Q₀, ht, h_monic_37⟩

theorem irreducible_map_of_is_alg_closed [Finite σ] [Algebra κ L] [IsAlgClosed κ] {P : MvPolynomial σ κ} (hP : Irreducible P) :
    Irreducible (map (algebraMap κ L) P) := by
  set f := algebraMap κ L
  have hP0 : P ≠ 0 := hP.ne_zero
  have hinj : Function.Injective (map f : MvPolynomial σ κ →+* MvPolynomial σ L) := map_injective f f.injective
  refine ⟨fun hu => hP.not_isUnit ?_, fun a b hab => ?_⟩
  · obtain ⟨r, hr, h_loc_1135⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have hr' : r = f (P.coeff 0) := by
      have := congrArg (fun p : MvPolynomial σ L => p.coeff 0) h_loc_1135
      rwa [coeff_map, coeff_zero_C, eq_comm] at this
    have h_loc_13446 : P = C (P.coeff 0) := hinj (by rw [h_loc_1135, map_C, hr'])
    rw [h_loc_13446]
    refine (isUnit_iff_ne_zero.mpr fun h0 => hr.ne_zero ?_).map C
    rw [hr', h0, map_zero]
  · obtain ⟨t, a₀, ht, ha₀⟩ := exists_scalar_descent hP0 (Dvd.intro b hab.symm)
    obtain ⟨s, b₀, hs, hb₀⟩ := exists_scalar_descent hP0 (Dvd.intro_left a hab.symm)
    have height_bound_prod : map f (a₀ * b₀) = C (t * s) * map f P := by
      rw [map_mul, ha₀, hb₀, hab, C_mul]; ring
    obtain ⟨β, hβ⟩ := ne_zero_iff.mp hP0
    have hc : f ((a₀ * b₀).coeff β / P.coeff β) = t * s := by
      have := congrArg (fun p : MvPolynomial σ L => p.coeff β) height_bound_prod
      rw [coeff_map, coeff_C_mul, coeff_map] at this
      rw [map_div₀, this, mul_div_assoc, div_self ((map_ne_zero f).mpr hβ), mul_one]
    set c := (a₀ * b₀).coeff β / P.coeff β
    have hc0 : c ≠ 0 := fun h0 => mul_ne_zero ht hs (by rw [← hc, h0, map_zero])
    have h_loc_21733 : C c * P = a₀ * b₀ := hinj (by rw [height_bound_prod, map_mul, map_C, hc])
    have hirr : Irreducible (a₀ * b₀) := h_loc_21733 ▸ (irreducible_isUnit_mul (hc0.isUnit.map C)).mpr hP
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · left
      have := h.map (map f)
      rw [ha₀] at this
      exact isUnit_of_mul_isUnit_right this
    · right
      have := h.map (map f)
      rw [hb₀] at this
      exact isUnit_of_mul_isUnit_right this
theorem irreducible_of_map_irreducible (f : κ →+* L) {P : MvPolynomial σ κ} (hP : Irreducible (map f P)) : Irreducible P := by
  have : IsLocalHom (map f : MvPolynomial σ κ →+* MvPolynomial σ L) := by
    refine ⟨fun Q hQ => ?_⟩
    rw [isUnit_iff] at hQ ⊢
    refine ⟨?_, fun i hi => ?_⟩
    · have h0 := hQ.1
      rw [coeff_map] at h0
      exact isUnit_iff_ne_zero.mpr fun h => by simp [h] at h0
    · have h1 := hQ.2 i hi
      rw [coeff_map, isNilpotent_iff_eq_zero, map_eq_zero_iff f f.injective] at h1
      simp [h1]
  exact hP.of_map
theorem exists_common_number_field {k : Type} [Field k] [Algebra k L] (E : IntermediateField k L) {P : MvPolynomial σ L}
    (h : ∀ α, P.coeff α ∈ E) : ∃ P₀ : MvPolynomial σ E, map (algebraMap E L) P₀ = P := by
  obtain ⟨P₀, hP₀⟩ : P ∈ Set.range (map (algebraMap E L)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff α, h α⟩, rfl⟩
  exact ⟨P₀, hP₀⟩

theorem gauss_valuation_smul (O : ValuationSubring L) (t : L) (P : MvPolynomial σ L) : isi_100 O (t • P) = O.valuation t * isi_100 O P := by
  classical
  rcases eq_or_ne t 0 with rfl | ht
  · simp [isi_100, bot_eq_zero]
  · unfold isi_100
    rw [support_smul_eq ht]
    simp only [coeff_smul, smul_eq_mul, map_mul]
    refine (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x => O.valuation t * x)
      (fun a b hab => by dsimp only; gcongr) ?_).symm
    simp [bot_eq_zero]
theorem valuation_eval_le_coefficient_bound (O : ValuationSubring L) (P : MvPolynomial σ L) {u : σ → L} (hu : ∀ s, u s ∈ O) :
    O.valuation (eval u P) ≤ isi_100 O P := by
  rw [MvPolynomial.eval_eq]
  refine O.valuation.map_sum_le fun α hα => ?_
  rw [map_mul, map_prod]
  calc O.valuation (P.coeff α) * ∏ s ∈ α.support, O.valuation (u s ^ α s)
      ≤ O.valuation (P.coeff α) * 1 := by
        gcongr
        refine Finset.prod_le_one fun s _ => ?_
        rw [map_pow]
        exact pow_le_one' ((O.valuation_le_one_iff _).mpr (hu s)) _
    _ = O.valuation (P.coeff α) := mul_one _
    _ ≤ isi_100 O P := Finset.le_sup (f := fun β => O.valuation (P.coeff β)) hα
theorem infinite_residue_field_of_alg_closed [IsAlgClosed L] (O : ValuationSubring L) :
    Infinite (IsLocalRing.ResidueField O) := by
  classical
  by_contra hinf
  rw [not_infinite_iff_finite] at hinf
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField O)
  set q := Fintype.card (IsLocalRing.ResidueField O) with hq
  have tangent_size_one_of_height_axioms : 1 < q := Fintype.one_lt_card
  have exists_weighted_homogeneous_monic_relation : ((Polynomial.X ^ q - Polynomial.X - 1 : Polynomial L)).natDegree = q := by
    rw [← Polynomial.C_1, Polynomial.natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq L tangent_size_one_of_height_axioms]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.X - 1 : Polynomial L)
    (by rw [Polynomial.degree_eq_natDegree (fun h => by simp [h] at exists_weighted_homogeneous_monic_relation; omega), exists_weighted_homogeneous_monic_relation]; exact_mod_cast (by omega : q ≠ 0))
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hr
  have hrq : r ^ q = r + 1 := by linear_combination hr
  have h_mem_2136 : r ∈ O := by
    by_contra h_mem_2136
    have h1 : 1 < O.valuation r := by
      rw [← O.valuation_le_one_iff] at h_mem_2136; exact not_le.mp h_mem_2136
    have h0 : O.valuation r ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
    have hle : O.valuation (r + 1) ≤ O.valuation r :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by rw [map_one]; exact h1.le))
    have hlt : O.valuation r < O.valuation r ^ q := by
      calc O.valuation r = O.valuation r ^ 1 := (pow_one _).symm
        _ < O.valuation r ^ q := pow_lt_pow_right₀ h1 tangent_size_one_of_height_axioms
    rw [← map_pow, hrq] at hlt
    exact absurd hle (not_le.mpr hlt)
  set x : O := ⟨r, h_mem_2136⟩
  have hx : x ^ q - x - 1 = 0 := Subtype.ext (by simp [x, hr])
  have hres := congrArg (IsLocalRing.residue O) hx
  rw [map_sub, map_sub, map_pow, FiniteField.pow_card, map_one, map_zero, sub_self, zero_sub,
    neg_eq_zero] at hres
  exact one_ne_zero hres

theorem exists_eval_attaining_gauss_norm [IsAlgClosed L] (O : ValuationSubring L) (P : MvPolynomial σ L) :
    ∃ u : σ → L, (∀ s, u s ∈ O) ∧ O.valuation (eval u P) = isi_100 O P := by
  classical
  by_cases hP : P = 0
  · refine ⟨0, fun _ => O.zero_mem, ?_⟩
    subst hP
    simp [isi_100]
    rfl
  obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun α => O.valuation (P.coeff α))
  have hc : P.coeff α ≠ 0 := mem_support_iff.mp hα
  have hle : ∀ β, O.valuation (P.coeff β) ≤ O.valuation (P.coeff α) := fun β => by
    by_cases hβ : β ∈ P.support
    · rw [← hmax]; exact Finset.le_sup (f := fun α => O.valuation (P.coeff α)) hβ
    · rw [notMem_support_iff.mp hβ, map_zero]; exact zero_le
  have hO : ∀ β, (P.coeff α)⁻¹ * P.coeff β ∈ O := fun β => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one₀ ((Valuation.pos_iff _).mpr hc) |>.mpr (hle β)
  obtain ⟨Q, hQ⟩ : (P.coeff α)⁻¹ • P ∈ Set.range (map O.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨⟨_, hO β⟩, by simp⟩
  have := infinite_residue_field_of_alg_closed O
  have h_loc_7882 : Q.coeff α = 1 := Subtype.ext (by
    have h : (map O.subtype Q).coeff α = ((P.coeff α)⁻¹ • P).coeff α := by rw [hQ]
    rw [coeff_map, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc] at h
    simpa using h)
  have eva_108 : map (IsLocalRing.residue O) Q ≠ 0 := by
    intro h
    have h' : (map (IsLocalRing.residue O) Q).coeff α = (0 : MvPolynomial σ _).coeff α := by rw [h]
    rw [coeff_map, h_loc_7882, map_one] at h'
    exact one_ne_zero h'
  obtain ⟨x, hx⟩ : ∃ x, eval x (map (IsLocalRing.residue O) Q) ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (MvPolynomial.funext fun x => by simp [h x])
  choose y hy using fun s => IsLocalRing.residue_surjective (x s)
  have hunit : IsUnit (eval y Q) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    convert hx using 1
    rw [show x = IsLocalRing.residue O ∘ y from funext fun s => (hy s).symm, eval_map, eval₂_comp]
  refine ⟨fun s => (y s : L), fun s => (y s).2, ?_⟩
  have exi_115 : ((eval y Q : O) : L) = (P.coeff α)⁻¹ * eval (fun s => (y s : L)) P := by
    calc ((eval y Q : O) : L) = eval₂ O.subtype (O.subtype ∘ y) Q := eval₂_comp O.subtype y Q
      _ = eval (fun s => (y s : L)) (map O.subtype Q) := (eval_map _ _ _).symm
      _ = _ := by rw [hQ, smul_eval]
  have h_loc_15145 : eval (fun s => (y s : L)) P = P.coeff α * ((eval y Q : O) : L) := by
    rw [exi_115, mul_inv_cancel_left₀ hc]
  rw [h_loc_15145, map_mul, (O.valuation_eq_one_iff _).mp hunit, mul_one]
  exact hmax.symm
theorem valuation_monomial_sub_lt_one_1 (O : ValuationSubring L) {u u' : σ → L} (hu : ∀ s, u s ∈ O)
    (h : ∀ s, O.valuation (u' s - u s) < 1) (α : σ →₀ ℕ) :
    O.valuation ((∏ i ∈ α.support, u i ^ α i) - ∏ i ∈ α.support, u' i ^ α i) < 1 := by
  have hu' : ∀ s, u' s ∈ O := fun s => by
    simpa using add_mem (O.mem_of_valuation_le_one _ (h s).le) (hu s)
  let a : σ → O := fun s => ⟨u s, hu s⟩
  let b : σ → O := fun s => ⟨u' s, hu' s⟩
  have hab : ∀ s, IsLocalRing.residue O (a s) = IsLocalRing.residue O (b s) := by
    intro s
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff]
    have hs : ((a s - b s : O) : L) = -(u' s - u s) := by simp [a, b]
    rw [hs, Valuation.map_neg]
    exact h s
  have height_bound_prod : IsLocalRing.residue O (∏ i ∈ α.support, a i ^ α i) =
      IsLocalRing.residue O (∏ i ∈ α.support, b i ^ α i) := by
    simp only [map_prod, map_pow, hab]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ at height_bound_prod
  rw [Ideal.Quotient.eq, ValuationSubring.valuation_lt_one_iff] at height_bound_prod
  simpa [a, b] using height_bound_prod

theorem local_test_iff_exists_nearby_root [IsAlgClosed L] (O : ValuationSubring L) {P : MvPolynomial σ L} (hP : P ≠ 0) {u : σ → L} (hu : ∀ s, u s ∈ O) :
    O.valuation (eval u P) < isi_100 O P ↔ ∃ u' : σ → L, (∀ s, O.valuation (u' s - u s) < 1) ∧ eval u' P = 0 := by
  constructor
  · intro hlt
    have hn : isi_100 O P ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨w, hw, hwP⟩ := exists_eval_attaining_gauss_norm O P
    let g : σ → Polynomial L := fun s => Polynomial.C (u s) + Polynomial.X * Polynomial.C (w s - u s)
    let f : Polynomial L := eval₂ Polynomial.C g P
    have hf : ∀ t, f.eval t = eval (fun s => u s + t * (w s - u s)) P := by
      intro t
      have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id L := by ext; simp
      rw [show f.eval t = Polynomial.evalRingHom t f from rfl, eval₂_comp_left, hc]
      congr 1
      funext s
      simp [g]
    have hf1 : f.eval 1 = eval w P := by rw [hf]; simp
    have eq_zero_of_rat_mul_integral : f.eval 0 = eval u P := by rw [hf]; simp
    have h_loc_7145 : eval w P ≠ 0 := fun h0 => hn (by rw [← hwP, h0, map_zero])
    have hfne : f ≠ 0 := fun h0 => h_loc_7145 (by rw [← hf1, h0, Polynomial.eval_zero])
    by_contra hno
    push Not at hno
    have scaled_root_bound : ∀ r ∈ f.roots, 1 ≤ O.valuation r := by
      intro r hr
      by_contra hr1
      push Not at hr1
      apply hno (fun s => u s + r * (w s - u s))
      · intro s
        simp only [add_sub_cancel_left, map_mul]
        have hws : O.valuation (w s - u s) ≤ 1 :=
          (O.valuation_le_one_iff _).2 (O.sub_mem (hw s) (hu s))
        calc O.valuation r * O.valuation (w s - u s) ≤ O.valuation r * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      · rw [← hf]
        exact (Polynomial.mem_roots hfne).1 hr
    have heval : ∀ t, O.valuation (f.eval t) =
        O.valuation f.leadingCoeff * (f.roots.map fun r => O.valuation (t - r)).prod := by
      intro t
      conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, map_mul, map_multiset_prod,
        Multiset.map_map, Multiset.map_map]
      congr 2
      refine Multiset.map_congr rfl fun r _ => ?_
      simp
    have hle : O.valuation (f.eval 1) ≤ O.valuation (f.eval 0) := by
      rw [heval, heval]
      refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun r hr => ?_)
      rw [zero_sub, Valuation.map_neg]
      exact (Valuation.map_sub _ _ _).trans (max_le (by rw [map_one]; exact scaled_root_bound r hr) le_rfl)
    rw [hf1, eq_zero_of_rat_mul_integral, hwP] at hle
    exact (not_le.2 hlt) hle
  · rintro ⟨u', hu', hz⟩
    obtain ⟨α₀, hα₀⟩ := exists_coeff_ne_zero hP
    have hn : isi_100 O P ≠ 0 := by
      have h0 : O.valuation (P.coeff α₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hα₀
      exact ((zero_lt_iff.2 h0).trans_le
        (Finset.le_sup (f := fun α => O.valuation (P.coeff α)) (mem_support_iff.2 hα₀))).ne'
    rw [← sub_zero (eval u P), ← hz, eval_eq, eval_eq, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ hn fun α hα => ?_
    rw [← mul_sub, map_mul]
    have h1 := valuation_monomial_sub_lt_one_1 O hu hu' α
    have h2 : O.valuation (P.coeff α) ≤ isi_100 O P := Finset.le_sup (f := fun α => O.valuation (P.coeff α)) hα
    rcases eq_or_ne (O.valuation (P.coeff α)) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact zero_lt_iff.2 hn
    · calc O.valuation (P.coeff α) * O.valuation ((∏ i ∈ α.support, u i ^ α i) - ∏ i ∈ α.support, u' i ^ α i)
          < O.valuation (P.coeff α) * 1 := mul_lt_mul_of_pos_left h1 (zero_lt_iff.2 h0)
        _ = O.valuation (P.coeff α) := mul_one _
        _ ≤ isi_100 O P := h2

section analytic_immersion_algebraic_dependence
variable [Algebra Ψ Ω] {y : ι → Ω} {m : ℕ} {C C' : MvPolynomial (Fin (m + 1) × ι) Ψ}
omit [Fintype ι] in
theorem eq_zero_of_all_specializations_zero [Infinite Ψ] {P : MvPolynomial (Fin (m + 1) × ι) Ψ}
    (h : ∀ v : ι → Ψ, aeval (fun p : Fin (m + 1) × ι =>
      (Fin.cons (MvPolynomial.C (v p.2)) (fun b => X (b, p.2)) :
        Fin (m + 1) → MvPolynomial (Fin m × ι) Ψ) p.1) P = 0) :
    P = 0 := by
  apply MvPolynomial.funext
  intro x
  have hx := congrArg (aeval fun q : Fin m × ι => x (q.1.succ, q.2)) (h fun i => x (0, i))
  rw [map_zero, comp_aeval_apply] at hx
  have e : (fun p : Fin (m + 1) × ι => aeval (fun q : Fin m × ι => x (q.1.succ, q.2))
      ((Fin.cons (MvPolynomial.C (x (0, p.2))) (fun b => X (b, p.2)) :
        Fin (m + 1) → MvPolynomial (Fin m × ι) Ψ) p.1)) = x := by
    funext ⟨a, i⟩
    cases a using Fin.cases <;> simp
  rw [e] at hx
  rw [map_zero]
  exact hx

theorem padic_condition_specialization {j : ι} (hj : y j ≠ 0) {P : MvPolynomial (Fin (m + 1) × ι) Ψ}
    (wed_100 : padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) P)) (h : ((0 : Fin (m + 1)), j) ∉ P.vars) (v : ι → Ψ) :
    padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) (aeval (fun p : Fin (m + 1) × ι =>
      (Fin.cons (MvPolynomial.C (v p.2)) (fun b => X (b, p.2)) :
        Fin (m + 1) → MvPolynomial (Fin m × ι) Ψ) p.1) P)) := by
  classical
  let τ : Fin (m + 1) × ι × ι → MvPolynomial (Fin m × ι × ι) Ω := fun q =>
    (Fin.cons (MvPolynomial.C (if q.2.2 = j then algebraMap Ψ Ω (v q.2.1) / y j else 0))
      (fun b => X (b, q.2.1, q.2.2)) : Fin (m + 1) → MvPolynomial (Fin m × ι × ι) Ω) q.1
  unfold padic_matrix_polynomial_condition at wed_100 ⊢
  rw [aeval_map_algebraMap] at wed_100 ⊢
  rw [comp_aeval_apply]
  have h0 := congrArg ((aeval τ).restrictScalars Ψ) wed_100
  rw [map_zero, comp_aeval_apply] at h0
  rw [← h0, aeval_def, aeval_def]
  apply eval₂_congr
  intro p c hp hc
  have hp' : p ≠ (0, j) := fun e => h (e ▸ (mem_vars_iff_mem_support p).2 ⟨c, mem_support_iff.2 hc, hp⟩)
  obtain ⟨a, i⟩ := p
  cases a using Fin.cases with
  | zero =>
    have hi : i ≠ j := fun e => hp' (by rw [e])
    simp only [ad_kernel_stable, τ, map_sum, map_mul, map_sub, aeval_X, aeval_C, Fin.cons_zero, hi, ite_false,
      AlgHom.restrictScalars_apply, algebraMap_eq, MvPolynomial.algebraMap_apply]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp only [↓reduceIte, map_zero, sub_zero]
    rw [← C_mul, div_mul_cancel₀ _ hj]
  | succ b => simp [ad_kernel_stable, τ]

theorem eq_zero_of_variable_absent [Infinite Ψ] (hm : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y)) {j : ι} (hj : y j ≠ 0) {P : MvPolynomial (Fin (m + 1) × ι) Ψ}
    (wed_100 : padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) P)) (h : ((0 : Fin (m + 1)), j) ∉ P.vars) : P = 0 :=
  eq_zero_of_all_specializations_zero fun v =>
    eq_zero_of_valuation_independence (A := Fin m) (by simpa using hm) (padic_condition_specialization hj wed_100 h v)
theorem exists_nonzero_homogeneous_solution [Fintype A] [Infinite Ψ] [Algebra Ψ L] [IsAlgClosed L] (hy : y ≠ 0) (u : A × ι → L)
    (h : ∀ P : MvPolynomial (A × ι) Ψ, padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) P) → aeval u P = 0) :
    ∃ z : ι → L, z ≠ 0 ∧ homogeneous_family_principle Ψ y z ∧ tensor_subspace_condition u z := by
  have : Infinite Ω := Infinite.of_injective _ (algebraMap Ψ Ω).injective
  obtain ⟨K, _, _, _, u₀, h_loc_14619, -, h_mem_816⟩ := exists_generic_evaluation (κ := Ω) A hy
  let : Algebra Ψ K := ((algebraMap Ω K).comp (algebraMap Ψ Ω)).toAlgebra
  have : IsScalarTower Ψ Ω K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : MvPolynomial (A × ι) Ψ →ₐ[Ψ] K := aeval u₀
  have exists_det_difference_representation : RingHom.ker φ.rangeRestrict.toRingHom ≤
      RingHom.ker (aeval u : MvPolynomial (A × ι) Ψ →ₐ[Ψ] L).toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : φ P = 0 := congrArg Subtype.val hP
    exact h P ((h_mem_816 _).1 (by rw [aeval_map_algebraMap]; exact h0))
  let ξ := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective (aeval u) exists_det_difference_representation
  obtain ⟨O, h_loc_7541, coordinate_values, h_loc_11991, -⟩ := exists_residue_map (K := L) φ.range.toSubring ξ.toRingHom
  have key : ∀ P (hm : φ P ∈ O), coordinate_values ⟨φ P, hm⟩ = aeval u P := fun P hm => by
    have := h_loc_11991 ⟨φ P, P, rfl⟩
    exact this.trans (AlgHom.liftOfSurjective_apply _ _ _ exists_det_difference_representation P)
  have h_mem_1062 : ∀ a, u₀ a ∈ O := fun a => h_loc_7541 ⟨X a, aeval_X _ _⟩
  have hu : ∀ a, coordinate_values ⟨u₀ a, h_mem_1062 a⟩ = u a := fun a => by
    have := key (X a) (by simpa [φ] using h_mem_1062 a)
    simpa [φ] using this
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hy
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => O.valuation (algebraMap Ω K (y i))) ⟨i₀, Finset.mem_univ _⟩
  have h_loc_23498 : algebraMap Ω K (y j) ≠ 0 := by
    intro h0
    have := hj i₀ (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hi₀ ((map_eq_zero_iff _ (algebraMap Ω K).injective).1 this)
  set c := (algebraMap Ω K (y j))⁻¹ with hc
  have hw : ∀ i, c * algebraMap Ω K (y i) ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀,
      inv_mul_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h_loc_23498))]
    exact hj i (Finset.mem_univ _)
  let w : ι → O := fun i => ⟨c * algebraMap Ω K (y i), hw i⟩
  refine ⟨fun i => coordinate_values (w i), Function.ne_iff.2 ⟨j, ?_⟩, ?_, fun a => ?_⟩
  · have : w j = 1 := Subtype.ext (inv_mul_cancel₀ h_loc_23498)
    simp [this]
  · intro m P hP h_loc_22316
    let g : Ψ →+* O := (algebraMap Ψ K).codRestrict O fun c => h_loc_7541 (φ.range.algebraMap_mem c)
    have hg : coordinate_values.comp g = algebraMap Ψ L := RingHom.ext fun c => by
      have := key (C c) (show aeval u₀ (C c) ∈ O by rw [aeval_C]; exact (g c).2)
      exact ((congrArg coordinate_values (Subtype.ext (aeval_C u₀ c).symm)).trans this).trans (aeval_C u c)
    have house_zero_2 : eval₂ g w P = 0 := O.subtype_injective (by
      rw [eval₂_comp_left, map_zero]
      have e : (O.subtype.comp g) = algebraMap Ψ K := RingHom.ext fun _ => rfl
      rw [e]
      change aeval (fun i => c * algebraMap Ω K (y i)) P = 0
      rw [aeval_homogeneous_scale_1 hP, show (fun i => algebraMap Ω K (y i)) = algebraMap Ω K ∘ y from rfl,
        aeval_algebraMap_apply, h_loc_22316, map_zero, mul_zero])
    change eval₂ (algebraMap Ψ L) (coordinate_values ∘ w) P = 0
    rw [← hg, ← eval₂_comp_left, house_zero_2, map_zero]
  · have hsum : (∑ i, (⟨u₀ (a, i), h_mem_1062 _⟩ : O) * w i) = 0 := O.subtype_injective (by
      simp only [map_sum, map_mul, map_zero, ValuationSubring.subtype_apply, w]
      rw [← mul_zero c, ← h_loc_14619 a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring)
    have := congrArg coordinate_values hsum
    simpa [map_sum, map_mul, hu] using this
theorem exists_nonzero_padic_relation [Infinite Ψ] (hy : y ≠ 0) (hm : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m) :
    ∃ P : MvPolynomial (Fin (m + 1) × ι) Ψ, P ≠ 0 ∧ padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) P) := by
  have : Infinite Ω := Infinite.of_injective _ (algebraMap Ψ Ω).injective
  obtain ⟨K, _, _, _, u, h_loc_14619, -, hiff⟩ := exists_generic_evaluation (κ := Ω) (Fin (m + 1)) hy
  let : Algebra Ψ K := ((algebraMap Ω K).comp (algebraMap Ψ Ω)).toAlgebra
  have : IsScalarTower Ψ Ω K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  by_contra hcon
  push Not at hcon
  have hind : AlgebraicIndependent Ψ u := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    refine hcon P hP0 ((hiff _).1 ?_)
    rwa [aeval_map_algebraMap]
  have hle : (Cardinal.mk (Fin (m + 1) × ι)) ≤ trdeg_of_independent_coordinate_polynomials Ψ (Set.range u) := by
    let v : Fin (m + 1) × ι → adjoin Ψ (Set.range u) := fun a => ⟨u a, subset_adjoin _ _ ⟨a, rfl⟩⟩
    have wed_100 : AlgebraicIndependent Ψ v := AlgebraicIndependent.of_comp (adjoin Ψ (Set.range u)).val hind
    exact wed_100.cardinalMk_le_trdeg
  have hz : (algebraMap Ω K ∘ y) ≠ 0 := fun h =>
    hy (funext fun i => (algebraMap Ω K).injective (by simpa using congrFun h i))
  have trace_bound_of_entry_bounds := coordinate_rank_bound (κ := Ψ) hz h_loc_14619
  have h_loc_20409 : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators (algebraMap Ω K ∘ y)) = m := by
    rw [← hm]
    have hr : exists_intermediate_field_with_indep_generators (algebraMap Ω K ∘ y) = (IsScalarTower.toAlgHom Ψ Ω K) '' exists_intermediate_field_with_indep_generators y := by
      ext a
      constructor
      · rintro ⟨i, j, rfl⟩
        exact ⟨y i / y j, ⟨i, j, rfl⟩, by simp⟩
      · rintro ⟨b, ⟨i, j, rfl⟩, rfl⟩
        exact ⟨i, j, by simp⟩
    unfold trdeg_of_independent_coordinate_polynomials
    rw [hr, ← IntermediateField.adjoin_map]
    exact (AlgEquiv.trdeg_eq (IntermediateField.equivMap _ _)).symm
  rw [h_loc_20409] at trace_bound_of_entry_bounds
  rw [Cardinal.mk_fintype] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle trace_bound_of_entry_bounds
  have := (add_le_add hle le_rfl).trans trace_bound_of_entry_bounds
  norm_cast at this
  nlinarith

theorem exists_frame_height_bound [Infinite Ψ] (hy : y ≠ 0) (hm : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m) : ∃ C, polynomial_relation_at_tuple (Ψ := Ψ) y m C ∧
    ∀ P, padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) P) ↔ C ∣ P := by
  let f : MvPolynomial (Fin (m + 1) × ι) Ψ →+* MvPolynomial (Fin (m + 1) × ι × ι) Ω :=
    (aeval (ad_kernel_stable y)).toRingHom.comp (map (algebraMap Ψ Ω))
  obtain ⟨P₀, hP₀, hv₀⟩ := exists_nonzero_padic_relation hy hm
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  have h0 : RingHom.ker f ≠ ⊥ := by
    intro h
    have hmem : P₀ ∈ RingHom.ker f := RingHom.mem_ker.2 hv₀
    rw [h, Ideal.mem_bot] at hmem
    exact hP₀ hmem
  obtain ⟨C, hC, hdvd⟩ := exists_irreducible_generator (RingHom.ker f) (RingHom.ker_isPrime f) h0 (0, j)
    fun P hP hs => eq_zero_of_variable_absent hm.ge hj (RingHom.mem_ker.1 hP) hs
  have h_mem_816 : ∀ P, padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) P) ↔ C ∣ P := fun P => RingHom.mem_ker.symm.trans (hdvd P)
  refine ⟨C, ⟨hC, fun L _ _ _ u => ⟨fun hu => ?_, ?_⟩⟩, h_mem_816⟩
  · refine exists_nonzero_homogeneous_solution hy u fun P hP => ?_
    obtain ⟨Q, rfl⟩ := (h_mem_816 P).1 hP
    rw [map_mul, hu, zero_mul]
  · rintro ⟨z, hz, hon, hp⟩
    have h := eval_eq_zero_of_tensor_subspace hz (padic_condition_of_base_change hon ((h_mem_816 C).2 dvd_rfl)) (u := u) hp
    rwa [eval_map, ← aeval_def] at h
theorem exists_aeval_eq_zero_of_not_is_unit {σ : Type} [Finite σ] [Algebra Ψ L] [IsAlgClosed L]
    {P : MvPolynomial σ Ψ} (hP : ¬ IsUnit P) : ∃ u : σ → L, aeval u P = 0 := by
  by_contra eva_108
  have hempty : MvPolynomial.zeroLocus L (Ideal.span {P}) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun u hu => eva_108 ⟨u, ?_⟩
    exact (MvPolynomial.mem_zeroLocus_iff.1 hu) P (Ideal.subset_span rfl)
  have htop : (Ideal.span {P}).radical = ⊤ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := L), hempty,
      MvPolynomial.vanishingIdeal_empty]
  exact hP (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 htop))

theorem ne_zero_of_polynomial_condition (h : polynomial_relation_at_tuple y m C) : y ≠ 0 := by
  rintro rfl
  obtain ⟨u, hu⟩ := exists_aeval_eq_zero_of_not_is_unit (L := AlgebraicClosure Ψ) h.1.not_isUnit
  obtain ⟨z, hz, hon, -⟩ := (h.2 (AlgebraicClosure Ψ) u).1 hu
  refine hz (funext fun i => ?_)
  have h0 := hon 1 (X i) (isHomogeneous_X Ψ i) (by simp)
  simpa using h0
theorem polynomial_condition_smul (h : polynomial_relation_at_tuple y m C) {t : Ψ} (ht : t ≠ 0) : polynomial_relation_at_tuple y m (t • C) := by
  refine ⟨?_, fun K _ _ _ u => ?_⟩
  · rw [smul_eq_C_mul]
    exact (irreducible_isUnit_mul ((Ne.isUnit ht).map MvPolynomial.C)).mpr h.1
  · rw [map_smul, smul_eq_zero, or_iff_right ht]
    exact h.2 K u
theorem homogeneous_family_bound_transfer [Algebra Ψ L] {y' : ι → L} (h : polynomial_relation_at_tuple y m C) (h₁ : homogeneous_family_principle Ψ y y') (h₂ : homogeneous_family_principle Ψ y' y) : polynomial_relation_at_tuple y' m C :=
  ⟨h.1, fun K _ _ _ u => (h.2 K u).trans ⟨fun ⟨z, a, b, c⟩ => ⟨z, a, homogeneous_family_trans h₂ b, c⟩,
    fun ⟨z, a, b, c⟩ => ⟨z, a, homogeneous_family_trans h₁ b, c⟩⟩⟩
theorem polynomial_condition_of_homogeneous_family [Algebra Ψ L] (h : polynomial_relation_at_tuple y m C) {z : ι → L} (hz : z ≠ 0) (hon : homogeneous_family_principle Ψ y z) :
    padic_matrix_polynomial_condition z (map (algebraMap Ψ L) C) := by
  let K := AlgebraicClosure L
  have hK : padic_matrix_polynomial_condition (algebraMap L K ∘ z) (map (algebraMap L K) (map (algebraMap Ψ L) C)) := by
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq Ψ L K]
    refine polynomial_condition_of_vanishing fun u hu => ?_
    rw [eval_map, ← aeval_def]
    refine (h.2 K u).2 ⟨algebraMap L K ∘ z, fun h0 => hz (funext fun i => ?_), ?_, hu⟩
    · exact (algebraMap L K).injective (by simpa using congrFun h0 i)
    · exact homogeneous_family_trans hon (homogeneous_family_equiv (IsScalarTower.toAlgHom Ψ L K) z).1
  exact (padic_polynomial_map_iff (algebraMap L K) z _).1 hK

theorem homogeneous_iff_padic [Infinite Ψ] [Algebra Ψ L] (h : polynomial_relation_at_tuple y m C) {z : ι → L} (hz : z ≠ 0) :
    homogeneous_family_principle Ψ y z ↔ padic_matrix_polynomial_condition z (map (algebraMap Ψ L) C) := by
  refine ⟨polynomial_condition_of_homogeneous_family h hz, fun wed_100 => ?_⟩
  have : Infinite L := Infinite.of_injective _ (algebraMap Ψ L).injective
  obtain ⟨K, _, _, _, u, hu, trace_bound_of_entry_bounds, exists_det_difference_representation⟩ := exists_generic_evaluation (Fin (m + 1)) hz
  let : Algebra Ψ K := ((algebraMap L K).comp (algebraMap Ψ L)).toAlgebra
  have : IsScalarTower Ψ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hC : aeval u C = 0 := by
    rw [← aeval_map_algebraMap L]
    exact (exists_det_difference_representation _).2 wed_100
  obtain ⟨z', hz', hon, h_loc_14619⟩ := (h.2 K u).1 hC
  have h_loc_758 : ∃ c : K, z' = c • (algebraMap L K ∘ z) := by
    by_contra eva_108
    have h2 := height_bound_add_twice_card_le hz eva_108 hu h_loc_14619
    have hle : ((Fintype.card (Fin (m + 1)) : ℕ) : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials L (exists_intermediate_field_with_indep_generators z') := by
      simp only [Fintype.card_fin] at trace_bound_of_entry_bounds h2 ⊢
      refine le_of_not_gt fun hlt => ?_
      obtain ⟨s, hs⟩ := Cardinal.lt_aleph0.1 (hlt.trans (Cardinal.natCast_lt_aleph0))
      have ha : trdeg_of_independent_coordinate_polynomials L (Set.range u) < Cardinal.aleph0 :=
        (le_self_add.trans trace_bound_of_entry_bounds.le).trans_lt
          (Cardinal.mul_lt_aleph0 (Cardinal.natCast_lt_aleph0) (Cardinal.natCast_lt_aleph0))
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.1 ha
      rw [hk] at trace_bound_of_entry_bounds h2
      rw [hs] at h2 hlt
      norm_cast at trace_bound_of_entry_bounds h2 hlt
      omega
    have hv' : padic_matrix_polynomial_condition z' (map (algebraMap L K) (map (algebraMap Ψ L) C)) := by
      rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq Ψ L K]
      exact polynomial_condition_of_homogeneous_family h hz' hon
    have h0 := eq_zero_of_valuation_independence hle hv'
    exact h.1.ne_zero ((map_eq_zero_iff _ (map_injective _ (algebraMap Ψ L).injective)).1 h0)
  obtain ⟨c, rfl⟩ := h_loc_758
  have hc : c ≠ 0 := by
    rintro rfl
    exact hz' (zero_smul _ _)
  have h1 : homogeneous_family_principle Ψ y (algebraMap L K ∘ z) := by
    have := homogeneous_family_trans hon (homogeneous_family_smul (c • (algebraMap L K ∘ z)) c⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  exact homogeneous_family_trans h1 (homogeneous_family_equiv (IsScalarTower.toAlgHom Ψ L K) z).2
theorem frame_valuation_bound_eq [Infinite Ψ] (hy : y ≠ 0) (hC : Irreducible C) (wed_100 : padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) C))
    (hm : (m : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y)) : polynomial_relation_at_tuple y m C ∧ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m := by
  have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) = m := by
    refine le_antisymm ?_ hm
    by_contra hlt
    have h1 : ((Fintype.card (Fin (m + 1)) : ℕ) : Cardinal) ≤ trdeg_of_independent_coordinate_polynomials Ψ (exists_intermediate_field_with_indep_generators y) := by
      rw [Fintype.card_fin, Nat.cast_succ]
      exact Cardinal.add_one_le_of_lt (not_le.1 hlt)
    exact hC.ne_zero (eq_zero_of_valuation_independence h1 wed_100)
  obtain ⟨C₀, hC₀, height_ratio_le⟩ := ValuationExtension_4.exists_frame_height_bound (Ψ := Ψ) hy trace_bound_of_entry_bounds
  obtain ⟨u, hu⟩ := hC₀.1.associated_of_dvd hC ((height_ratio_le C).1 wed_100)
  obtain ⟨t, ht, hut⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have h_le_350 : C = t • C₀ := by
    rw [← hu, hut, smul_eq_C_mul, mul_comm]
  exact ⟨h_le_350 ▸ polynomial_condition_smul hC₀ ht.ne_zero, trace_bound_of_entry_bounds⟩
theorem proportional_iff_mutual_homogeneous_relations [Infinite Ψ] [Algebra Ψ L] {y' : ι → L} (h : polynomial_relation_at_tuple y m C) (h' : polynomial_relation_at_tuple y' m C') :
    (∃ c : Ψ, C' = c • C) ↔ homogeneous_family_principle Ψ y y' ∧ homogeneous_family_principle Ψ y' y := by
  have hy := ne_zero_of_polynomial_condition h
  have hy' := ne_zero_of_polynomial_condition h'
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      rintro rfl
      exact h'.1.ne_zero (zero_smul _ _)
    have hv' : padic_matrix_polynomial_condition y' (map (algebraMap Ψ L) (c • C)) := (homogeneous_iff_padic h' hy').1 fun _ _ _ hP => hP
    have wed_100 : padic_matrix_polynomial_condition y (map (algebraMap Ψ Ω) C) := (homogeneous_iff_padic h hy).1 fun _ _ _ hP => hP
    refine ⟨(homogeneous_iff_padic h hy').2 ?_, (homogeneous_iff_padic h' hy).2 ?_⟩
    · unfold padic_matrix_polynomial_condition at hv' ⊢
      rw [smul_eq_C_mul, map_mul, map_C, map_mul, aeval_C] at hv'
      exact (mul_eq_zero.1 hv').resolve_left (by simpa using hc)
    · unfold padic_matrix_polynomial_condition at wed_100 ⊢
      rw [smul_eq_C_mul, map_mul, map_C, map_mul, aeval_C, wed_100, mul_zero]
  · rintro ⟨h₁, h₂⟩
    have hc := homogeneous_family_bound_transfer h h₁ h₂
    obtain ⟨t, μ, ht, -, hR⟩ := eq_smul_pow_of_same_zero_locus (L := AlgebraicClosure Ψ) (R := C') h.1
      fun u => (h'.2 _ u).trans (hc.2 _ u).symm
    have hμ : μ = 1 := by
      by_contra eva_108
      have hirr := h'.1
      rw [hR, smul_eq_C_mul] at hirr
      exact not_irreducible_pow eva_108 ((Associated.irreducible_iff
        (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.2 ht).map MvPolynomial.C))).1 hirr)
    subst hμ
    exact ⟨t, by rw [hR, pow_one]⟩
theorem aeval_double_eq_weighted_sum {S : Type} [CommRing S] [Algebra Ψ S] (P : MvPolynomial σ Ψ) (u : σ → S) :
    aeval (fun s => 2 * u s) P = aeval u (∑ α ∈ P.support, monomial α ((2 : Ψ) ^ α.degree * P.coeff α)) := by
  rw [aeval_def, eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aeval_monomial, Finsupp.prod, map_mul, map_pow, map_ofNat]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show α.degree = ∑ i ∈ α.support, α i from rfl]
  ring
theorem coeff_degree_scaled_sum (P : MvPolynomial σ Ψ) (β : σ →₀ ℕ) :
    (∑ α ∈ P.support, monomial α ((2 : Ψ) ^ α.degree * P.coeff α)).coeff β = 2 ^ β.degree * P.coeff β := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hβ
  · rfl
  · rw [notMem_support_iff.mp hβ, mul_zero]
theorem exists_pos_homogeneous_degree [CharZero Ψ] (h : polynomial_relation_at_tuple y m C) : ∃ δ, 0 < δ ∧ C.IsHomogeneous δ := by
  classical
  set R := ∑ α ∈ C.support, monomial α ((2 : Ψ) ^ α.degree * C.coeff α) with hR
  have two : (2 : AlgebraicClosure Ψ) ≠ 0 := by
    rw [← map_ofNat (algebraMap Ψ (AlgebraicClosure Ψ)) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hz : ∀ u : Fin (m + 1) × ι → AlgebraicClosure Ψ, aeval u R = 0 ↔ aeval u C = 0 := by
    intro u
    rw [← aeval_double_eq_weighted_sum, h.2 _ (fun s => 2 * u s), h.2 _ u]
    simp only [mul_assoc, ← Finset.mul_sum, mul_eq_zero, two, false_or]
  obtain ⟨t, μ, ht, hμ, h_loc_7742⟩ := eq_smul_pow_of_same_zero_locus h.1 hz
  have analytic_geometry : C ≠ 0 := h.1.ne_zero
  have hD : 0 < C.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc : C.coeff 0 ≠ 0 := fun hc => analytic_geometry (by rw [h0, hc, map_zero])
    apply h.1.not_isUnit
    rw [h0]
    exact (Ne.isUnit hc).map MvPolynomial.C
  have ten_101 : ∀ k : ℕ, (C ^ k).totalDegree = k * C.totalDegree := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ analytic_geometry) analytic_geometry, ih]; ring
  have hle : R.totalDegree ≤ C.totalDegree := by
    refine totalDegree_le_of_support_subset fun β hβ => ?_
    rw [mem_support_iff] at hβ ⊢
    rw [coeff_degree_scaled_sum] at hβ
    exact right_ne_zero_of_mul hβ
  have eval2_smul_of_is_homogeneous : (t • C ^ μ).totalDegree = μ * C.totalDegree := by
    rw [smul_eq_C_mul, totalDegree_mul_of_isDomain (by simpa using ht) (pow_ne_zero _ analytic_geometry), totalDegree_C,
      zero_add, ten_101]
  have hμ1 : μ = 1 := by
    rw [h_loc_7742, eval2_smul_of_is_homogeneous] at hle
    have : μ ≤ 1 := by nlinarith
    omega
  subst hμ1
  rw [pow_one] at h_loc_7742
  have h_loc_16179 : ∀ β, C.coeff β ≠ 0 → (2 : Ψ) ^ β.degree = t := by
    intro β hβ
    have := congrArg (fun P => P.coeff β) h_loc_7742
    rw [hR, coeff_degree_scaled_sum, coeff_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ hβ this
  have inj : ∀ a b : ℕ, (2 : Ψ) ^ a = 2 ^ b → a = b := by
    intro a b hab
    have : ((2 ^ a : ℕ) : Ψ) = ((2 ^ b : ℕ) : Ψ) := by push_cast; exact hab
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective this)
  obtain ⟨β₀, hβ₀⟩ := ne_zero_iff.mp analytic_geometry
  have hhom : C.IsHomogeneous β₀.degree := by
    intro β hβ
    change Finsupp.weight (fun _ => 1) β = _
    rw [← Finsupp.degree_eq_weight_one]
    exact inj _ _ ((h_loc_16179 β hβ).trans (h_loc_16179 β₀ hβ₀).symm)
  exact ⟨β₀.degree, by rw [← hhom.totalDegree analytic_geometry]; exact hD, hhom⟩
theorem polynomial_condition_map_embedding {h_loc_7724 Ω' : Type} [Field h_loc_7724] [Field Ω'] [Algebra h_loc_7724 Ω'] (e : Ψ ≃+* h_loc_7724) (j : Ω →+* Ω')
    (hj : ∀ a, j (algebraMap Ψ Ω a) = algebraMap h_loc_7724 Ω' (e a)) (h : polynomial_relation_at_tuple y m C) :
    polynomial_relation_at_tuple (j ∘ y) m (map e.toRingHom C) := by
  refine ⟨(MulEquiv.irreducible_iff (mapEquiv _ e)).mpr h.1, ?_⟩
  intro L _ _ _ u
  let _ : Algebra Ψ L := ((algebraMap h_loc_7724 L).comp e.toRingHom).toAlgebra
  have exi_115 : ∀ {σ : Type} (x : σ → L) (P : MvPolynomial σ Ψ), aeval x (map e.toRingHom P) = aeval x P := by
    intro σ x P
    simp only [aeval_def, eval₂_map]
    rfl
  have h_loc_10244 : ∀ P : MvPolynomial ι Ψ, aeval (j ∘ y) (map e.toRingHom P) = j (aeval y P) := by
    intro P
    rw [aeval_def, eval₂_map, aeval_def, eval₂_comp_left]
    congr 1
    ext a
    simp [hj]
  have h_loc_18286 : ∀ z : ι → L, homogeneous_family_principle h_loc_7724 (j ∘ y) z ↔ homogeneous_family_principle Ψ y z := by
    intro z
    constructor
    · intro hz d P hP hy
      rw [← exi_115]
      exact hz d _ (hP.map _) (by rw [h_loc_10244, hy, map_zero])
    · intro hz d P hP hy
      have hP' : map e.toRingHom (map e.symm.toRingHom P) = P := by
        rw [MvPolynomial.map_map]
        convert map_id P
        ext a
        simp
      rw [← hP', exi_115]
      refine hz d _ (hP.map _) ?_
      apply j.injective
      rw [← h_loc_10244, hP', hy, map_zero]
  rw [exi_115, h.2 L u]
  simp only [h_loc_18286]
theorem exists_maximal_coordinate_2 (O : ValuationSubring L) {z : ι → L} (hz : z ≠ 0) :
    ∃ j, z j ≠ 0 ∧ O.valuation (z j) = sup_coordinate_valuation O z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => O.valuation (z i)
  refine ⟨j, fun h0 => hi ?_, hj.symm⟩
  have hle : O.valuation (z i) ≤ O.valuation (z j) :=
    hj ▸ Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
  rw [h0, map_zero, le_zero_iff] at hle
  exact (Valuation.zero_iff _).mp hle

theorem sup_valuation_normalized_eq_one (O : ValuationSubring L) {z : ι → L} {j : ι} (hj0 : z j ≠ 0)
    (hj : O.valuation (z j) = sup_coordinate_valuation O z) : sup_coordinate_valuation O ((z j)⁻¹ • z) = 1 := by
  have wed_100 : O.valuation (z j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hj0
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.mpr wed_100), mul_one, hj]
    exact Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
  · refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun i => O.valuation (((z j)⁻¹ • z) i)) (Finset.mem_univ j))
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_cancel₀ wed_100]

theorem valuation_test_iff_exists_normalized_point [Algebra Ψ L] [IsAlgClosed L] (O : ValuationSubring L) (h : polynomial_relation_at_tuple y m C) (u : Fin (m + 1) × ι → L)
    (hu : ∀ a, u a ∈ O) : O.valuation (aeval u C) < isi_100 O (map (algebraMap Ψ L) C) ↔
      ∃ z : ι → L, sup_coordinate_valuation O z = 1 ∧ homogeneous_family_principle Ψ y z ∧ ∀ a, O.valuation (∑ i, u (a, i) * z i) < 1 := by
  classical
  have hP : map (algebraMap Ψ L) C ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap Ψ L) : MvPolynomial _ Ψ →+* MvPolynomial _ L),
      (map_injective _ (algebraMap Ψ L).injective).eq_iff]
    exact h.1.ne_zero
  have heval : ∀ w : Fin (m + 1) × ι → L, aeval w C = eval w (map (algebraMap Ψ L) C) := fun w => by
    rw [aeval_def, eval_map]
  rw [heval, local_test_iff_exists_nearby_root O hP hu]
  constructor
  · rintro ⟨u', hu', h0⟩
    obtain ⟨z, hz, hyz, h_loc_14619⟩ := (h.2 L u').mp ((heval u').trans h0)
    obtain ⟨j, hj0, hj⟩ := exists_maximal_coordinate_2 O hz
    have hmax := sup_valuation_normalized_eq_one O hj0 hj
    refine ⟨(z j)⁻¹ • z, hmax, homogeneous_family_trans hyz (homogeneous_family_smul z _), fun a => ?_⟩
    have hsum : ∑ i, u' (a, i) * ((z j)⁻¹ • z) i = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (z j)⁻¹, ← Finset.mul_sum, h_loc_14619 a, mul_zero]
    rw [← sub_zero (∑ i, u (a, i) * ((z j)⁻¹ • z) i), ← hsum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [← sub_mul, map_mul]
    have h1 : O.valuation (u (a, i) - u' (a, i)) < 1 := by
      rw [Valuation.map_sub_swap]; exact hu' _
    have h2 : O.valuation (((z j)⁻¹ • z) i) ≤ 1 :=
      hmax ▸ Finset.le_sup (f := fun i => O.valuation (((z j)⁻¹ • z) i)) (Finset.mem_univ i)
    calc O.valuation (u (a, i) - u' (a, i)) * O.valuation (((z j)⁻¹ • z) i)
        ≤ O.valuation (u (a, i) - u' (a, i)) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  · rintro ⟨z, coordinate_height_bound_one, hyz, hs⟩
    have h_loc_8439 : z ≠ 0 := by
      rintro rfl
      have hle : sup_coordinate_valuation O (0 : ι → L) ≤ 0 := Finset.sup_le fun i _ => by simp
      rw [coordinate_height_bound_one] at hle
      exact absurd hle (not_le.mpr zero_lt_one)
    obtain ⟨j, hj0, hj⟩ := exists_maximal_coordinate_2 O h_loc_8439
    have h_loc_9170 : O.valuation (z j) = 1 := hj.trans coordinate_height_bound_one
    refine ⟨fun p => u p - if p.2 = j then (∑ k, u (p.1, k) * z k) / z j else 0, fun p => ?_, ?_⟩
    · rw [sub_sub_cancel_left, Valuation.map_neg]
      split_ifs
      · rw [map_div₀, h_loc_9170, div_one]
        exact hs p.1
      · rw [map_zero]
        exact zero_lt_one
    · rw [← heval]
      refine (h.2 L _).mpr ⟨z, h_loc_8439, hyz, fun a => ?_⟩
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, div_mul_cancel₀ _ hj0, sub_self]
end analytic_immersion_algebraic_dependence

end
end ValuedFieldExtensions_6.ValuationExtension_4
