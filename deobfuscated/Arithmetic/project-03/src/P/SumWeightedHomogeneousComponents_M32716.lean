module
public import P.FrameIndexWeight_M53790
public import P.AbelianHeightBoundOfPolynomialBound_M55241

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem relative_degree_zero (d : ℕ) : relative_degree_bound_2 d (0 : relative_polynomial g) := by
  simpa using relative_degree_algebra_map (g := g) (period_degree_zero d)

private theorem relative_degree_one : relative_degree_bound_2 0 (1 : relative_polynomial g) := by
  simpa using relative_degree_algebra_map (g := g) (constant_has_degree_zero (g := g) 1)

private theorem relative_degree_bound_2.relative_degree_rat_mul {d : ℕ} (q : ℚ) {x : relative_polynomial g}
    (hx : relative_degree_bound_2 d x) : relative_degree_bound_2 d (algebraMap ℚ (relative_polynomial g) q * x) := by
  have hq : algebraMap ℚ (relative_polynomial g) q = algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
      (algebraMap ℂ (polynomial_index_space_1 g) (algebraMap ℚ ℂ q)) :=
    congrArg (fun f : ℚ →+* relative_polynomial g => f q) (RingHom.ext_rat _
      ((algebraMap (polynomial_index_space_1 g) (relative_polynomial g)).comp ((algebraMap ℂ (polynomial_index_space_1 g)).comp (algebraMap ℚ ℂ))))
  have h := (relative_degree_algebra_map (constant_has_degree_zero (g := g) (algebraMap ℚ ℂ q))).mul hx
  rwa [zero_add, ← hq] at h

private theorem relative_degree_bound_2.relative_degree_pow {w : ℕ} {x : relative_polynomial g} (hx : relative_degree_bound_2 w x)
    (n : ℕ) : relative_degree_bound_2 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact relative_degree_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

private theorem relative_degree_bound_2.relative_degree_prod {ι : Type*} (t : Finset ι) (deg : ι → ℕ)
    (x : ι → relative_polynomial g) (hx : ∀ i ∈ t, relative_degree_bound_2 (deg i) (x i)) :
    relative_degree_bound_2 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact relative_degree_one
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem relative_degree_bound_2.relative_degree_sum {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → relative_polynomial g)
    (hx : ∀ i ∈ t, relative_degree_bound_2 d (x i)) : relative_degree_bound_2 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact relative_degree_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem relative_degree_aeval_weighted_homogeneous {σ : Type*} {w : σ → ℕ} {x : σ → relative_polynomial g}
    (hx : ∀ s, relative_degree_bound_2 (w s) (x s)) {G : MvPolynomial σ ℚ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : relative_degree_bound_2 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine relative_degree_bound_2.relative_degree_sum _ _ fun m hm => ?_
  refine relative_degree_bound_2.relative_degree_rat_mul _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact relative_degree_bound_2.relative_degree_prod _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact relative_degree_bound_2.relative_degree_pow (hx i) (m i)

private theorem relative_degree_bound_2.relative_degree_div {m d : ℕ} {a b : relative_polynomial g}
    (ha : relative_degree_bound_2 m a) (hb : relative_degree_bound_2 d b) (analytic_polynomial_condition_of_special_linear : b ≠ 0) (hdm : d ≤ m) :
    relative_degree_bound_2 (m - d) (a / b) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hae⟩ := ha
  obtain ⟨e₂, P', Q', hQ', hP', h_arg_7738, hbe⟩ := hb
  have hinj := IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)
  have h_ne_zero_1206 : P' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hbe
    exact hbe.elim analytic_polynomial_condition_of_special_linear ((map_ne_zero_iff _ hinj).mpr hQ')
  refine ⟨e₁ + (d + e₂), P * Q', Q * P', mul_ne_zero hQ h_ne_zero_1206, ?_, hQf.mul hP', ?_⟩
  · convert hP.mul h_arg_7738 using 1
    omega
  · rw [map_mul, map_mul, ← hae, ← hbe]
    field_simp

private theorem relative_degree_bound_frame_polynomial
    (o : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) :
    relative_degree_bound_2 (frame_index_weight_1 g M o) (relative_polynomial_of_index g M o) := by
  rcases o with _ | a | f | E
  · exact relative_degree_algebra_map (constant_has_degree_zero _)
  · exact relative_degree_algebra_map (theta_constant_period_degree M a)
  · exact relative_degree_algebra_map (frame_index_degree_1 M f)
  · exact relative_degree_algebra_map (period_degree_of_rank_index_polynomial M E)

private theorem sum_weighted_homogeneous_components {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private theorem period_kernel_relation {P : MvPolynomial
    (Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) ℚ}
    (hP : P ∈ RingHom.ker (aeval (R := ℚ) (relative_polynomial_of_index g M))) (m : ℕ) :
    weightedHomogeneousComponent (frame_index_weight_1 g M) m P ∈ RingHom.ker (aeval (R := ℚ) (relative_polynomial_of_index g M)) := by
  classical
  rw [RingHom.mem_ker] at hP ⊢
  have hsum : ∑ k ∈ P.support.image (Finsupp.weight (frame_index_weight_1 g M)),
      aeval (relative_polynomial_of_index g M) (weightedHomogeneousComponent (frame_index_weight_1 g M) k P) = 0 := by
    rw [← map_sum, sum_weighted_homogeneous_components, hP]
  by_cases hm : m ∈ P.support.image (Finsupp.weight (frame_index_weight_1 g M))
  · exact relative_degree_bound_2.integral_relation_of_relatively_closed (fun k _ => relative_degree_aeval_weighted_homogeneous
      relative_degree_bound_frame_polynomial (weightedHomogeneousComponent_isWeightedHomogeneous k P)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hm (Finset.mem_image.2 ⟨d, hd, hdm⟩),
      map_zero]

private theorem weighted_component_mul_eq_zero_of_lt {σ : Type*} {w : σ → ℕ}
    (P : MvPolynomial σ ℚ) {H : MvPolynomial σ ℚ} {D k : ℕ} (hH : H.IsWeightedHomogeneous w D)
    (hk : k < D) : weightedHomogeneousComponent w k (P * H) = 0 := by
  classical
  ext μ
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hμ
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun norm_bound_operator_action hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : H.coeff norm_bound_operator_action.2 = 0
    · rw [hb, mul_zero]
    · have h1 := hH hb
      have h2 : Finsupp.weight w μ = Finsupp.weight w norm_bound_operator_action.1 + Finsupp.weight w norm_bound_operator_action.2 := by
        rw [← hab, map_add]
      omega
  · rfl

private theorem weighted_homogeneous_factor {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] (h_prime_4 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s H : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hH : H.IsWeightedHomogeneous w d) (h_ne_zero_173 : H ∉ 𝔭) (h_le_3771 : m < d)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 s) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H))) :
    s ∈ 𝔭 := by
  classical
  obtain ⟨p, hp, hpe⟩ := hint
  have hinj := IsFractionRing.injective (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have h_le_7456 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact h_ne_zero_173
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p)
    (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 s) /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H)) (Ideal.Quotient.mk 𝔭 H)
  rw [mul_div_cancel₀ _ h_le_7456, hpe, mul_zero, Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj,
    Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  choose Q hQ using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (p.coeff i)
  have hmem : ∑ i ∈ Finset.range p.natDegree, Q i * (H ^ (p.natDegree - i) * s ^ i) +
      s ^ p.natDegree ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_scaleRoots, map_mul, map_mul, map_pow, map_pow, hQ, mul_assoc]
  have hsn : (s ^ p.natDegree).IsWeightedHomogeneous w (p.natDegree * m) := by
    simpa using hs.pow p.natDegree
  have hc := h_prime_4 _ hmem (p.natDegree * m)
  rw [map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_, zero_add,
    hsn.weightedHomogeneousComponent_same] at hc
  · exact ‹𝔭.IsPrime›.mem_of_pow_mem _ hc
  · rw [Finset.mem_range] at hi
    refine weighted_component_mul_eq_zero_of_lt _ ((hH.pow _).mul (hs.pow _)) ?_
    have h3 : (p.natDegree - i) * m < (p.natDegree - i) * d :=
      Nat.mul_lt_mul_of_pos_left h_le_3771 (Nat.sub_pos_of_lt hi)
    have h4 : p.natDegree * m = (p.natDegree - i) * m + i * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
    rw [smul_eq_mul, smul_eq_mul]
    omega

private theorem aeval_mem_level_subfield (P : MvPolynomial
    (Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) ℚ) :
    aeval (relative_polynomial_of_index g M) P ∈ level_subfield g M := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P o hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (Subfield.subset_closure ⟨o, rfl⟩)

theorem exists_integral_homogeneous_decomposition {x : relative_polynomial g} (hx : x ∈ level_subfield g M)
    (hint : IsIntegral (relative_level_subalgebra g M) x) : ∃ (D : ℕ) (xs : ℕ → relative_polynomial g),
    (∀ d, relative_degree_bound_2 d (xs d) ∧ xs d ∈ level_subfield g M ∧ IsIntegral (relative_level_subalgebra g M) (xs d)) ∧
      x = ∑ d ∈ Finset.range D, xs d := by
  classical
  set ev : MvPolynomial (Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) ℚ →ₐ[ℚ]
    relative_polynomial g := aeval (relative_polynomial_of_index g M) with exi_115
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hκ : Function.Injective (Ideal.kerLiftAlg ev) := Ideal.kerLiftAlg_injective ev
  let ψ : FractionRing (MvPolynomial (Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) ℚ ⧸
      RingHom.ker ev) →+* relative_polynomial g := IsFractionRing.lift hκ
  have hψ : ∀ a, ψ (algebraMap _ _ a) = (Ideal.kerLiftAlg ev) a := IsFractionRing.lift_algebraMap hκ
  have h_loc_12941 : ∀ P, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) P)) = ev P := fun P =>
    (hψ _).trans (Ideal.kerLiftAlg_mk ev P)
  have hA : ∀ P, ev P ∈ relative_level_subalgebra g M := fun P => by
    rw [relative_level_subalgebra, Algebra.adjoin_range_eq_range_aeval, exi_115]
    exact ⟨P, rfl⟩
  have h_mem_884 : ∀ a, (Ideal.kerLiftAlg ev) a ∈ relative_level_subalgebra g M := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk ev]
    exact hA P
  let e₀ := (Ideal.kerLiftAlg ev).codRestrict (relative_level_subalgebra g M) h_mem_884
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun a => ?_⟩
    have ha : (a : relative_polynomial g) ∈ ev.range := by
      rw [exi_115, ← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨Ideal.Quotient.mk _ P, Subtype.ext hP⟩
  let e := RingEquiv.ofBijective e₀ he₀
  have he : ∀ a, ((e a : relative_level_subalgebra g M) : relative_polynomial g) = (Ideal.kerLiftAlg ev) a := fun _ => rfl
  have hrange : level_subfield g M ≤ ψ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (h_loc_12941 (X o)).trans (aeval_X _ o)⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (hrange hx)
  have hcomp : (algebraMap (relative_level_subalgebra g M) (relative_polynomial g)).comp e.toRingHom =
      ψ.comp (algebraMap _ _) := RingHom.ext fun a => (he a).trans (hψ a).symm
  have hy : IsIntegral (MvPolynomial (Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) ℚ ⧸
      RingHom.ker ev) y := by
    obtain ⟨p, hp, hpe⟩ := hint
    refine ⟨p.map (e.symm : relative_level_subalgebra g M →+* _), hp.map _, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hpe using 2
    ext a
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ]
    rw [← he, e.apply_symm_apply]
    rfl
  obtain ⟨H, d, hH, h_ne_zero_173, T, s, hs, h_loc_19086, h_loc_4031⟩ :=
    w_arith.AbelianHeights_1.dedekind_fiber.integral_polynomial_condition_holds w_arith.AbelianHeights_1.dedekind_fiber.integral_arithmetic_identity
      w_arith.AbelianHeights_1.dedekind_fiber.polynomial_submodule_criterion_2 _ (frame_index_weight_1 g M) (RingHom.ker ev)
      (fun P hP m => period_kernel_relation hP m) y hy
  have h_ne_zero_1038 : ev H ≠ 0 := fun h0 => h_ne_zero_173 (RingHom.mem_ker.mpr h0)
  have h_loc_10819 : ∀ m, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) (s m)) /
      algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) H)) = ev (s m) / ev H := fun m => by
    rw [map_div₀, h_loc_12941, h_loc_12941]
  have h_mem_1399 : ∀ m ∈ T, IsIntegral (relative_level_subalgebra g M) (ev (s m) / ev H) := fun m hm => by
    rw [← h_loc_10819]
    exact (h_loc_4031 m hm).map_of_comp_eq _ ψ hcomp
  have h_lt_682 : ∀ m ∈ T, m < d → ev (s m) / ev H = 0 := fun m hm h_le_3771 => by
    rw [RingHom.mem_ker.mp (weighted_homogeneous_factor
      (fun P hP k => period_kernel_relation hP k) (hs m) hH h_ne_zero_173 h_le_3771 (h_loc_4031 m hm)),
      zero_div]
  have h_le_5286 : ∀ m, d ≤ m → relative_degree_bound_2 (m - d) (ev (s m) / ev H) := fun m hdm =>
    relative_degree_bound_2.relative_degree_div (relative_degree_aeval_weighted_homogeneous relative_degree_bound_frame_polynomial (hs m))
      (relative_degree_aeval_weighted_homogeneous relative_degree_bound_frame_polynomial hH) h_ne_zero_1038 hdm
  have h_loc_16142 : ∀ m, ev (s m) / ev H ∈ level_subfield g M := fun m =>
    div_mem (aeval_mem_level_subfield _) (aeval_mem_level_subfield _)
  refine ⟨T.sup id + 1, fun k => if k + d ∈ T then ev (s (k + d)) / ev H else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with hk
    · refine ⟨?_, h_loc_16142 _, h_mem_1399 _ hk⟩
      simpa using h_le_5286 (k + d) (Nat.le_add_left d k)
    · exact ⟨relative_degree_zero k, zero_mem _, isIntegral_zero⟩
  · rw [h_loc_19086, map_sum, Finset.sum_congr rfl fun m _ => h_loc_10819 m]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + d) (fun k _ hk => ?_) (fun a _ _ b _ _ hab => by omega)
      (fun m hm hm0 => ?_) (fun k _ hk => ?_)
    · by_contra h_mem_1543
      exact hk (ite_eq_right h_mem_1543)
    · have hdm : d ≤ m := by
        by_contra hlt
        exact hm0 (h_lt_682 m hm (by omega))
      refine ⟨m - d, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le m d).trans
        (Finset.le_sup (f := id) hm))), ?_, by omega⟩
      rwa [Nat.sub_add_cancel hdm, ite_eq_left hm]
    · have h_mem_1543 : k + d ∈ T := by
        by_contra h_mem_1543
        exact hk (ite_eq_right h_mem_1543)
      exact ite_eq_left h_mem_1543

end w_arith.AbelianHeights_1.PolynomialRelations_11
