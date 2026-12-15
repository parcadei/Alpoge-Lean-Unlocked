module
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.core_hypothesis_2
open MvPolynomial

variable (S : SmoothHomogeneousPresentation) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aeval_smul_of_is_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem homogeneous_aeval_eq_zero_iff {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L]
    {P : ω.FieldValuedPoint L} {x}
    (h : P.BaseChangeCompatibility x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
  rw [hx, aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aeval_alg_hom_apply {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem eval_eq_aeval (x : Fin (S.r + 1) → S.E) (F : MvPolynomial (Fin (S.r + 1)) S.E) :
    eval x F = aeval x F := rfl

private theorem aeval_substitution_3 {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (z : Fin (S.r + 1) → A) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
    (F : MvPolynomial (Fin (S.r + 1)) S.k) :
    aeval (fun l => aeval z (a l)) F = aeval z (bind₁ a (map (algebraMap S.k S.E) F)) := by
  rw [aeval_bind₁, aeval_map_algebraMap]

theorem point_subgroup_eq_of_witt_eq {P : S.G.FieldValuedPoint K} {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (h : S.binary_witt_polynomials P = H) :
    S.point_subgroup P = H := by
  ext b
  rw [S.mem_point_subgroup_iff P b]
  constructor
  · intro hb
    have h0 : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials P := by rw [h]; exact H.zero_mem
    have h1 := hb 0 h0
    rw [h, zero_add] at h1
    exact h1
  · intro hb p hp
    rw [h] at hp ⊢
    exact H.add_mem hp hb

theorem hom_103 {Z : S.G.FieldValuedPoint K₀} {p : S.G.FieldValuedPoint S.E} {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E}
    {o : Fin (S.r + 1)} (int_109 : Z.BaseChangeCompatibility ζ) (hp : p.BaseChangeCompatibility x) (hζ : ζ o = 1) (hx : x o = 1) (h : Z.Specialises_1 S.E p)
    {F : MvPolynomial (Fin (S.r + 1)) S.E} (hF : aeval ζ F = 0) : eval x F = 0 := by
  rw [eval_eq_aeval]
  exact (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing (E := S.E) int_109 hp hζ hx).1 h F hF

theorem exists_specialization_chart {Z : S.G.FieldValuedPoint K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (int_109 : Z.BaseChangeCompatibility ζ)
    (hζ : ζ o = 1) {p : S.G.FieldValuedPoint S.E} {x : Fin (S.r + 1) → S.E} (hp : p.BaseChangeCompatibility x) (hx : x o = 1)
    (h_mem_666 : Z.Specialises_1 S.E p) : ∃ J : AddSubgroup (S.G.FieldValuedPoint K₀ × S.G.FieldValuedPoint S.E),
      (∀ (Q : S.G.FieldValuedPoint K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
        Q.BaseChangeCompatibility (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
          ∃ q : S.G.FieldValuedPoint S.E, q.BaseChangeCompatibility (fun l => eval x (a l)) ∧ (Q, q) ∈ J) ∧
      (∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
        Q.BaseChangeCompatibility (fun l => aeval ζ (a l)) ∧ q.BaseChangeCompatibility fun l => eval x (a l)) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises_1 S.E q := by
  classical
  set ψ := (aeval ζ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K₀).rangeRestrict
  have hψ : Function.Surjective ψ := AlgHom.rangeRestrict_surjective _
  have h_loc_13641 : ∀ F, ((ψ F : K₀)) = aeval ζ F := fun F => rfl
  have exists_det_difference_representation : ∀ F ∈ RingHom.ker ψ, (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    have h0 : aeval ζ F = 0 := by rw [← h_loc_13641, hF]; rfl
    rw [← eval_eq_aeval]
    exact hom_103 S int_109 hp hζ hx h_mem_666 h0
  let φ := (Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) exists_det_difference_representation).comp
    (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom
  have hφ : ∀ F, φ (ψ F) = eval x F := by
    intro F
    have he : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F) = Ideal.Quotient.mk _ F := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) exists_det_difference_representation
      ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F)) = eval x F
    rw [he, Ideal.Quotient.liftₐ_apply]
    rfl
  obtain ⟨J, blo_104, -⟩ := S.exists_joint_measure_of_steps (K := K₀) (L := S.E) (Subalgebra.val _) Subtype.val_injective φ
  have hb : ∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      Q.BaseChangeCompatibility (fun l => aeval ζ (a l)) ∧ q.BaseChangeCompatibility fun l => eval x (a l) := by
    intro Q q hQq
    obtain ⟨z, hQz, hqz⟩ := (blo_104 Q q).1 hQq
    choose a ha using fun l => hψ (z l)
    refine ⟨a, ?_, ?_⟩
    · convert hQz using 2 with l
      rw [← ha l]; rfl
    · convert hqz using 2 with l
      rw [← ha l, hφ]
  refine ⟨J, ?_, hb, ?_⟩
  · intro Q a hQ b analytic_polynomial_condition_of_special_linear eva_108
    have heq : ∀ i, aeval (fun l => eval x (a l)) (S.ρ i) = 0 := by
      intro i
      have h0 := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate S.homogeneous hQ i
      rw [aeval_substitution_3] at h0
      have h1 := hom_103 S int_109 hp hζ hx h_mem_666 h0
      rw [eval_eq_aeval, ← aeval_substitution_3] at h1
      exact h1
    obtain ⟨q, hq⟩ : ∃ q : S.G.FieldValuedPoint S.E, q.BaseChangeCompatibility fun l => eval x (a l) :=
      HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous heq ⟨b, analytic_polynomial_condition_of_special_linear, eva_108⟩
    refine ⟨q, hq, (blo_104 Q q).2 ⟨fun l => ψ (a l), ?_, ?_⟩⟩
    · exact hQ
    · convert hq using 2 with l
      exact hφ (a l)
  · intro Q q hQq
    unfold HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1
    intro F e hF h0
    obtain ⟨a, hQ, hq⟩ := hb Q q hQq
    rw [homogeneous_aeval_eq_zero_iff hQ hF] at h0
    rw [homogeneous_aeval_eq_zero_iff hq hF]
    have h1 : aeval ζ (bind₁ a F) = 0 := by rw [aeval_bind₁]; exact h0
    have h2 := hom_103 S int_109 hp hζ hx h_mem_666 h1
    rw [eval_eq_aeval, aeval_bind₁] at h2
    exact h2

theorem eq_zero_of_specializes_zero {q : S.G.FieldValuedPoint S.E} (h : (0 : S.G.FieldValuedPoint K₀).Specialises_1 S.E q) : q = 0 := by
  classical
  set e0 := (0 : S.G.FieldValuedPoint S.E).1.rep
  have h0 : (0 : S.G.FieldValuedPoint K₀).BaseChangeCompatibility fun l => algebraMap S.E K₀ (e0 l) := by
    have h1 := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀)
      (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (0 : S.G.FieldValuedPoint S.E))
    rw [map_zero] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, e0 m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact (0 : S.G.FieldValuedPoint S.E).1.rep_nonzero (funext hcon)
  have hrel : ∀ l, e0 m * q.1.rep l = e0 l * q.1.rep m := by
    intro l
    have hF : (C (e0 m) * X l - C (e0 l) * X m : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have h1 : aeval (0 : S.G.FieldValuedPoint K₀).1.rep (C (e0 m) * X l - C (e0 l) * X m) = 0 := by
      rw [homogeneous_aeval_eq_zero_iff h0 hF]
      simp only [map_sub, map_mul, aeval_C, aeval_X]
      ring
    have h2 := h _ 1 hF h1
    simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h2
    exact sub_eq_zero.1 h2
  set c := q.1.rep m / e0 m
  have hq : q.1.rep = c • e0 := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination hrel l
  have hc : c ≠ 0 := fun hc0 => q.1.rep_nonzero (by rw [hq, hc0, zero_smul])
  have hq' : q.BaseChangeCompatibility (c • e0) := by rw [← hq]; exact HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep q
  exact HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext hq' ((HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (0 : S.G.FieldValuedPoint S.E)).smul hc)

theorem exists_homogeneous_coordinate_family {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)}
    (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤) (hζ : ζ o = 1) (Ψ : S.G.FieldValuedPoint K₀) :
    ∃ (d : ℕ) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), (∀ l, (a l).IsHomogeneous d) ∧
      Ψ.BaseChangeCompatibility fun l => aeval ζ (a l) := by
  classical
  have key : ∀ y : K₀, ∃ p s : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval ζ s ≠ 0 ∧ y * aeval ζ s = aeval ζ p := by
    intro y
    have hy : y ∈ IntermediateField.adjoin S.E (Set.range ζ) := by rw [hgen]; exact IntermediateField.mem_top
    obtain ⟨u, hu, v, wed_100, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hu wed_100
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨s, rfl⟩ := wed_100
    by_cases hs : aeval ζ s = 0
    · exact ⟨0, 1, by simp, by simp [hs]⟩
    · exact ⟨p, s, hs, div_mul_cancel₀ _ hs⟩
  choose p s hs hps using fun l => key (Ψ.1.rep l)
  let c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => p l * ∏ m ∈ Finset.univ.erase l, s m
  have hu : ∏ m, aeval ζ (s m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => hs m
  have hc : Ψ.BaseChangeCompatibility fun l => aeval ζ (c l) := by
    have h1 := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep Ψ).smul hu
    convert h1 using 1
    funext l
    simp only [c, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hps l, mul_assoc]
    rw [← Finset.mul_prod_erase Finset.univ (fun m => aeval ζ (s m)) (Finset.mem_univ l)]
    ring
  set N := Finset.univ.sup fun l => (c l).totalDegree
  have hN : ∀ l, (c l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l)
  choose a ha hae using fun l => exists_homogenization_of_total_degree_le (c l) o N (hN l)
  refine ⟨N, a, ha, ?_⟩
  convert hc using 2 with l
  exact hae l K₀ ζ hζ

theorem exists_chart_of_aeval_ne_zero {Z : S.G.FieldValuedPoint K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (int_109 : Z.BaseChangeCompatibility ζ)
    (hζ : ζ o = 1) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (hF : F.IsHomogeneous d) (h : aeval ζ F ≠ 0) :
    ∃ p ∈ S.binary_witt_polynomials Z, ∃ x, p.BaseChangeCompatibility x ∧ x o = 1 ∧ eval x F ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have nonvanishing_on_closed_ball_of_frequently : S.point_specialization_condition (S.binary_witt_polynomials Z) Z := (S.point_condition_iff_specialises Z Z).2 (by intro q e hq h0; exact h0)
  have h_loc_24831 : (X o * F).IsHomogeneous (1 + d) := (isHomogeneous_X _ o).mul hF
  have h_mem_816 : ∀ p ∈ S.binary_witt_polynomials Z, aeval p.1.rep (X o * F) = 0 := by
    intro p hp
    by_cases hpo : p.1.rep o = 0
    · simp [hpo]
    · have hx : p.BaseChangeCompatibility ((p.1.rep o)⁻¹ • p.1.rep) := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p).smul (inv_ne_zero hpo)
      have h1 := hcon p hp _ hx (by simp [hpo])
      rw [homogeneous_aeval_eq_zero_iff hx h_loc_24831, map_mul, ← eval_eq_aeval S _ F, h1, mul_zero]
  have h1 := nonvanishing_on_closed_ball_of_frequently (X o * F) _ h_loc_24831 h_mem_816
  rw [homogeneous_aeval_eq_zero_iff int_109 h_loc_24831, map_mul, aeval_X, hζ, one_mul] at h1
  exact h h1

theorem specialization_coordinate_compatibility {Z : S.G.FieldValuedPoint K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (int_109 : Z.BaseChangeCompatibility ζ)
    (hζ : ζ o = 1) {p : S.G.FieldValuedPoint S.E} {x : Fin (S.r + 1) → S.E} (hp : p.BaseChangeCompatibility x) (hx : x o = 1)
    (h_mem_666 : Z.Specialises_1 S.E p) (c : S.G.FieldValuedPoint S.E) : ∃ w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (Z + S.const K₀ c).BaseChangeCompatibility (fun l => aeval ζ (w l)) ∧ (p + c).BaseChangeCompatibility fun l => eval x (w l) := by
  classical
  set y := (-c : S.G.FieldValuedPoint S.E).1.rep
  have hy : (-c : S.G.FieldValuedPoint S.E).BaseChangeCompatibility y := HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep _
  obtain ⟨j, l₀, hjl⟩ := S.G.complete S.E p (-c) x y hp hy
  let w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    bind₁ (Sum.elim X fun m => C (y m)) (map (algebraMap S.k S.E) (S.G.law j l))
  have exi_115 : ∀ {A : Type} [Field A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
      (z : Fin (S.r + 1) → A) (l : Fin (S.r + 1)),
      aeval z (w l) = aeval (Sum.elim z fun m => algebraMap S.E A (y m)) (S.G.law j l) := by
    intro A _ _ _ _ z l
    have h_loc_24996 : (fun t => aeval z (Sum.elim X (fun m => C (y m)) t)) = Sum.elim z fun m => algebraMap S.E A (y m) := by
      funext t
      cases t <;> simp
    simp only [w, aeval_bind₁, aeval_map_algebraMap, h_loc_24996]
  have h_loc_11066 : ∀ l, eval x (w l) = aeval (Sum.elim x y) (S.G.law j l) := by
    intro l
    (rw [eval_eq_aeval, exi_115]) <;> rfl
  have hc' : (S.const K₀ (-c)).BaseChangeCompatibility fun m => algebraMap S.E K₀ (y m) :=
    S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hy
  have eva_108 : aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l₀) ≠ 0 := by
    intro h0
    rw [← exi_115] at h0
    exact hjl (by rw [← h_loc_11066]; exact hom_103 S int_109 hp hζ hx h_mem_666 h0)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (Z - S.const K₀ (-c)).BaseChangeCompatibility fun l =>
        aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l) :=
      S.G.sound K₀ Z (S.const K₀ (-c)) _ _ int_109 hc' j l₀ eva_108
    rw [map_neg, sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact exi_115 ζ l
  · have h1 : (p - -c).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (S.G.law j l) := S.G.sound S.E p (-c) x y hp hy j l₀ hjl
    rw [sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact h_loc_11066 l

theorem base_change_restrict_scalars {Z Ψ : S.G.FieldValuedPoint K₀} {ζ : Fin (S.r + 1) → K₀} (int_109 : Z.BaseChangeCompatibility ζ) (f : K₀ →ₐ[S.E] K₀)
    {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E}
    (hw : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).BaseChangeCompatibility fun l => aeval ζ (w l))
    {a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (ha : ∀ l, (a l).IsHomogeneous d)
    (hΨ : Ψ.BaseChangeCompatibility fun l => aeval ζ (a l)) :
    (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).BaseChangeCompatibility fun l => aeval ζ (bind₁ w (a l)) := by
  have h1 : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).BaseChangeCompatibility fun l => f (ζ l) :=
    S.G.base_change_compatibility_map S.homogeneous (f.restrictScalars S.k) int_109
  obtain ⟨u, hu, hfu⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hw h1
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).BaseChangeCompatibility fun l => f (aeval ζ (a l)) :=
    S.G.base_change_compatibility_map S.homogeneous (f.restrictScalars S.k) hΨ
  have h3 : ∀ l, f (aeval ζ (a l)) = u ^ d * aeval ζ (bind₁ w (a l)) := by
    intro l
    rw [← aeval_alg_hom_apply f ζ (a l), hfu, aeval_smul_of_is_homogeneous (ha l), aeval_bind₁]
  have h4 := h2.smul (inv_ne_zero (pow_ne_zero d hu))
  convert h4 using 1
  funext l
  rw [Pi.smul_apply, smul_eq_mul, h3, inv_mul_cancel_left₀ (pow_ne_zero d hu)]

end Corollaries_1.LogCotangent_1.core_hypothesis_2
