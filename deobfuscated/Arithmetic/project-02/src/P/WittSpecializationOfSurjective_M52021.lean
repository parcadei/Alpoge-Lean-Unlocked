module
public import P.GrowthDualityHypotheses_M48503
public import P.HomogeneousAdditionBaseChange_M40829
public import P.AdjoinEqTopOfConsecutiveOrders_M84330

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.lifted_polynomial_growth
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem total_degree_aeval_le {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have height_bound_prod : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact height_bound_prod.trans (Nat.mul_le_mul_right D this)

private theorem aeval_sum_coordinates {k E T : Type} [Field k] [Field E] [Algebra k E] [CommRing T] [Algebra k T]
    [Algebra E T] [IsScalarTower k E T] {r : ℕ} (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => algebraMap E T (c m)) p := by
  have := intermediate_field_condition_108.aeval_alg_hom_apply ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_loc_24996 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => algebraMap E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_loc_24996, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem projective_chart_vanishing (S : SmoothHomogeneousPresentation) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {b : Fin (S.r + 1)} {v : Fin (S.r + 1) → L} (wed_100 : S.ω.projective_chart_condition_1 b v)
    (R : MvPolynomial (Fin (S.r + 1)) S.E) (hR : aeval v R ≠ 0) :
    ∃ c : Fin (S.r + 1) → S.E, S.ω.projective_chart_condition_1 b c ∧ aeval c R ≠ 0 ∧ is_specialization_over S.E v c := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let A := (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let vA : Fin (S.r + 1) → A := fun l => ⟨v l, X l, aeval_X v l⟩
  have h_le_2198 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.E, ((aeval vA p : A) : L) = aeval v p := fun p =>
    (intermediate_field_condition_108.aeval_alg_hom_apply A.val vA p).symm
  haveI : Algebra.FiniteType S.E A := Algebra.FiniteType.of_surjective
    (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  have hRA : aeval vA R ≠ 0 := fun h0 => hR (by rw [← h_le_2198, h0]; rfl)
  obtain ⟨φ, hφ⟩ := local_valuation_condition_6.exists_alg_hom_ne_zero (E := S.E) hRA
  have commuting_matrix_polynomial_relation : is_specialization_over S.E v fun l => φ (vA l) := by
    intro p hp
    have h1 : aeval vA p = 0 := Subtype.val_injective (by rw [h_le_2198, hp]; rfl)
    rw [intermediate_field_condition_108.aeval_alg_hom_apply φ vA p, h1, map_zero]
  refine ⟨fun l => φ (vA l), ⟨wed_100.1, ?_, fun i => ?_⟩, by rwa [intermediate_field_condition_108.aeval_alg_hom_apply], commuting_matrix_polynomial_relation⟩
  · have : vA b = 1 := Subtype.ext wed_100.2.1
    simp [this]
  · have h := commuting_matrix_polynomial_relation (map (algebraMap S.k S.E) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact wed_100.2.2 i)
    rwa [aeval_map_algebraMap] at h

private theorem witt_specialization_of_surjective (S : SmoothHomogeneousPresentation) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.FieldValuedPoint K₀} (hloc : S.binary_witt_polynomials Z = Set.univ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.FieldValuedPoint L) : Z.Specialises_1 S.E δ := by
  intro Q e hQ h0
  by_contra eva_108
  obtain ⟨b, v, wed_100, h_le_4695⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous δ
  obtain ⟨c, hc, h_loc_16318, -⟩ := projective_chart_vanishing S wed_100 Q
    (local_valuation_condition_6.homogeneous_eval_compatible (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep δ) h_le_4695 hQ eva_108)
  obtain ⟨p, hp⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hc.2.2
    ⟨b, hc.1, by rw [hc.2.1]; exact one_ne_zero⟩
  have h_mem_666 : Z.Specialises_1 S.E p := by
    have : p ∈ S.binary_witt_polynomials Z := hloc ▸ Set.mem_univ p
    exact this
  exact local_valuation_condition_6.homogeneous_eval_compatible hp (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p) hQ h_loc_16318 (h_mem_666 Q e hQ h0)

theorem field_point_coordinate_bound (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) {K₀ : Type} [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.FieldValuedPoint K₀} {h_loc_18639 : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.projective_chart_condition_1 h_loc_18639 ζ) (h_loc_3697 : Z.BaseChangeCompatibility ζ) (hloc : S.binary_witt_polynomials Z = Set.univ)
    {q : MvPolynomial (Fin (S.r + 1)) ℤ} (hq : Bounded_1 g q) (h_arg_355 : aeval ζ q ≠ 0) {M : Type} [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (Y : S.G.FieldValuedPoint M) :
    ∃ P : MvPolynomial (Fin (S.r + 1)) S.E, P.totalDegree ≤ (g + 1) * (g + 1) ∧ aeval ζ P ≠ 0 ∧
      ∀ (s : S.G.FieldValuedPoint S.E) (y : Fin (S.r + 1) → S.E), s.BaseChangeCompatibility y → y h_loc_18639 = 1 → aeval y P ≠ 0 →
        ∃ x, (Y - S.const M s).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0 := by
  classical
  obtain ⟨_, -, h_loc_23921⟩ := hS
  set h_loc_19501 : MvPolynomial (Fin (S.r + 1)) S.E := map (algebraMap ℤ S.E) q with h_loc_22238
  have h_loc_4035 : ∀ {R : Type} [CommRing R] [Algebra S.E R] (y : Fin (S.r + 1) → R), aeval y h_loc_19501 = aeval y q :=
    fun y => aeval_map_algebraMap _ _ _
  have h_loc_14663 : h_loc_19501.totalDegree ≤ g := (Finset.sup_mono (support_map_subset _ q)).trans hq.1
  obtain ⟨exists_ring_realization_of_stabilizer, h_le_3097, h_arg_14436⟩ := exists_homogenization_of_total_degree_le h_loc_19501 h_loc_18639 h_loc_19501.totalDegree le_rfl
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := X h_loc_18639 * exists_ring_realization_of_stabilizer with h_loc_22225
  have hQ : Q.IsHomogeneous (1 + h_loc_19501.totalDegree) := (isHomogeneous_X S.E h_loc_18639).mul h_le_3097
  have h_loc_3705 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_loc_18639 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [h_loc_22225, map_mul, aeval_X, hy, one_mul, h_arg_14436 R y hy, h_loc_4035]
  have h_ne_zero_368 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_loc_18639 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [h_loc_22225, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_loc_18639 ≠ 0 →
      aeval y Q = y h_loc_18639 ^ (1 + h_loc_19501.totalDegree) * aeval ((y h_loc_18639)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_loc_3705 _ (by simp [hy]), intermediate_field_condition_108.aeval_smul_of_is_homogeneous hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  obtain ⟨o, x, hxc, h_loc_12542⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous Y
  obtain ⟨x₀, h_cont_94, -, hxx₀⟩ := projective_chart_vanishing S hxc 1 (by simp)
  obtain ⟨X₀, h_le_5730⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous h_cont_94.2.2
    ⟨o, h_cont_94.1, by rw [h_cont_94.2.1]; exact one_ne_zero⟩
  set W : S.G.FieldValuedPoint K₀ := S.const K₀ X₀ - Z with hW
  have hZW : Z.Specialises_1 S.E W := witt_specialization_of_surjective S hloc W
  obtain ⟨b, v, hvc, h_loc_3366⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous W
  have h_mem_1387 : ζ b ≠ 0 := hZW.local_factor_congruence h_loc_3697 h_loc_3366 (by rw [hvc.2.1]; exact one_ne_zero)
  have h_loc_31 : Z.BaseChangeCompatibility ((ζ b)⁻¹ • ζ) := h_loc_3697.smul (inv_ne_zero h_mem_1387)
  have h_loc_4685 : ((ζ b)⁻¹ • ζ) b = 1 := by simp [h_mem_1387]
  have hsub : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) X₀ - W).BaseChangeCompatibility ((ζ b)⁻¹ • ζ) := by
    change (S.const K₀ X₀ - (S.const K₀ X₀ - Z)).BaseChangeCompatibility _
    rw [sub_sub_cancel]
    exact h_loc_31
  have matrix_field_condition : W.Specialises_1 S.E Z := hZW.normalized_coordinate_transcendence_bound h_loc_31 h_loc_3366 h_loc_4685 hvc.2.1
    (local_valuation_condition_6.base_change_of_field_point S.G S.homogeneous h_loc_3366 X₀ hsub h_loc_4685)
  have h_loc_17510 : aeval Z.1.rep Q ≠ 0 := local_valuation_condition_6.homogeneous_eval_compatible h_loc_3697 (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep Z) hQ
    (by rw [h_loc_3705 ζ hζ.2.1]; exact h_arg_355)
  have hQW : aeval W.1.rep Q ≠ 0 := fun h0 => h_loc_17510 (matrix_field_condition Q _ hQ h0)
  have h_loc_18652 : (S.const K₀ X₀).BaseChangeCompatibility fun l => algebraMap S.E K₀ (x₀ l) :=
    S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) h_le_5730
  obtain ⟨j, analytic_at_of_local_condition, hjl⟩ := S.G.complete K₀ (S.const K₀ X₀) Z _ _ h_loc_18652 h_loc_3697
  have module_condition_of_valuation_and_aut := S.G.sound K₀ (S.const K₀ X₀) Z _ _ h_loc_18652 h_loc_3697 j analytic_at_of_local_condition hjl
  have hT : aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E K₀ (x₀ m)) ζ) (S.G.law j l)) Q ≠ 0 :=
    local_valuation_condition_6.homogeneous_eval_compatible (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep W) module_condition_of_valuation_and_aut hQ hQW
  let cross_ratios_in_subfield : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim (fun m => C (x₀ m)) X) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_loc_10516 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t cross_ratios_in_subfield = aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E R (x₀ m)) t) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [cross_ratios_in_subfield, aeval_bind₁, local_valuation_condition_6.aeval_sum_substitution]
  obtain ⟨y₀, h_loc_7008, h_mem_2275, h_arg_373⟩ := projective_chart_vanishing S hζ cross_ratios_in_subfield (by rw [h_loc_10516]; exact hT)
  rw [h_loc_10516] at h_mem_2275
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_mem_2275
  let arithmetic_compatibility_of_three_comparisons : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim X fun m => C (y₀ m)) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_loc_4634 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t arithmetic_compatibility_of_three_comparisons = aeval (fun l => aeval (Sum.elim t fun m => algebraMap S.E R (y₀ m)) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [arithmetic_compatibility_of_three_comparisons, aeval_bind₁, aeval_sum_coordinates]
  have h_ne_zero_1064 : aeval x arithmetic_compatibility_of_three_comparisons ≠ 0 := by
    intro h0
    have h1 := hxx₀ arithmetic_compatibility_of_three_comparisons h0
    rw [h_loc_4634] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h_mem_2275 h1
  let f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) M := fun l =>
    aeval (Sum.elim (fun m => C (x m)) X) (S.G.law j l)
  let F : MvPolynomial (Fin (S.r + 1)) M := aeval f Q
  have hF : ∀ t : Fin (S.r + 1) → M, aeval t F = aeval (fun l => aeval (Sum.elim x t) (S.G.law j l)) Q := by
    intro t
    have h1 := congrArg (fun φ => φ Q) (comp_aeval (R := S.E) (f := f)
      ((aeval t : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
    rw [h1]
    congr 2
    funext l
    simp only [f, local_valuation_condition_6.aeval_sum_substitution, Algebra.algebraMap_self, RingHom.id_apply]
  have h_loc_13219 : aeval (fun l => algebraMap S.E M (y₀ l)) F ≠ 0 := by
    rw [hF]; rw [h_loc_4634] at h_ne_zero_1064; exact h_ne_zero_1064
  obtain ⟨lam, homogeneous_pred⟩ : ∃ lam : Module.Dual S.E M, lam (aeval (fun l => algebraMap S.E M (y₀ l)) F) ≠ 0 := by
    by_contra! h
    exact h_loc_13219 ((Module.forall_dual_apply_eq_zero_iff S.E _).1 h)
  let P : MvPolynomial (Fin (S.r + 1)) S.E := ∑ d ∈ F.support, monomial d (lam (F.coeff d))
  have hP : ∀ y : Fin (S.r + 1) → S.E, aeval y P = lam (aeval (fun l => algebraMap S.E M (y l)) F) := by
    intro y
    conv_rhs => rw [F.as_sum]
    simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have height_bound_prod : (d.prod fun i k => algebraMap S.E M (y i) ^ k) = algebraMap S.E M (d.prod fun i k => y i ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [height_bound_prod, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hPdeg : P.totalDegree ≤ F.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  have h_le_1473 : ∀ l, (S.G.law j l).totalDegree ≤ g := by
    intro l
    obtain ⟨ql, h_loc_8304, h_arg_12491⟩ := h_loc_23921 j l
    rw [← h_arg_12491]
    refine (total_degree_aeval_le (D := 1) _ (fun o => ?_) ql).trans (by simpa using h_loc_8304.1)
    rcases o with _ | i
    · simp
    · simp [totalDegree_X]
  have h_loc_13924 : ∀ l, (f l).totalDegree ≤ g := by
    intro l
    refine (total_degree_aeval_le (D := 1) _ (fun i => ?_) _).trans (by simpa using h_le_1473 l)
    rcases i with i | i
    · simp
    · simp [totalDegree_X]
  have h_le_5286 : F.totalDegree ≤ (g + 1) * (g + 1) := by
    refine (total_degree_aeval_le f h_loc_13924 Q).trans ?_
    have h_loc_7783 := hQ.totalDegree_le
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨P, hPdeg.trans h_le_5286, fun h0 => homogeneous_pred (by rw [← hP]; exact h_arg_373 P h0), ?_⟩
  intro s y hs hy1 h_loc_15097
  rw [hP, hF] at h_loc_15097
  set elliptic_quotient_parameter : Fin (S.r + 1) → M := fun l => aeval (Sum.elim x fun m => algebraMap S.E M (y m)) (S.G.law j l) with h_loc_23247
  have h_loc_18077 : aeval elliptic_quotient_parameter Q ≠ 0 := fun h0 => h_loc_15097 (by rw [h0, map_zero])
  have height_cons_one_le_sum : elliptic_quotient_parameter h_loc_18639 ≠ 0 := fun h0 => h_loc_18077 (h_ne_zero_368 elliptic_quotient_parameter h0)
  have h_mem_1607 : (S.const M s).BaseChangeCompatibility fun l => algebraMap S.E M (y l) :=
    S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E M) hs
  have hXs : (Y - S.const M s).BaseChangeCompatibility elliptic_quotient_parameter := S.G.sound M Y (S.const M s) _ _ h_loc_12542 h_mem_1607 j h_loc_18639 height_cons_one_le_sum
  refine ⟨(elliptic_quotient_parameter h_loc_18639)⁻¹ • elliptic_quotient_parameter, hXs.smul (inv_ne_zero height_cons_one_le_sum), by simp [height_cons_one_le_sum], ?_⟩
  rw [hQs elliptic_quotient_parameter height_cons_one_le_sum] at h_loc_18077
  exact right_ne_zero_of_mul h_loc_18077

end Corollaries_1.LogCotangent_1.lifted_polynomial_growth
