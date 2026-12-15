module
public import P.ArithmeticAction_M10593
public import P.ExistsRangeHom_M05425

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation.IntermediateNumberFields
open NumberField MvPolynomial HomogeneousCoefficientSystem
variable (S : SmoothHomogeneousPresentation) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem specialize_option_relation {A B : Type} [CommRing A] [Algebra S.E A] [CommRing B] [Algebra S.k B] [Algebra S.E B]
    [IsScalarTower S.k S.E B] (f : A →ₐ[S.E] B) (z w : Fin (S.r + 1) → A) (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    f (aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) p)) =
      aeval (Sum.elim (fun l => f (z l)) fun l => f (w l)) p := by
  have e : (fun s => f (Sum.elim z w s)) = Sum.elim (fun l => f (z l)) fun l => f (w l) := by
    funext s
    cases s <;> rfl
  rw [← intermediate_field_condition_108.aeval_alg_hom_apply, aeval_map_algebraMap, e]

theorem exists_joint_measure_of_steps {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.FieldValuedPoint K × S.G.FieldValuedPoint L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.BaseChangeCompatibility (fun l => i (z l)) ∧ p.BaseChangeCompatibility fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  let s : Set (S.G.FieldValuedPoint K × S.G.FieldValuedPoint L) :=
    {x | ∃ z : Fin (S.r + 1) → A, x.1.BaseChangeCompatibility (fun l => i (z l)) ∧ x.2.BaseChangeCompatibility fun l => φ (z l)}
  have hc : ∀ c, (S.const K c, S.const L c) ∈ s := by
    intro c
    refine ⟨fun l => algebraMap S.E A (c.1.rep l), ?_, ?_⟩
    · have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (FieldValuedPoint.base_change_compatible_rep c)
      simpa [SmoothHomogeneousPresentation.const, AlgHom.commutes] using this
    · have := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (FieldValuedPoint.base_change_compatible_rep c)
      simpa [SmoothHomogeneousPresentation.const, AlgHom.commutes] using this
  have hsub : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ s := by
    rintro ⟨P, p⟩ ⟨z, hPz, hpz⟩ ⟨Q, q⟩ ⟨w, h_mem_1677, hqw⟩
    obtain ⟨j, l, hjl⟩ := S.G.complete L p q _ _ hpz hqw
    let v : Fin (S.r + 1) → A := fun m => aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) (S.G.law j m))
    have eva_108 : aeval (Sum.elim (fun l => i (z l)) fun l => i (w l)) (S.G.law j l) ≠ 0 := by
      rw [← specialize_option_relation]
      intro h0
      apply hjl
      rw [← specialize_option_relation, hi (h0.trans (map_zero i).symm), map_zero]
    refine ⟨v, ?_, ?_⟩
    · have := S.G.sound K P Q _ _ hPz h_mem_1677 j l eva_108
      simp only [← specialize_option_relation] at this
      exact this
    · have := S.G.sound L p q _ _ hpz hqw j l hjl
      simp only [← specialize_option_relation] at this
      exact this
  refine ⟨AddSubgroup.ofSub s ⟨_, hc 0⟩ fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub x hx y hy,
    fun P p => Iff.rfl, hc⟩

private theorem exists_specialization_subgroup {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : P.Specialises_1 S.E p) :
    ∃ J : AddSubgroup (S.G.FieldValuedPoint K × S.G.FieldValuedPoint L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises_1 S.E q := by
  obtain ⟨b, ξ, x, h_loc_17812, hpx, -, -, hs⟩ := h.exists_siegel_combination_matrix S.homogeneous
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, blo_104, hc⟩ := exists_joint_measure_of_steps S A.val Subtype.val_injective φ
  refine ⟨J, (blo_104 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_loc_17812, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (blo_104 Q q).1 hQ
    exact FieldValuedPoint.point_specialization_of_base_change A.val Subtype.val_injective φ z h1 h2

theorem specializes_zsmul {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : P.Specialises_1 S.E p) (n : ℤ) :
    (n • P).Specialises_1 S.E (n • p) := by
  obtain ⟨J, hP, -, blo_104⟩ := exists_specialization_subgroup S h
  exact blo_104 _ _ (J.zsmul_mem hP n)

theorem specialises_add_const {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : P.Specialises_1 S.E p) (c : S.G.FieldValuedPoint S.E) :
    (P + S.const K c).Specialises_1 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, blo_104⟩ := exists_specialization_subgroup S h
  exact blo_104 _ _ (J.add_mem hP (hc c))

private theorem homogeneous_eval_of_compatible_points {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.FieldValuedPoint M}
    {x y : Fin (S.r + 1) → M} (hx : P.BaseChangeCompatibility x) (hy : P.BaseChangeCompatibility y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_nonzero_smul_of_common_image hy
  rw [intermediate_field_condition_108.aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem point_condition_iff_specialises (P : S.G.FieldValuedPoint K) (δ : S.G.FieldValuedPoint L) :
    S.point_specialization_condition (S.binary_witt_polynomials P) δ ↔ P.Specialises_1 S.E δ := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨fun h q e hq h0 => h q e hq fun p hp => hp q e hq h0, fun h_le_7579 q e hq h_mem_816 => h_le_7579 q e hq ?_⟩
  obtain ⟨o, ξ, ho, hξ⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  rw [homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep P) hξ hq]
  let I := RingHom.ker (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K)
  have hmem : q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    intro x hx
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [I, ho.2.1])
      simpa [sub_eq_zero] using this
    have hρ : ∀ i, aeval x (S.ρ i) = 0 := fun i => by
      have := hx (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i))
        (by simp only [I, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_map_algebraMap]; exact ho.2.2 i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous hρ ⟨o, ho.1, by rw [hxo]; exact one_ne_zero⟩
    have hPp : P.Specialises_1 S.E p :=
      (FieldValuedPoint.specialises_iff_vanishing hξ hp ho.2.1 hxo).2 fun q' hq' => hx q' hq'
    exact (homogeneous_eval_of_compatible_points S (FieldValuedPoint.base_change_compatible_rep p) hp hq).1 (h_mem_816 p hPp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have : (aeval ξ q) ^ n = 0 := by
    rw [← map_pow]
    exact hn
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem exists_field_of_definition (P : S.G.FieldValuedPoint K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.FieldValuedPoint K₀),
    S.projective_polynomial_condition P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  obtain ⟨o, ξ, ho, hP⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  let K₀ := IntermediateField.adjoin S.E (Set.range ξ)
  let h_loc_13854 : Fin (S.r + 1) → K₀ := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_loc_21922 : S.ω.projective_chart_condition_1 o h_loc_13854 := by
    refine ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.val_injective ?_⟩
    have := intermediate_field_condition_108.aeval_alg_hom_apply (K₀.val.restrictScalars S.k) h_loc_13854 (S.ρ i)
    exact this.symm.trans (ho.2.2 i)
  obtain ⟨P₀, hP₀⟩ := FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous h_loc_21922.2.2 ⟨o, ho.1, by rw [h_loc_21922.2.1]; exact one_ne_zero⟩
  refine ⟨K₀, P₀, ⟨o, h_loc_13854, h_loc_21922, hP₀, ?_⟩, FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ hP₀) hP⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders {P : S.G.FieldValuedPoint K} (h : S.projective_polynomial_condition P) {ξ : Fin (S.r + 1) → K} (hξ : P.BaseChangeCompatibility ξ) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  obtain ⟨o, η, ho, hη, htop⟩ := h
  obtain ⟨u, hu, h_mem_151⟩ := hξ.exists_nonzero_smul_of_common_image hη
  have hu' : u = (ξ o)⁻¹ := by
    have := congrFun h_mem_151 o
    simp only [ho.2.1, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  rw [h_mem_151, Pi.smul_apply, smul_eq_mul, hu']
  exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩))
    (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)

theorem witt_polynomials_map_invariant (f : K →ₐ[S.E] L) (P : S.G.FieldValuedPoint K) :
    S.binary_witt_polynomials (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.binary_witt_polynomials P := by
  have h1 : P.Specialises_1 S.E (S.G.map S.homogeneous (f.restrictScalars S.k) P) :=
    FieldValuedPoint.point_specialization_of_base_change (AlgHom.id S.E K) Function.injective_id f P.1.rep (FieldValuedPoint.base_change_compatible_rep P)
      (S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep P))
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) P).Specialises_1 S.E P :=
    FieldValuedPoint.point_specialization_of_base_change f f.toRingHom.injective (AlgHom.id S.E K) P.1.rep
      (S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep P)) (FieldValuedPoint.base_change_compatible_rep P)
  ext p
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

theorem projective_polynomial_condition.homogeneous_point_map_ext {P : S.G.FieldValuedPoint K} (h : S.projective_polynomial_condition P) {f g : K →ₐ[S.E] L}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have h1 := S.G.base_change_compatibility_map S.homogeneous (f.restrictScalars S.k) hξ
  have h2 := S.G.base_change_compatibility_map S.homogeneous (g.restrictScalars S.k) hξ
  rw [hfg] at h1
  obtain ⟨u, -, he⟩ := h1.exists_nonzero_smul_of_common_image h2
  have hu : u = 1 := by
    have := congrFun he o
    simp only [ho.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  have h_loc_17715 : ∀ l, f (ξ l) = g (ξ l) := fun l => by
    have := congrFun he l
    simp only [hu, one_smul] at this
    exact this.symm
  have hle : Algebra.adjoin S.E (Set.range ξ) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact h_loc_17715 l
  ext z
  have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [map_div₀, map_div₀, (hle ha : f a = g a), (hle hb : f b = g b)]

theorem projective_polynomial_condition.exists_algebra_hom_on_generated_subalgebra {P : S.G.FieldValuedPoint K} (h : S.projective_polynomial_condition P) {Q : S.G.FieldValuedPoint L} (hPQ : P.Specialises_1 S.E Q)
    (hQP : Q.Specialises_1 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have hy0 : Q.1.rep o ≠ 0 := hQP.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep Q) hξ (by rw [ho.2.1]; exact one_ne_zero)
  let y := (Q.1.rep o)⁻¹ • Q.1.rep
  have h_ne_zero_775 : Q.BaseChangeCompatibility y := (FieldValuedPoint.base_change_compatible_rep Q).smul (inv_ne_zero hy0)
  have hyo : y o = 1 := by simp [y, hy0]
  have h1 := (FieldValuedPoint.specialises_iff_vanishing hξ h_ne_zero_775 ho.2.1 hyo).1 hPQ
  have h2 := (FieldValuedPoint.specialises_iff_vanishing h_ne_zero_775 hξ hyo ho.2.1).1 hQP
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) ξ y h1
  let T := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  let gen : Fin (S.r + 1) → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have uniform_intermediate_valuation_condition_1 : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (intermediate_field_condition_108.aeval_alg_hom_apply T.val gen q))
    rw [uniform_intermediate_valuation_condition_1, ← intermediate_field_condition_108.aeval_alg_hom_apply] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [uniform_intermediate_valuation_condition_1]
    exact Subtype.ext ((intermediate_field_condition_108.aeval_alg_hom_apply T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.liftAlgHom (K := K) hinj, FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ hξ) ?_⟩
  convert h_ne_zero_775 using 1
  funext l
  exact (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)

end Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation.IntermediateNumberFields
