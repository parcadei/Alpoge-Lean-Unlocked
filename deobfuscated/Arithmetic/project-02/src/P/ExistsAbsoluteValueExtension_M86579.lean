module
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.generating_point_extension_condition
open MvPolynomial Module

private theorem aeval_comp_alg_hom_1 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem linear_independent_of_identity_minor {F : Type} [Field F] {m g : ℕ} {e : Fin m → Fin g → F}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent F e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s'
  have := congrFun hc (σ s')
  simpa [Finset.sum_apply, h] using this

variable (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  {K₀ : Type} [Field K₀] [Algebra S.k K₀]

private theorem exists_absolute_value_extension (ι : K₀ →ₐ[S.k] K) (D : Derivation S.k K₀ K₀) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (ι t) = ι (D t) := by
  letI : Algebra K₀ K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower S.k K₀ K := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  obtain ⟨D₁, h_le_6526⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := S.k) (C := K₀) (K := K) D
  obtain ⟨D', hD'⟩ := IntegralExtensions_2.specialization_comparison (E := S.k) (C := S.E) D₁ fun x =>
    IntegralExtensions_2.derivation_zero_of_algebraic_3 D₁ (Algebra.IsAlgebraic.isAlgebraic x).algebraMap
  exact ⟨D', fun t => (hD' _).trans (h_le_6526 t)⟩

private theorem derivation_zero_of_forms_vanish {L : Type} [Field L] [Algebra S.k L] {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L}
    (hx : S.ω.projective_chart_condition_1 o x) (hadj : IntermediateField.adjoin S.k (Set.range x) = ⊤) (D : Derivation S.k L L)
    (h : ∀ a, S.ω.value_1 a o x D = 0) : D = 0 := by
  have hl := S.spanning L o x hx D h
  ext t
  rw [Derivation.zero_apply]
  have ht : t ∈ IntermediateField.adjoin S.k (Set.range x) := hadj ▸ IntermediateField.mem_top
  exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := Set.range x) (by rintro _ ⟨l, rfl⟩; exact hl l)
    (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.k (Set.range x)))

private theorem derivation_coordinate_eq_sum_1 {P : S.G.FieldValuedPoint K} (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.projective_chart_condition_1 o ξ) (h_loc_17812 : P.BaseChangeCompatibility fun l => ι (ξ l)) (D : Derivation S.E K K)
    (a : Fin S.ω.g) : S.point_derivation_coordinate D P a = ∑ l, ι (aeval ξ (S.ω.c a o l)) * D (ι (ξ l)) := by
  have h_loc_13027 : S.ω.projective_chart_condition_1 o fun l => ι (ξ l) :=
    ⟨hξ.1, show ι (ξ o) = 1 by rw [hξ.2.1, map_one], fun i => by rw [aeval_comp_alg_hom_1, hξ.2.2 i, map_zero]⟩
  change S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D.restrictScalars S.k) P = _
  rw [HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a _ h_loc_17812 h_loc_13027]
  simp only [HomogeneousCoefficientSystem.value_1, aeval_comp_alg_hom_1, Derivation.coe_restrictScalars]

private theorem derivation_extension_compatibility {P : S.G.FieldValuedPoint K} (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.projective_chart_condition_1 o ξ) (h_loc_17812 : P.BaseChangeCompatibility fun l => ι (ξ l)) (D : Derivation S.k K₀ K₀)
    (D' : Derivation S.E K K) (hD' : ∀ t, D' (ι t) = ι (D t)) :
    S.point_derivation_coordinate D' P = fun a => ι (S.ω.value_1 a o ξ D) := by
  funext a
  rw [derivation_coordinate_eq_sum_1 S ι hξ h_loc_17812 D' a]
  simp only [HomogeneousCoefficientSystem.value_1, map_sum, map_mul, hD']

private theorem point_derivation_of_generating_coordinates_1 {P : S.G.FieldValuedPoint K} (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.projective_chart_condition_1 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (h_loc_17812 : P.BaseChangeCompatibility fun l => ι (ξ l)) (D : Derivation S.E K K) :
    S.point_derivation_coordinate D P ∈ Submodule.span K (Set.range fun (D₀ : Derivation S.k K₀ K₀) a => ι (S.ω.value_1 a o ξ D₀)) := by
  classical
  letI : Algebra K₀ K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower S.k K₀ K := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  obtain ⟨n, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (E := S.k) (C := K₀) (K := K₀) hadj
  obtain ⟨b₀, hb₀⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := K₀) hy
  have hsum : ∀ (f : Fin n → Derivation S.k K₀ K) (t : K₀), (∑ i, f i) t = ∑ i, f i t := fun f t => by
    change ((∑ i, f i : Derivation S.k K₀ K) : K₀ →ₗ[S.k] K) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have h_loc_22623 : ∀ t : K₀, D (ι t) = ∑ i, D (ι (y i)) * ι (b₀ i t) := by
    intro t
    let δ : Derivation S.k K₀ K := (D.restrictScalars S.k).compAlgebraMap K₀ -
      ∑ i, D (ι (y i)) • (Algebra.linearMap K₀ K).compDer (b₀ i)
    have hδ : ∀ t, δ t = D (ι t) - ∑ i, D (ι (y i)) * ι (b₀ i t) := fun t => by
      simp only [δ, Derivation.sub_apply, hsum, Derivation.smul_apply, smul_eq_mul]
      rfl
    have h0 : δ t = 0 := IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin δ (S := Set.range y) (by
        rintro _ ⟨j, rfl⟩
        rw [hδ, sub_eq_zero]
        simp only [hb₀, apply_ite ι, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]) (hy.isAlgebraic_field.isAlgebraic t)
    rw [hδ, sub_eq_zero] at h0
    exact h0
  have nonvanishing_on_closed_ball_of_frequently : ∀ l, D (ι (ξ l)) = ∑ i, D (ι (y i)) * ι (b₀ i (ξ l)) := fun l => h_loc_22623 (ξ l)
  have wed_100 : S.point_derivation_coordinate D P = ∑ i, D (ι (y i)) • fun a => ι (S.ω.value_1 a o ξ (b₀ i)) := by
    funext a
    rw [derivation_coordinate_eq_sum_1 S ι hξ h_loc_17812 D a]
    simp only [nonvanishing_on_closed_ball_of_frequently, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HomogeneousCoefficientSystem.value_1, map_sum, map_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [wed_100]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b₀ i, rfl⟩)

private theorem point_coordinates_of_generating_chart {P : S.G.FieldValuedPoint K} (hA : S.ThetaRelationEmbedding P P) (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → K₀} (hξ : S.ω.projective_chart_condition_1 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (h_loc_17812 : P.BaseChangeCompatibility fun l => ι (ξ l)) {m : ℕ} (u : Fin m → Fin S.ω.g → K₀) (σ : Fin m → Fin S.ω.g)
    (h_loc_19121 : ∀ s s', u s (σ s') = if s = s' then 1 else 0)
    (hu : ∀ s, ∃ D₀ : Derivation S.k K₀ K₀, (fun a => S.ω.value_1 a o ξ D₀) = u s)
    (hrep : ∀ D₀ : Derivation S.k K₀ K₀,
      (fun a => S.ω.value_1 a o ξ D₀) = ∑ s, S.ω.value_1 (σ s) o ξ D₀ • u s) :
    ∀ s a, ι (u s a) ∈ Set.range (algebraMap S.E K) := by
  classical
  obtain ⟨m', p', e', lam, -, hN, homogeneous_pred⟩ := S.exists_span_description_at_point P
  let w : Fin m → Fin S.ω.g → K := fun s a => ι (u s a)
  have hlo_148 : ∀ s s', w s (σ s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [w, h_loc_19121, apply_ite ι, map_one, map_zero]
  have h_loc_21805 : ∀ D : Derivation S.E K K,
      S.point_derivation_coordinate D P ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e' j a)) := by
    intro D
    refine (homogeneous_pred K _).1 fun i => hA (lam i) (fun v wed_100 => ?_) D
    have h1 := (homogeneous_pred S.E v).2 (by simpa using (hN v).1 wed_100)
    simpa [smul_eq_mul] using h1 i
  have h_loc_20329 : ∀ D : Derivation S.E K K, S.point_derivation_coordinate D P ∈ Submodule.span K (Set.range w) := by
    intro D
    refine Submodule.span_le.2 ?_ (point_derivation_of_generating_coordinates_1 S ι hξ hadj h_loc_17812 D)
    rintro _ ⟨D₀, rfl⟩
    have h2 : (fun a => ι (S.ω.value_1 a o ξ D₀)) = ∑ s, ι (S.ω.value_1 (σ s) o ξ D₀) • w s := by
      funext a
      have := congrFun (hrep D₀) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, map_sum]
      simp only [map_mul, w]
    show (fun a => ι (S.ω.value_1 a o ξ D₀)) ∈ Submodule.span K (Set.range w)
    rw [h2]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let Φ : (Fin S.ω.g → K) →ₗ[K] (Fin S.ω.g → K) :=
    LinearMap.id - ∑ s, (LinearMap.proj (R := K) (φ := fun _ : Fin S.ω.g => K) (σ s)).smulRight (w s)
  have hΦ : ∀ x, Φ x = x - ∑ s, x (σ s) • w s := fun x => by
    simp [Φ, LinearMap.sub_apply, LinearMap.sum_apply]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x ∈ Submodule.span K (Set.range w), x = ∑ s, x (σ s) • w s := by
    intro x hx
    have hle : Submodule.span K (Set.range w) ≤ LinearMap.ker Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ, sub_eq_zero]
      funext a
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, hlo_148, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := hle hx
    rwa [LinearMap.mem_ker, hΦ, sub_eq_zero] at this
  have hme_100 : ∀ s, ∃ x : Fin S.ω.g → S.E, x ∈ Submodule.span S.E (Set.range e') ∧
      ∀ s', x (σ s') = if s = s' then 1 else 0 := by
    intro s
    let R' := Submodule.span S.E (Set.range fun j (s' : Fin m) => e' j (σ s'))
    have hδ : (fun s' : Fin m => if s = s' then (1 : S.E) else 0) ∈ R' := by
      by_contra hno
      obtain ⟨f, hf, hfR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
      have eq_zero_of_rat_mul_integral : ∀ j, f (fun s' => e' j (σ s')) = 0 := fun j => by
        have : f (fun s' => e' j (σ s')) ∈ R'.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
        rw [hfR] at this
        exact (Submodule.mem_bot _).1 this
      obtain ⟨D₀, h_loc_8654⟩ := hu s
      obtain ⟨D', hD'⟩ := exists_absolute_value_extension S ι D₀
      have hws : w s ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e' j a)) := by
        have h1 := h_loc_21805 D'
        rw [derivation_extension_compatibility S ι hξ h_loc_17812 D₀ D' hD'] at h1
        have hwe : w s = fun a => ι (S.ω.value_1 a o ξ D₀) :=
          funext fun a => by simp only [w, ← congrFun h_loc_8654 a]
        rw [hwe]
        exact h1
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hws
      have h_loc_19991 : ∀ t, (if s = t then (1 : K) else 0) = ∑ j, c j * algebraMap S.E K (e' j (σ t)) := by
        intro t
        have := congrFun hc (σ t)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this, hlo_148]
      have key : algebraMap S.E K (f fun s' => if s = s' then 1 else 0) = 0 := by
        rw [LinearMap.pi_apply_eq_sum_univ f, map_sum]
        calc ∑ t, algebraMap S.E K ((if s = t then (1 : S.E) else 0) • f fun j => if t = j then 1 else 0)
            = ∑ t, (∑ j, c j * algebraMap S.E K (e' j (σ t))) *
                algebraMap S.E K (f fun j => if t = j then 1 else 0) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← h_loc_19991, smul_eq_mul, map_mul, apply_ite (algebraMap S.E K), map_one, map_zero]
          _ = ∑ j, c j * algebraMap S.E K (∑ t, e' j (σ t) * f fun j => if t = j then 1 else 0) := by
              simp only [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
          _ = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have h3 := eq_zero_of_rat_mul_integral j
              rw [LinearMap.pi_apply_eq_sum_univ f] at h3
              simp only [smul_eq_mul] at h3
              rw [h3, map_zero, mul_zero]
      exact hf ((map_eq_zero_iff _ (algebraMap S.E K).injective).1 key)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.E).1 hδ
    refine ⟨∑ j, c j • e' j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      fun s' => ?_⟩
    have := congrFun hc s'
    simpa [Finset.sum_apply] using this
  intro s a
  obtain ⟨x, h_loc_6434, h_loc_17434⟩ := hme_100 s
  obtain ⟨D, hD⟩ := (hN x).2 h_loc_6434
  have hxw : (fun a => algebraMap S.E K (x a)) ∈ Submodule.span K (Set.range w) := hD ▸ h_loc_20329 D
  have hd : w s - (fun a => algebraMap S.E K (x a)) ∈ Submodule.span K (Set.range w) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨s, rfl⟩) hxw
  have h0 := parabolic_lie_automorphism_exp_of_nilpotent_ad _ hd
  have hz : ∀ t, (w s - fun a => algebraMap S.E K (x a)) (σ t) = 0 := fun t => by
    simp only [Pi.sub_apply, hlo_148, h_loc_17434, apply_ite (algebraMap S.E K), map_one, map_zero, sub_self]
  simp only [hz, zero_smul, Finset.sum_const_zero] at h0
  exact ⟨x a, (congrFun (sub_eq_zero.1 h0) a).symm⟩

theorem base_change_of_generators {P : S.G.FieldValuedPoint K} (hA : S.ThetaRelationEmbedding P P)
    (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K₀}
    (hξ : S.ω.projective_chart_condition_1 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (h_loc_17812 : P.BaseChangeCompatibility fun l => ι (ξ l)) (halg : ∀ c : K₀, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K₀)) :
    ∃ (n : ℕ) (D : Basis (Fin n) K₀ (Derivation S.k K₀ K₀)) (e : Fin n → Fin S.ω.g → S.k),
      LinearIndependent S.k e ∧ (∀ i a, S.ω.value_1 a o ξ (D i) = algebraMap S.k K₀ (e i a)) ∧
      ∀ i, ∃ D' : Derivation S.E K K, ∀ t, D' (ι t) = ι (D i t) := by
  classical
  let val : Derivation S.k K₀ K₀ →ₗ[K₀] (Fin S.ω.g → K₀) :=
    { toFun := fun D a => S.ω.value_1 a o ξ D
      map_add' := fun D D' => by
        funext a
        simp [HomogeneousCoefficientSystem.value_1, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext a
        simp [HomogeneousCoefficientSystem.value_1, Finset.mul_sum, mul_left_comm] }
  obtain ⟨m, u, σ, huV, h_loc_19121, hrep⟩ := IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range val)
  choose D₀ h_loc_8654 using fun s => LinearMap.mem_range.1 (huV s)
  have hinj : ∀ D, val D = 0 → D = 0 := fun D h => derivation_zero_of_forms_vanish S hξ hadj D fun a => congrFun h a
  have hli : LinearIndependent K₀ D₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s'
    have := congrFun (congrArg val hc) (σ s')
    simpa [map_sum, h_loc_8654, Finset.sum_apply, h_loc_19121] using this
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K₀ (Set.range D₀) := by
    intro D _
    have h := hrep (val D) (LinearMap.mem_range_self val D)
    have hD : D = ∑ s, val D (σ s) • D₀ s := by
      refine sub_eq_zero.1 (hinj _ ?_)
      rw [map_sub, map_sum]
      simp only [map_smul, h_loc_8654]
      rw [← h, sub_self]
    rw [hD]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hE := point_coordinates_of_generating_chart S hA ι hξ hadj h_loc_17812 u σ h_loc_19121 (fun s => ⟨D₀ s, h_loc_8654 s⟩)
    (fun D => hrep (val D) (LinearMap.mem_range_self val D))
  have hk : ∀ s a, u s a ∈ Set.range (algebraMap S.k K₀) := by
    intro s a
    obtain ⟨x, hx⟩ := hE s a
    refine halg _ ((isAlgebraic_algHom_iff ι ι.toRingHom.injective).1 ?_)
    rw [← hx]
    exact (Algebra.IsAlgebraic.isAlgebraic x).algebraMap
  choose e he using hk
  refine ⟨m, Basis.mk hli commuting_matrix_polynomial_relation, e, linear_independent_of_identity_minor (σ := σ) fun s s' => ?_, fun i a => ?_, fun i => ?_⟩
  · apply (algebraMap S.k K₀).injective
    rw [he, h_loc_19121, apply_ite (algebraMap S.k K₀), map_one, map_zero]
  · rw [Basis.mk_apply, he]
    exact congrFun (h_loc_8654 i) a
  · rw [Basis.mk_apply]
    exact exists_absolute_value_extension S ι (D₀ i)

end Corollaries_1.LogCotangent_1.generating_point_extension_condition
