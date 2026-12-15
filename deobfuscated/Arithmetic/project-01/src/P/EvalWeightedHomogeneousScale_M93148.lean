import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.ExistsChartForParameterFiber_M57298
import P.DisjointAverageNormDistBounds_M69450

namespace is_dependent_over_set

open CategoryTheory AlgebraicGeometry Limits MvPolynomial int_106 PairedCoreHypotheses
variable {K F : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {ι κ : Type} [Finite ι] [Finite κ]
namespace WeightedHomogeneousEvaluation

theorem eval_weighted_homogeneous_scale {R S J σ : Type} [CommRing R] [CommRing S] (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def embedding_evaluation_linear (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem eval_eq_quadratic_remainder (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) : ev P V s = embedding_evaluation_linear h s := dif_pos h

theorem eval_pull (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  rw [ev, ev, dif_pos h, dif_pos (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx => k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem eval_spec_map_1 {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (specMap_1 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ specMap_1 e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem basic_open_iff_eval_ne_zero {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T} (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ ev P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem exists_section_polynomial_eval {L : Type} [Field L] {X : Over (Spec (.of L))} (c : SmoothCoordinateFrame X ι)
    (t : T ⟶ Spec (.of Alg_100)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) Alg_100) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : Alg_100 →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = specMap_1 e → ⊤ ≤ P ⁻¹ᵁ V → ev P V s =
        eval₂ e (fun s => ev (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : Alg_100 →+* Γ(T, V) := ((Scheme.ΓSpecIso (.of Alg_100)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [eval_eq_quadratic_remainder h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => (eval_eq_quadratic_remainder h _).symm.trans ((eval_pull h t le_top _).trans ?_)
    rw [hP]
    exact eval_spec_map_1 e a
  · exact funext fun s => (eval_eq_quadratic_remainder h _).symm.trans (eval_pull h _ _ _)

theorem residue_condition_sections (t : T ⟶ Spec (.of Alg_100)) [LocallyOfFiniteType t] :
    residue_polynomial_condition {P : Spec (.of Alg_100) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ := homogeneous_mem_span_of_degree_gt (RingHom.id Alg_100) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (maximal_valuation_difference.spec_map_id Alg_100), k⟩

theorem integral_frame_root_estimate (t : T ⟶ Spec (.of Alg_100)) [LocallyOfFiniteType t] [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of Alg_100) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → ev P V s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ := residue_condition_sections t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (basic_open_iff_eval_ne_zero k' s).1 k (h P h1 k')

end WeightedHomogeneousEvaluation

open WeightedHomogeneousEvaluation maximal_valuation_difference

open scoped CategoryTheory.MonObj in
theorem WeightedHomogeneousEvaluation.weighted_homogeneous_chart_condition {I : Type} [Finite I] (c : SmoothCoordinateFrame A.X I) {x : TranslatedThresholdFamily A → I → Alg_100} (hx : ∀ P, c.EtaleSolution P.derivation_compatibility_of_realizations (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) Alg_100} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : Alg_100 →+* R) (P Q : WittCoordinateLift A (e.comp (algebraMap K Alg_100))) {y : Fin 3 → I → R}
    (hy : ∀ j, c.EtaleSolution (![P, Q, P + Q] j).derivation_compatibility_of_realizations (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : disjoint_average_norm_dist_bounds A ⟶ Spec (.of Alg_100) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of Alg_100) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (disjoint_average_norm_dist_bounds A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : Alg_100 →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K Alg_100) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = specMap_1 e) {P Q : WittCoordinateLift A i}, exists_level_compatible_map t ha s hs ≫ a = P.hom →
      exists_level_compatible_map t ha s hs ≫ b = Q.hom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).derivation_compatibility_of_realizations := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (exists_level_compatible_map t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j derivation_coordinate_eq_sum deriv_eq_sub_base_value tensor_valuation_bound using hy
  obtain ⟨z, hz⟩ := exists_section_polynomial_eval (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := integral_frame_root_estimate t fun s hs hV => by
    have hs' : s ≫ t = specMap_1 (RingHom.id Alg_100) := hs.trans (spec_map_id Alg_100).symm
    have k := hf (id_comp_algebra_map K) s hs' (P := witt_lift_of_scheme_point _) (Q := witt_lift_of_scheme_point _) rfl rfl
    generalize witt_lift_of_scheme_point (exists_level_compatible_map t (id_comp_algebra_map K) s hs' ≫ a) = P' at k
    generalize witt_lift_of_scheme_point (exists_level_compatible_map t (id_comp_algebra_map K) s hs' ≫ b) = Q' at k
    have m := fun i => SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := eval_weighted_homogeneous_scale (RingHom.id Alg_100) hp (fun i => x (![P', Q', P' + Q'] i) (j i))
      fun s' => ev (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (valuation_bound_of_derivation_stability e rfl P) (valuation_bound_of_derivation_stability e rfl Q)
    ((lift_comp_pullback_snd _ _ _).trans (lift_comp_pullback_snd _ _ _).symm)
  have hs : s ≫ t = specMap_1 e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_comp_pullback_snd _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback_lift_fst _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (pullback_lift_fst _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ derivation_coordinate_eq_sum i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, eval_eq_quadratic_remainder hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => tensor_valuation_bound s.1 s.2,
    eval_weighted_homogeneous_scale e hp fun i => y i (j i), ← v, mul_zero]

theorem weighted_relation_of_smooth_frame (c : SmoothCoordinateFrame A.X ι) {x : TranslatedThresholdFamily A → ι → Alg_100} (hx : ∀ P, c.EtaleSolution P.derivation_compatibility_of_realizations (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) Alg_100} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : Alg_100 →+* R) (P Q : WittCoordinateLift A (e.comp (algebraMap K Alg_100))) {y : Fin 3 → ι → R}
    (hy : ∀ j, c.EtaleSolution (![P, Q, P + Q] j).derivation_compatibility_of_realizations (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 :=
  weighted_homogeneous_chart_condition c hx hp h R e P Q hy

end is_dependent_over_set
