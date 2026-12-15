import P.AlgebraMapRestrict_M47555
import P.ExistsChartForParameterFiber_M67869
import P.ExistsProjectionOfHomogeneous_M75738

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.SchemeModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {K F : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {ι κ : Type} [Finite ι] [Finite κ]
section

theorem eval_scaled_multihomogeneous {R S J σ : Type} [CommRing R] [CommRing S]
    (e : S →+* R) {π : σ → J}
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

noncomputable def section_eval (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem section_value_eq_pullback (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    sectionValue_1 P V s = section_eval h s := dite_eq_left h

theorem section_value_app_le_1 (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U)
    (s : Γ(Y, U)) :
    sectionValue_1 P V (f.appLE U V k s) = sectionValue_1 (P ≫ f) U s := by
  rw [sectionValue_1, sectionValue_1, dite_eq_left h,
    dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx =>
    k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem section_value_spec_map {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    sectionValue_1 (spec_map_2 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [sectionValue_1, dite_eq_left (show ⊤ ≤ spec_map_2 e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem le_preimage_basic_open_iff {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T}
    (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ sectionValue_1 P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', sectionValue_1, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem exists_section_of_polynomial_1 {L : Type} [Field L] {X : Over (Spec (.of L))}
    (c : AffineCoordinateCover X ι)
    (t : T ⟶ Spec (.of rational_alg_closure)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) rational_alg_closure) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : rational_alg_closure →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = spec_map_2 e → ⊤ ≤ P ⁻¹ᵁ V → sectionValue_1 P V s =
        eval₂ e (fun s => sectionValue_1 (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : rational_alg_closure →+* Γ(T, V) :=
    ((Scheme.ΓSpecIso (.of rational_alg_closure)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [section_value_eq_pullback h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a =>
      (section_value_eq_pullback h _).symm.trans
        ((section_value_app_le_1 h t le_top _).trans ?_)
    rw [hP]
    exact section_value_spec_map e a
  · exact funext fun s =>
      (section_value_eq_pullback h _).symm.trans (section_value_app_le_1 h _ _ _)

theorem rational_points_of_finite_type (t : T ⟶ Spec (.of rational_alg_closure)) [LocallyOfFiniteType t] :
    point_family_condition {P : Spec (.of rational_alg_closure) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ :=
    finite_type_point_range (RingHom.id rational_alg_closure) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (spec_map_id_2 rational_alg_closure), k⟩

theorem section_eq_zero_of_pointwise_zero (t : T ⟶ Spec (.of rational_alg_closure)) [LocallyOfFiniteType t]
    [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of rational_alg_closure) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → sectionValue_1 P V s = 0) :
      s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ :=
    rational_points_of_finite_type t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (le_preimage_basic_open_iff k' s).1 k (h P h1 k')

end

open scoped CategoryTheory.MonObj in
theorem weighted_homogeneous_chart_relation {I : Type} [Finite I] (c : AffineCoordinateCover A.X I)
    {x : weierstrass_representation_space A → I → rational_alg_closure} (hx : ∀ P, c.has_point_coordinates P.point_morphism (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) rational_alg_closure} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : rational_alg_closure →+* R) (P Q : variety_base_change A (e.comp (algebraMap K rational_alg_closure))) {y : Fin 3 → I →
      R}
    (hy : ∀ j, c.has_point_coordinates (![P, Q, P + Q] j).point_morphism (y j)) :
      eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : underlying_scheme A ⟶ Spec (.of rational_alg_closure) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of rational_alg_closure) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (underlying_scheme A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : rational_alg_closure →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K rational_alg_closure) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = spec_map_2 e) {P Q : variety_base_change A i},
        spec_base_change_map t ha s hs ≫ a = P.point_morphism_1 →
      spec_base_change_map t ha s hs ≫ b = Q.point_morphism_1 → ∀ j, s ≫ f j = (![P, Q, P + Q] j).point_morphism := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (spec_base_change_map t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j derivation_coordinate_eq_sum deriv_eq_sub_base_value tensor_valuation_bound using hy
  obtain ⟨z, hz⟩ :=
    exists_section_of_polynomial_1 (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := section_eq_zero_of_pointwise_zero t fun s hs hV => by
    have hs' : s ≫ t = spec_map_2 (RingHom.id rational_alg_closure) :=
      hs.trans (spec_map_id_2 rational_alg_closure).symm
    have k := hf (algebra_map_restrict K) s hs' (P := base_change_point _)
      (Q := base_change_point _) rfl rfl
    generalize base_change_point (spec_base_change_map t (algebra_map_restrict K) s hs' ≫ a) = P' at k
    generalize base_change_point (spec_base_change_map t (algebra_map_restrict K) s hs' ≫ b) = Q' at k
    have m := fun i => AffineCoordinateCover.has_point_coordinates.exists_chart_for_parameter_fiber c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := eval_scaled_multihomogeneous (RingHom.id rational_alg_closure) hp (fun i =>
      x (![P', Q', P' + Q'] i) (j i))
      fun s' => sectionValue_1 (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (lift_of_relations e rfl P) (lift_of_relations e rfl Q)
    ((lift_of_relations_snd _ _ _).trans (lift_of_relations_snd _ _ _).symm)
  have hs : s ≫ t = spec_map_2 e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_of_relations_snd _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (lift_of_relations_fst _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (lift_of_relations_fst _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ derivation_coordinate_eq_sum i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, section_value_eq_pullback hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => tensor_valuation_bound s.1 s.2,
    eval_scaled_multihomogeneous e hp fun i => y i (j i), ← v, mul_zero]

theorem addition_graph_coordinate_relation (c : AffineCoordinateCover A.X ι) {x : weierstrass_representation_space A → ι →
    rational_alg_closure} (hx : ∀ P, c.has_point_coordinates P.point_morphism (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) rational_alg_closure} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : rational_alg_closure →+* R) (P Q : variety_base_change A (e.comp (algebraMap K rational_alg_closure))) {y : Fin 3 → ι →
      R}
    (hy : ∀ j, c.has_point_coordinates (![P, Q, P + Q] j).point_morphism (y j)) :
      eval₂ e (fun s => y s.1 s.2) p = 0 :=
  weighted_homogeneous_chart_relation c hx hp h R e P Q hy

end ExplicitBounds_1.SchemeModel

end

section

open ExplicitBounds_1.sequence_relation_property
namespace ExplicitBounds_1.SchemeModel

open MvPolynomial Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {g : E → ι → ℂ}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem is_closed_complex_vector_image_1 {K : Set E} (hK : IsCompact K) (matrix_reduction_of_auxiliary_bounds : ContinuousOn g K)
    (ne : ∀ k ∈ K, g k ≠ 0) :
    IsClosed (complex_vector_image K g) := by
  obtain ⟨m, m0, hm⟩ := hK.exists_forall_le' matrix_reduction_of_auxiliary_bounds.norm (a := 0) fun k hk => norm_pos_iff.2 (ne k hk)
  refine isClosed_of_closure_subset fun v wed_100 => ?_
  have cp : IsCompact ((fun w : ℂ × E => w.1 • g w.2) ''
      Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
      (continuousOn_fst.smul (matrix_reduction_of_auxiliary_bounds.comp continuousOn_snd fun _ hw => hw.2))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (t := (fun w : ℂ × E => w.1 • g w.2) ''
    Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) (by
      rintro _ ⟨hz, k, hk, c, rfl⟩
      refine ⟨(c, k), ⟨?_, hk⟩, rfl⟩
      have := (norm_lt_of_mem_ball hz).le
      rw [norm_smul] at this
      rw [mem_closedBall_zero_iff, le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left (hm k hk) (norm_nonneg _)).trans this) cp.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, wed_100⟩)
  exact ⟨w.2, hw.2, w.1, rfl⟩

omit [FiniteDimensional ℂ E] in
theorem eventually_exists_local_smul (h : NonvanishingAnalyticMap U g)
    (h₁ : section_family_condition U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {N : Set (ℂ × E)} (hN : N ∈ 𝓝 (1, u₀)) :
    ∀ᶠ z in 𝓝 (g u₀), z ∈ complex_vector_image U g → ∃ w ∈ N, w.1 • g w.2 = z := by
  obtain ⟨K, hK, KU, hc⟩ := h.exists_finite_valuation_cover_2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne u₀ hu)
  have c1 : ContinuousAt (fun p : (ι → ℂ) × E => g p.2 i) (g u₀, u₀) :=
    (continuous_apply i).continuousAt.comp ((h.ana_103 u₀ hu).continuousAt.comp_of_eq continuousAt_snd
      rfl)
  have c2 : ContinuousAt (fun p : (ι → ℂ) × E => (p.1 i / g p.2 i, p.2)) (g u₀, u₀) :=
    (((continuous_apply i).comp continuous_fst).continuousAt.div c1 hi).prodMk continuousAt_snd
  have e := (c1.eventually_ne hi).and (c2.eventually_mem (by rwa [div_self hi]))
  rw [nhds_prod_eq, eventually_prod_iff] at e
  obtain ⟨pa, a, pb, b, e⟩ := e
  let B := {k ∈ K | ¬ ∃ w, pb w ∧ ∃ c : ℂ, g k = c • g w}
  have parameter_matrix_3 : closure B ⊆ K := closure_minimal (fun _ h => h.1) hK.isClosed
  have cl := is_closed_complex_vector_image_1 (hK.of_isClosed_subset isClosed_closure parameter_matrix_3)
    (h.ana_103.continuousOn.mono (parameter_matrix_3.trans KU)) fun k hk => h.ne k (KU (parameter_matrix_3 hk))
  have n : g u₀ ∉ complex_vector_image (closure B) g := by
    rintro ⟨k, hk, c, e⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      exact h.ne u₀ hu (e.trans (zero_smul _ _))
    obtain ⟨w, tez_100, w', twm_100, analytic_tensor_entry⟩ := ((mem_closure_iff_frequently.1 hk).and_eventually
      (h₁ u₀ hu k (KU (parameter_matrix_3 hk)) (fun _ => ⟨c⁻¹, (eq_inv_smul_iff₀ c0).2 e.symm⟩) _ b)).exists
    exact tez_100.2 ⟨w', twm_100, analytic_tensor_entry ()⟩
  filter_upwards [a, cl.isOpen_compl.mem_nhds n] with z map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  rintro ⟨u, hu, c, rfl⟩
  obtain ⟨k, hk, c', e₁⟩ := hc u hu
  rw [e₁, smul_smul] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype ⊢
  obtain ⟨w, tez_100, c'', e₂⟩ := not_not.1 fun d => determinant_product_equations_of_fintype ⟨k, subset_closure ⟨hk, d⟩, _, rfl⟩
  rw [e₂, smul_smul] at map_zeta_ratio_inv_action ⊢
  obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff⟩ := e map_zeta_ratio_inv_action tez_100
  exact ⟨_, finite_prime_condition_of_max_valuation_diff, by simp [mul_div_cancel_right₀ _ (show g w i ≠ 0 from spe_100)]⟩

theorem polynomial_limit_of_frequently {κ : Type} [Fintype κ]
    {Q : Polynomial (MvPolynomial κ ℂ)} (hQ : Q.Monic)
    {α : Type} {l : Filter α} {η : α → κ → ℂ} {t : α → ℂ} {p : (κ → ℂ) × ℂ}
    (h : Tendsto (fun a => (η a, t a)) l (𝓝 p)) {δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∃ᶠ a in l, (Q.map (eval (η a))).Separable ∧ Q.eval₂ (eval (η a)) (t a) = 0 ∧
      ∀ r ≠ t a, Q.eval₂ (eval (η a)) r = 0 → δ ≤ ‖t a - r‖) :
    Q.derivative.eval₂ (eval p.1) p.2 ≠ 0 := by
  classical
  intro c
  have h2 := (((analytic_at_iterated_polynomial_eval Q.derivative p).continuousAt.tendsto.comp
    h).norm).eventually_lt_const
    (u := δ ^ (Q.natDegree - 1)) (by rw [c, norm_zero]; positivity)
  obtain ⟨a, ⟨a1, a2, a3⟩, le_one_sub_inv_mul⟩ := (h₁.and_eventually h2).exists
  have m := hQ.map (eval (η a))
  have sp := IsAlgClosed.splits (Q.map (eval (η a)))
  have r : t a ∈ (Q.map (eval (η a))).roots :=
    (Polynomial.mem_roots m.ne_zero).2 ((Polynomial.eval_map _ _).trans a2)
  rw [Function.comp_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map,
    sp.eval_root_derivative m r, ← hQ.natDegree_map (eval (η a)), sp.natDegree_eq_card_roots,
    ← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem r] at le_one_sub_inv_mul
  refine absurd le_one_sub_inv_mul (not_lt.2 ?_)
  rw [← normHom_apply, map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate,
    ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hδ.le) fun x hx => ?_
  have := (Polynomial.nodup_roots a1).mem_erase_iff.1 hx
  exact a3 x this.1 ((Polynomial.eval_map _ _).symm.trans
    ((Polynomial.mem_roots m.ne_zero).1 this.2))

theorem local_cone_inverse_of_strict_deriv (h : NonvanishingAnalyticMap U g)
    (h₁ : section_family_condition U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) {κ : Type}
    [Fintype κ] (L : (ι → ℂ) →L[ℂ] κ → ℂ) {Γ : (ℂ × E) ≃L[ℂ] κ → ℂ}
    (h_loc_15551 : HasStrictFDerivAt (fun w : ℂ × E => L (w.1 • g w.2)) (Γ : ℂ × E →L[ℂ] _) (1, u₀))
    (k : MvPolynomial ι ℂ) {Q : ι → Polynomial (MvPolynomial κ ℂ)} (has_maximal_galois_displacement : ∀ i, (Q i).Monic)
    (definable_coordinate_bounds : ∀ i, ∀ z ∈ complex_vector_image U g, (Q i).eval₂ (eval (L z)) (z i) = 0)
    (t2 : ∀ z ∈ complex_vector_image U g, L z = L (g u₀) → z ≠ g u₀ → eval z k ≠ eval (g u₀) k) :
    ∃ δ > 0, ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), ∀ z ∈ complex_vector_image U g, L z = L (w.1 • g w.2) →
      eval z k ≠ eval (w.1 • g w.2) k → δ ≤ ‖eval (w.1 • g w.2) k - eval z k‖ := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨W, singleton_height_bound_iff, polynomial_differentiation_condition_1, is_adjoint_weight_basis⟩ :=
    eventually_nhds_iff.1 (eventually_exists_local_smul h h₁ hu
    h_loc_15551.eventually_left_inverse)
  have extension_set_of_finset := L.continuous
  have cp : IsCompact ((complex_vector_image U g ∩ L ⁻¹' Metric.closedBall (L (g u₀)) 1) \ W) := by
    choose C hC using fun i => exists_uniform_root_bound_on_ball (has_maximal_galois_displacement i) (L (g u₀))
    exact ((isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((is_closed_complex_vector_image h).inter (Metric.isClosed_closedBall.preimage extension_set_of_finset)) fun z hz i _ =>
        mem_closedBall_zero_iff.2 (hC i _ hz.2 _ (definable_coordinate_bounds i z hz.1))).diff polynomial_differentiation_condition_1
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1
    (cp.image (extension_set_of_finset.prodMk (MvPolynomial.continuous_eval k))).isClosed.isOpen_compl
    (L (g u₀), eval (g u₀) k) (by
      rintro ⟨z, hz, e⟩
      exact t2 z hz.1.1 (congrArg Prod.fst e) (fun c => hz.2 (c ▸ is_adjoint_weight_basis)) (congrArg Prod.snd e))
  have transform_complex_function : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using (analytic_at_scalar_action h (w := (1, u₀)) hu).continuousAt.tendsto
  refine ⟨_, half_pos ε0, ?_⟩
  filter_upwards [h_loc_15551.eventually_left_inverse, ((extension_set_of_finset.tendsto _).comp transform_complex_function).eventually
    (Metric.ball_mem_nhds _ (lt_min ε0 one_pos)),
    (((MvPolynomial.continuous_eval k).tendsto _).comp transform_complex_function).eventually
      (Metric.ball_mem_nhds _ (half_pos ε0))] with w analytic_tensor_entry invariant_period_coefficient h_le_6298 z map_zeta_ratio_inv_action determinant_product_equations_of_fintype hr
  have four_tuple_coordinates : z ∉ W := fun c => by
    obtain ⟨w', a1, a2⟩ := singleton_height_bound_iff z c map_zeta_ratio_inv_action
    have a3 : h_loc_15551.localInverse _ _ _ (L (w'.1 • g w'.2)) = w' := a1
    rw [a2, determinant_product_equations_of_fintype, analytic_tensor_entry] at a3
    exact hr (by rw [← a2, a3])
  by_contra c
  replace invariant_period_coefficient : dist (L (w.1 • g w.2)) (L (g u₀)) < min ε 1 := invariant_period_coefficient
  rw [lt_min_iff, ← determinant_product_equations_of_fintype] at invariant_period_coefficient
  refine hε (a := (L z, eval z k)) ?_ ⟨z, ⟨⟨map_zeta_ratio_inv_action, invariant_period_coefficient.2.le⟩, four_tuple_coordinates⟩, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨invariant_period_coefficient.1, (dist_triangle_left _ _ (eval (w.1 • g w.2) k)).trans_lt ?_⟩
  rw [← add_halves ε]
  exact add_lt_add ((dist_eq_norm _ _).trans_lt (not_le.1 c)) h_le_6298

set_option maxHeartbeats 600000 in
theorem analytic_cone_polynomial_relation (h : NonvanishingAnalyticMap U g)
    (h₁ : section_family_condition U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ (L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ) (k : MvPolynomial ι ℂ)
      (j : MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ →ₐ[ℂ] MvPolynomial ι ℂ)
      (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)),
      (∀ η, ∃ (t : E) (c : ℂ), L.mulVec (fderiv ℂ g u₀ t + c • g u₀) = η) ∧
      (∀ i, j (X i) = ∑ l, C (L i l) * X l) ∧
      (∀ z ∈ complex_vector_image U g, eval z (P.eval₂ j.toRingHom k) = 0) ∧
      eval (g u₀) (P.derivative.eval₂ j.toRingHom k) ≠ 0 ∧
      ∀ (a b : MvPolynomial ι ℂ) (Q : Polynomial (MvPolynomial ι ℂ)),
        (∃ z ∈ complex_vector_image U g, eval z b ≠ 0) → Q.Monic →
        (∀ z ∈ complex_vector_image U g, eval z ((Q.scaleRoots b).eval a) = 0) →
        ∃ G : Polynomial _, ∀ z ∈ complex_vector_image U g,
          eval z (a * P.derivative.eval₂ j.toRingHom k - G.eval₂ j.toRingHom k * b) = 0 := by
  classical
  have := FiniteDimensional.complete ℂ E
  obtain ⟨L, L1, L2⟩ := exists_cone_projection h hu
  choose Q has_maximal_galois_displacement weighted_value_condition using L2
  let y : Fin (Module.finrank ℂ E + 1) → MvPolynomial ι ℂ := fun i => ∑ l, C (L i l) * X l
  have specialize_coefficients : ∀ z P, eval z (aeval y P) = eval (L.mulVec z) P := fun z P => by
    rw [eval_aeval_eq_eval_eval]
    simp [y]
    rfl
  have ey' : ∀ z (P : Polynomial _) k, eval z (P.eval₂ (aeval y).toRingHom k) =
      P.eval₂ (eval (L.mulVec z)) (eval z k) := fun z P k => by
    rw [Polynomial.hom_eval₂]
    exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext (specialize_coefficients z))
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ complex_vector_image U g, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ complex_vector_image U g, eval z P = 0 := fun _ => Iff.rfl
  have x0 : g u₀ ∈ complex_vector_image U g := ⟨u₀, hu, 1, (one_smul _ _).symm⟩
  have : I.IsPrime :=
    ⟨(Ideal.ne_top_iff_one _).2 fun c => by
      simpa using c _ x0, vanishing_on_image_of_mul_vanishes h⟩
  clear_value I

  let CompatibleTorsionAction := LinearMap.toContinuousLinearMap L.mulVecLin
  have estimate_of_bounded_index := analytic_at_scalar_action h (w := (1, u₀)) hu
  have pri_104 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := ((1 : ℂ), u₀))).smul
    ((h.ana_103 u₀ hu).differentiableAt.hasFDerivAt.comp ((1 : ℂ), u₀) hasFDerivAt_snd)).fderiv
  have h_loc_15551 := CompatibleTorsionAction.hasStrictFDerivAt.comp ((1 : ℂ), u₀) estimate_of_bounded_index.hasStrictFDerivAt
  have ap : ∀ w : ℂ × E, CompatibleTorsionAction.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) w =
      L.mulVec (fderiv ℂ g u₀ w.2 + w.1 • g u₀) := fun w => by
    erw [pri_104]
    simp [CompatibleTorsionAction, Matrix.mulVec_add, Matrix.mulVec_smul]
  generalize CompatibleTorsionAction.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) = Γ at h_loc_15551 ap
  have inj : Function.Injective Γ.toLinearMap := (injective_iff_map_eq_zero _).2 fun w e =>
    Prod.ext (L1 _ _ ((ap w).symm.trans e)).2 (L1 _ _ ((ap w).symm.trans e)).1
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [add_comm])).1 inj
  let Γ' := (LinearEquiv.ofBijective _ ⟨inj, sj⟩).toContinuousLinearEquiv
  replace h_loc_15551 : HasStrictFDerivAt (fun w : ℂ × E => L.mulVec (w.1 • g w.2))
    (Γ' : ℂ × E →L[ℂ] _) (1, u₀) := h_loc_15551
  have number_field_pair_height : ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  have fr : ∀ D : MvPolynomial _ ℂ, D ≠ 0 →
      ∃ᶠ w : ℂ × E in 𝓝 (1, u₀), eval (L.mulVec (w.1 • g w.2)) D ≠ 0 := fun D hD => by
    have := frequently_eval_ne_zero_1 hD (L.mulVec ((1 : ℂ) • g u₀))
    rwa [← h_loc_15551.map_nhds_eq_of_equiv, frequently_map] at this

  obtain ⟨R, _, _, _, π, hπ, z0⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
      (π : MvPolynomial ι ℂ →ₐ[ℂ] R), Function.Surjective π ∧ ∀ P, π P = 0 ↔ P ∈ I :=
    ⟨_, _, inferInstance, _, Ideal.Quotient.mkₐ ℂ I, Ideal.Quotient.mkₐ_surjective ℂ I,
      fun P => Ideal.Quotient.eq_zero_iff_mem⟩
  let _ := (π.comp (aeval y)).toRingHom.toAlgebra
  have am : ∀ P : MvPolynomial _ ℂ, algebraMap _ R P = π (aeval y P) := fun _ => rfl
  have valuation_bound_polynomial_eval : ∀ (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)) k,
      π (P.eval₂ (aeval y).toRingHom k) = Polynomial.aeval (π k) P := fun P k =>
    Polynomial.hom_eval₂ P _ π.toRingHom k
  have : FaithfulSMul (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun P hP => by
      by_contra c
      obtain ⟨w, tez_100, twm_100⟩ := ((fr P c).and_eventually number_field_pair_height).exists
      exact tez_100 (specialize_coefficients _ P ▸ (hI _).1 ((z0 _).1 hP) _ ⟨_, twm_100, _, rfl⟩))
  have : IsScalarTower ℂ (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    .of_algHom (π.comp (aeval y))
  have : Algebra.IsIntegral (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
      R := ⟨fun x => by
    obtain ⟨x, rfl⟩ := hπ x
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ
        (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)]
      exact isIntegral_algebraMap
    | add p q hp hq => exact map_add π p q ▸ hp.add hq
    | mul_X p i hp =>
      refine map_mul π p _ ▸ hp.mul ⟨Q i, has_maximal_galois_displacement i, (valuation_bound_polynomial_eval _ _).symm.trans ((z0 _).2 ((hI _).2 ?_))⟩
      rintro _ ⟨u, hu, c, rfl⟩
      rw [ey', eval_X]
      exact weighted_value_condition i u hu c⟩
  have := Algebra.FiniteType.of_surjective π hπ
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ
    (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R
  have : Module.Finite (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    Algebra.IsIntegral.finite

  have definable_coordinate_bounds : ∀ i, ∀ z ∈ complex_vector_image U g, (Q i).eval₂ (eval (L.mulVec z)) (z i) = 0 := by
    rintro i _ ⟨u, hu, c, rfl⟩
    exact weighted_value_condition i u hu c
  have fin : {z ∈ complex_vector_image U g | L.mulVec z = L.mulVec (g u₀) ∧ z ≠ g u₀}.Finite :=
    (Set.Finite.pi' fun i =>
      (((Q i).map (eval (L.mulVec (g u₀)))).roots.toFinset).finite_toSet).subset
      fun z hz i => Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((has_maximal_galois_displacement _).map _).ne_zero).2
        ((Polynomial.eval_map _ _).trans (hz.2.1 ▸ definable_coordinate_bounds i z hz.1)))
  choose i hi using fun z : fin.toFinset => Function.ne_iff.1 (fin.mem_toFinset.1 z.2).2.2.symm
  obtain ⟨s, s1, s2⟩ : ∃ s : MvPolynomial ι ℂ, eval (g u₀) s ≠ 0 ∧ ∀ z : fin.toFinset,
    eval z s = 0 :=
    ⟨∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))), by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun z _ => by simpa [sub_eq_zero] using hi z,
      fun z => by rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ z) (by simp)]⟩
  obtain ⟨p, hp⟩ :=
    exists_polynomial_mul_minpoly_deriv (A := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
    (π s)
  obtain ⟨p, rfl⟩ := hπ p
  obtain ⟨t, ht⟩ := (hp.union (Set.finite_iUnion (ι := fin.toFinset)
    (f := fun z => {t : ℕ | eval z.1 (s + t * p) = eval (g u₀) (s + t * p)}) fun z =>
      Set.Subsingleton.finite fun a ha b hb => by
        simp only [Set.mem_ofPred_eq, map_add, map_mul, map_natCast, s2] at ha hb
        refine Nat.cast_injective (R := ℂ) (mul_left_cancel₀ s1 ?_)
        linear_combination (b : ℂ) * ha - (a : ℂ) * hb)).exists_notMem
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, ← map_natCast π, ← map_mul, ← map_add,
    Set.mem_iUnion, not_exists] at ht
  obtain ⟨t1, t2⟩ := ht
  replace t2 : ∀ z : fin.toFinset, eval z.1 (s + t * p) ≠ eval (g u₀) (s + t * p) := t2
  generalize s + t * p = k at t1 t2
  have int := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
    (π k)
  have P0 : ∀ z ∈ complex_vector_image U g, eval z ((minpoly
      (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) (π k)).eval₂ (aeval y).toRingHom k) = 0 :=
    (hI _).1 ((z0 _).1 ((valuation_bound_polynomial_eval _ _).trans (minpoly.aeval _ _)))
  refine ⟨L, k, aeval y, minpoly _ (π k), fun η => ?_, aeval_X y, P0, ?_, fun a b Q' hb hQ' e => ?_⟩
  · obtain ⟨w, hw⟩ := sj η
    exact ⟨w.2, w.1, (ap w).symm.trans hw⟩
  swap
  · obtain ⟨G, hG⟩ := t1 (π a) (π b) (Q'.map π.toRingHom)
      (fun c => hb.elim fun z hz => hz.2 ((hI _).1 ((z0 _).1 c) z hz.1)) (hQ'.map _) (by
        have := Polynomial.map_scaleRoots Q' b π.toRingHom (by simp [hQ'.leadingCoeff])
        refine (congrArg _ this.symm).trans ((Polynomial.eval_map_apply _ a).trans ?_)
        exact (z0 _).2 ((hI _).2 e))
    refine ⟨G, (hI _).1 ((z0 _).1 ?_)⟩
    rw [map_sub, map_mul, map_mul, valuation_bound_polynomial_eval, valuation_bound_polynomial_eval, ← hG, mul_comm, sub_self]
  obtain ⟨D, padic_field_derivation, sp⟩ :=
    exists_separable_specialization_open (minpoly.monic int) (minpoly.irreducible int)
  obtain ⟨δ, δ0, hδ⟩ :=
    local_cone_inverse_of_strict_deriv h h₁ hu CompatibleTorsionAction h_loc_15551 k has_maximal_galois_displacement definable_coordinate_bounds fun z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le =>
    t2 ⟨z, fin.mem_toFinset.2 ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩⟩
  have transform_complex_function : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using estimate_of_bounded_index.continuousAt.tendsto
  rw [ey']
  refine polynomial_limit_of_frequently (η := fun w : ℂ × E =>
    L.mulVec (w.1 • g w.2))
    (t := fun w => eval (w.1 • g w.2) k) (p := (L.mulVec (g u₀), eval (g u₀) k)) (minpoly.monic int)
    (((CompatibleTorsionAction.continuous.tendsto _).comp transform_complex_function).prodMk_nhds
      (((MvPolynomial.continuous_eval k).tendsto _).comp transform_complex_function)) δ0
    (((fr D padic_field_derivation).and_eventually (number_field_pair_height.and hδ)).mono ?_)
  rintro w ⟨tez_100, twm_100, analytic_tensor_entry⟩
  refine ⟨sp _ tez_100, (ey' _ _ _).symm.trans (P0 _ ⟨_, twm_100, _, rfl⟩), fun r hr e => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := exists_hom_of_minpoly_root _ _ e
  have e' : ∀ P, eval (fun i => ψ (π (X i))) P = ψ (π P) := fun P => DFunLike.congr_fun
    (ringHom_ext (f := eval fun i => ψ (π (X i))) (g := ψ.comp π.toRingHom) (fun c => by
      have := h1 (C c)
      rw [am, aeval_C, eval_C] at this
      exact (eval_C c).trans this.symm) fun i => by simp) P
  generalize (fun i => ψ (π (X i))) = z at e'
  have map_zeta_ratio_inv_action : z ∈ complex_vector_image U g := by
    by_cases c : z = 0
    · exact ⟨u₀, hu, 0, c.trans (zero_smul _ _).symm⟩
    · exact h.exists_scalar_multiple_of_vanishing c fun P hP => (e' P).trans (by
        rw [(z0 P).2 ((hI P).2 (by rintro _ ⟨u, hu, c, rfl⟩; exact hP u hu c)), map_zero])
  have determinant_product_equations_of_fintype : L.mulVec z = L.mulVec (w.1 • g w.2) := _root_.funext fun i => by
    have := (specialize_coefficients z (X i)).symm.trans ((e' _).trans (h1 (X i)))
    rwa [eval_X, eval_X] at this
  obtain rfl : eval z k = r := (e' k).trans h2
  exact analytic_tensor_entry z map_zeta_ratio_inv_action determinant_product_equations_of_fintype hr

theorem monic_relation_on_cone (h : NonvanishingAnalyticMap U g)
    (h₁ : section_family_condition U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {a b : MvPolynomial ι ℂ} (hb : ∃ u ∈ U, ∃ c : ℂ, eval (c • g u) b ≠ 0)
    {Q : Polynomial (MvPolynomial ι ℂ)} (hQ : Q.Monic)
    (h₂ : ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) b ≠ 0 →
      Q.eval₂ (eval (c • g u)) (eval (c • g u) a / eval (c • g u) b) = 0) :
    ∃ a' b' : MvPolynomial ι ℂ, eval (g u₀) b' ≠ 0 ∧
      ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) (a * b' - a' * b) = 0 := by
  obtain ⟨L, k, j, P, -, -, -, h3, h4⟩ := analytic_cone_polynomial_relation h h₁ hu
  obtain ⟨u, hu', c, hc⟩ := hb
  obtain ⟨G, hG⟩ :=
    h4 a b Q ⟨_, ⟨u, hu', c, rfl⟩, hc⟩ hQ ((vanishing_on_image_of_mul_vanishes h (P := b) (by
    rintro _ ⟨u, hu, c, rfl⟩
    rw [map_mul]
    by_cases d : eval (c • g u) b = 0
    · rw [d, zero_mul]
    · have := Polynomial.scaleRoots_eval₂_mul (p := Q) (eval (c • g u))
        (eval (c • g u) a / eval (c • g u) b) b
      rw [mul_div_cancel₀ _ d, Polynomial.eval₂_at_apply, h₂ u hu c d, mul_zero] at this
      rw [this, mul_zero])).resolve_left fun d => hc (d _ ⟨u, hu', c, rfl⟩))
  exact ⟨_, _, h3, fun u hu c => hG _ ⟨u, hu, c, rfl⟩⟩

end ExplicitBounds_1.SchemeModel

end
