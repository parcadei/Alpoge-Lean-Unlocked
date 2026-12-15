import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core
open Hyperbolic_1 (Space_1)

private theorem finite_univariate_zero_set {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : Space_1 1 | MvPolynomial.eval s Δ = 0}.Finite := by
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (s : Space_1 1),
      MvPolynomial.eval s Q = (MvPolynomial.aeval (fun _ => Polynomial.X) Q).eval (s 0) := by
    intro Q s
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Fin.fin_one_eq_zero i]
  set P : Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X) Δ
  have hP : P ≠ 0 := by
    intro h0
    apply hΔ
    apply MvPolynomial.funext
    intro s
    simp [key, P, h0]
  refine ((P.roots.toFinset.finite_toSet).image fun t : ℂ => fun _ : Fin 1 => t).subset ?_
  intro s hs
  refine ⟨s 0, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, ← key]
    exact hs
  · funext i
    rw [Fin.fin_one_eq_zero i]

private theorem is_connected_polynomial_nonzero_locus {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    IsConnected {s : Space_1 1 | MvPolynomial.eval s Δ ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (Space_1 1) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  exact (finite_univariate_zero_set hΔ).countable.isConnected_compl_of_one_lt_rank hrank

private theorem infinite_nonvanishing_locus {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : Space_1 1 | MvPolynomial.eval s Δ ≠ 0}.Infinite := by
  have : Infinite (Space_1 1) :=
    Infinite.of_injective (fun t : ℂ => fun _ : Fin 1 => t) fun a b h => congrFun h 0
  exact (finite_univariate_zero_set hΔ).infinite_compl

private theorem subset_image_of_nonempty {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Ω : Set T}
    {p : T → B} {O : Set B} (hc : IsCoveringMapOn (Ω.domRestrict p) O) (hmaps : ∀ x ∈ Ω, p x ∈ O)
    (hO : IsPreconnected O) (eva_108 : Ω.Nonempty) : O ⊆ p '' Ω := by
  set f := Ω.domRestrict p
  have hrange : range f = p '' Ω := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcover : ∀ x ∈ O, x ∈ interior (range f) ∨ x ∈ interior (range f)ᶜ := by
    intro x hx
    obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hc x hx
    by_cases hx' : x ∈ range f
    · obtain ⟨e₀, he₀⟩ := hx'
      refine Or.inl (mem_interior.2 ⟨W, fun y hy => ?_, hW, hxW⟩)
      refine ⟨(H.symm (⟨y, hy⟩, ⟨e₀, he₀⟩)).1, ?_⟩
      rw [← hH, H.apply_symm_apply]
    · refine Or.inr (mem_interior.2 ⟨W, ?_, hW, hxW⟩)
      rintro y hy ⟨e, rfl⟩
      exact hx' ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
  rw [← hrange]
  by_contra hsub
  obtain ⟨x₁, h_arg_9181, hx₁⟩ := not_subset.1 hsub
  obtain ⟨ω, hω⟩ := eva_108
  have h_loc_10146 : p ω ∈ range f := ⟨⟨ω, hω⟩, rfl⟩
  have hu : (O ∩ interior (range f)).Nonempty := by
    refine ⟨p ω, hmaps ω hω, ?_⟩
    rcases hcover (p ω) (hmaps ω hω) with h | h
    · exact h
    · exact absurd h_loc_10146 (interior_subset h)
  have wed_100 : (O ∩ interior (range f)ᶜ).Nonempty := by
    refine ⟨x₁, h_arg_9181, ?_⟩
    rcases hcover x₁ h_arg_9181 with h | h
    · exact absurd (interior_subset h) hx₁
    · exact h
  obtain ⟨y, -, h_loc_99, hyv⟩ := hO _ _ isOpen_interior isOpen_interior (fun x hx => hcover x hx) hu wed_100
  exact interior_subset hyv (interior_subset h_loc_99)

private theorem connected_regular_locus_lifting (hS : extend_family_off_zero_locus) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : BoundaryClosedFlags T n) (hV : V.radial_contraction_condition) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0}) {s₀ : Space_1 n}
    (hs₀ : MvPolynomial.eval s₀ V.Δ ≠ 0) {z : T} (hz : z ∈ V.Ω) :
    ∃ w ∈ V.exists_nearby_value_with_bounded_finset s₀, connectedComponentIn V.Ω z = connectedComponentIn V.Ω w := by
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ := hS n T V hV
  have hK := hcomp z hz
  obtain ⟨w, hw, hlo_148⟩ :=
    subset_image_of_nonempty hK.1.2.2.1 hK.1.2.1 hO hK.2.nonempty (show s₀ ∈ _ from hs₀)
  exact ⟨w, ⟨connectedComponentIn_subset _ _ hw, hlo_148⟩, connectedComponentIn_eq hw⟩

private theorem fiber_card_eq_cover_degree (hS : extend_family_off_zero_locus) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : BoundaryClosedFlags T n) (hV : V.radial_contraction_condition) {t : Space_1 n} (ht : MvPolynomial.eval t V.Δ ≠ 0) :
    (V.Ω.domRestrict V.p ⁻¹' {t}).encard = V.finrank_adjoin_le_card_of_galois_labels := by
  obtain ⟨-, exists_weighted_homogeneous_monic_relation, -⟩ := hS n T V hV
  have himage : Subtype.val '' (V.Ω.domRestrict V.p ⁻¹' {t}) = V.exists_nearby_value_with_bounded_finset t := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, hpx, rfl⟩
  rw [← Subtype.val_injective.encard_image, himage, ← (hV.2.2.2 t).cast_ncard_eq, exists_weighted_homogeneous_monic_relation t ht]

private theorem zero_locus_card_le_cover_degree (hS : extend_family_off_zero_locus) {T : Type} [TopologicalSpace T] {n : ℕ} (V : BoundaryClosedFlags T n)
    (hV : V.radial_contraction_condition) (ξ : Space_1 n) : (V.exists_nearby_value_with_bounded_finset ξ).ncard ≤ V.finrank_adjoin_le_card_of_galois_labels := by
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · have hempty : V.exists_nearby_value_with_bounded_finset ξ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hV.2.1 x hx.1 ?_
      rw [show V.p x = ξ from hx.2]
      exact hξ
    rw [hempty, ncard_empty]
    exact Nat.zero_le _
  · exact ((hS n T V hV).2.1 ξ hξ).le

private theorem differentiable_germ_restrict {T : Type} [TopologicalSpace T] {n : ℕ} {V : BoundaryClosedFlags T n} {Ω' : Set T}
    (h_loc_12475 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.DifferentiablePointGerm f) : (⟨Ω', V.p, V.Δ⟩ : BoundaryClosedFlags T n).DifferentiablePointGerm f :=
  fun O σ h => hf O σ ⟨h.1, h.2.1, fun ξ hξ => ⟨h_loc_12475 (h.2.2 ξ hξ).1, (h.2.2 ξ hξ).2⟩⟩

private theorem differentiable_on_chart {T : Type} [TopologicalSpace T] {n : ℕ} {V : BoundaryClosedFlags T n} {Ω' : Set T}
    (h_loc_12475 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.is_differentiable_function f) : (⟨Ω', V.p, V.Δ⟩ : BoundaryClosedFlags T n).is_differentiable_function f := by
  obtain ⟨h_loc_23680, a, C, hC⟩ := hf
  exact ⟨differentiable_germ_restrict h_loc_12475 h_loc_23680, a, C, fun x hx => hC x (h_loc_12475 hx)⟩

private theorem fiber_bound_of_zero_locus_bound {Y X L : Type} {n N r : ℕ} (C : BoundaryClosedFlags Y 1) (U : BoundaryClosedFlags X n) (pj : L → X)
    (γ : Y → Space_1 n) (g : Fin r → L → ℂ) (h_loc_21902 : ∀ ξ, (C.exists_nearby_value_with_bounded_finset ξ).Finite) (h_mem_1820 : ∀ ξ, (C.exists_nearby_value_with_bounded_finset ξ).ncard ≤ C.finrank_adjoin_le_card_of_galois_labels)
    (h_mem_1007 : ∀ ξ, ((U.pull pj).exists_nearby_value_with_bounded_finset ξ).Finite)
    (hN : ∀ ξ, {z ∈ (U.pull pj).exists_nearby_value_with_bounded_finset ξ | ∀ i, g i z = 0}.ncard ≤ N)
    (K : BoundaryClosedFlags {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × L // w.1.1.2.1 = pj w.2} 1)
    (h_loc_8746 : ∀ w, K.p w = C.p w.1.1.1.1) (h_subset_14 : ∀ w ∈ K.Ω, w.1.1.1.1 ∈ C.Ω ∧ ∀ i, g i w.1.2 = 0) :
    K.finrank_adjoin_le_card_of_galois_labels ≤ N * C.finrank_adjoin_le_card_of_galois_labels := by
  classical
  show ⨆ ξ, (K.exists_nearby_value_with_bounded_finset ξ).ncard ≤ N * C.finrank_adjoin_le_card_of_galois_labels
  refine ciSup_le' fun ξ => ?_
  have h_finite_104 : ∀ η, {z ∈ (U.pull pj).exists_nearby_value_with_bounded_finset η | ∀ i, g i z = 0}.Finite := fun η =>
    (h_mem_1007 η).subset fun z hz => hz.1
  let S : Finset (Y × L) := (h_loc_21902 ξ).toFinset.biUnion fun y => ({y} : Finset Y) ×ˢ (h_finite_104 (γ y)).toFinset
  have hS : S.card ≤ N * C.finrank_adjoin_le_card_of_galois_labels := by
    calc S.card ≤ ∑ y ∈ (h_loc_21902 ξ).toFinset, (({y} : Finset Y) ×ˢ (h_finite_104 (γ y)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (h_loc_21902 ξ).toFinset, N := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_eq_toFinset_card _ (h_finite_104 (γ y))]
          exact hN (γ y)
      _ = (h_loc_21902 ξ).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * C.finrank_adjoin_le_card_of_galois_labels := by
          rw [mul_comm]
          refine Nat.mul_le_mul_left N ?_
          rw [← Set.ncard_eq_toFinset_card _ (h_loc_21902 ξ)]
          exact h_mem_1820 ξ
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1.1.1, w.1.2)) ?_ ?_ (Finset.finite_toSet S)
  · intro w hw
    obtain ⟨h_arg_12095, hwp⟩ := hw
    obtain ⟨hy, hg⟩ := h_subset_14 w h_arg_12095
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨w.1.1.1.1, (Set.Finite.mem_toFinset _).2 ⟨hy, ?_⟩, ?_⟩
    · show C.p w.1.1.1.1 ∈ ({ξ} : Set (Space_1 1))
      rw [← h_loc_8746]
      exact hwp
    · rw [Finset.mem_product, Finset.mem_singleton, Set.Finite.mem_toFinset]
      refine ⟨rfl, ⟨?_, ?_⟩, hg⟩
      · show pj w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2
      · show U.p (pj w.1.2) ∈ ({γ w.1.1.1.1} : Set (Space_1 n))
        rw [← w.2, Set.mem_singleton_iff]
        exact w.1.1.2.symm
  · rintro ⟨⟨⟨⟨y, x⟩, hx⟩, l⟩, hw⟩ - ⟨⟨⟨⟨y', x'⟩, hx'⟩, l'⟩, hw'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hxx : x = x' := Subtype.ext (hw.trans hw'.symm)
    subst hxx
    rfl

private theorem independence_on_nonvanishing_locus (hS : extend_family_off_zero_locus) {T : Type} [TopologicalSpace T] {n r : ℕ}
    (V : BoundaryClosedFlags T n) (hV : V.radial_contraction_condition) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0})
    (hs : ∃ s₀, MvPolynomial.eval s₀ V.Δ ≠ 0) (G : Fin r → T → ℂ) (hG : ∀ i, V.DifferentiablePointGerm (G i))
    (eva_108 : ∀ w ∈ V.Ω, ∃ i, ∃ x ∈ connectedComponentIn V.Ω w, G i x ≠ 0) :
    volume (V.p '' {x ∈ V.Ω | ∀ i, G i x = 0}) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hs
  choose i y hy h_loc_7876 using eva_108
  have : Countable (V.exists_nearby_value_with_bounded_finset s₀) := (hV.2.2.2 s₀).countable.to_subtype
  have h_loc_13536 : ∀ w : V.exists_nearby_value_with_bounded_finset s₀,
      volume (V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0}) = 0 := by
    rintro ⟨w, hw⟩
    have h_loc_8305 : BoundaryClosedFlags.radial_contraction_and_connected (⟨connectedComponentIn V.Ω w, V.p, V.Δ⟩ : BoundaryClosedFlags T n) :=
      (hS n T V hV).2.2.2.2.2.2.2 w hw.1
    exact ((hS n T _ h_loc_8305.1).2.2.2.2.2.2.1 isPreconnected_connectedComponentIn (G (i w hw.1))
      (differentiable_germ_restrict (connectedComponentIn_subset _ _) (hG _)) ⟨y w hw.1, hy w hw.1, h_loc_7876 w hw.1⟩).2
  have hsub : V.p '' {x ∈ V.Ω | ∀ i, G i x = 0} ⊆
      ⋃ w : V.exists_nearby_value_with_bounded_finset s₀, V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0} := by
    rintro _ ⟨x, ⟨hx, h_ne_zero_1114⟩, rfl⟩
    obtain ⟨w, hw, hxw⟩ := connected_regular_locus_lifting hS V hV hO hs₀ hx
    refine mem_iUnion.2 ⟨⟨w, hw⟩, x, ⟨?_, h_ne_zero_1114 _⟩, rfl⟩
    rw [← hxw]
    exact mem_connectedComponentIn hx
  exact measure_mono_null hsub (measure_iUnion_null h_loc_13536)

theorem continuous_field_reduction : continuous_field_extension_condition_2 := by
  intro hL backward_orbit_weight h_loc_16116 h_arg_14038 h_loc_6384 h_arg_7106 n N X _ A U I hU h_le_7064 finite_point_modification
  obtain ⟨Y, _, C, γ, i₀, h_loc_14091, h_loc_1431, h_le_3720, hγ⟩ := h_arg_14038 n I U.Δ finite_point_modification
  have hC : C.radial_contraction_condition := h_loc_14091.1
  have hbase : IsConnected {s : Space_1 1 | MvPolynomial.eval s C.Δ ≠ 0} := is_connected_polynomial_nonzero_locus hC.1
  obtain ⟨s₀, hs₀⟩ := hbase.nonempty
  have hπ₁ : C.Isc_100 (fiber_product_fst γ (U.Ω.domRestrict U.p)) U.finrank_adjoin_le_card_of_galois_labels :=
    (h_loc_6384 1 U.finrank_adjoin_le_card_of_galois_labels Y U.Ω (Space_1 n) C γ (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} h_loc_1431
      (fun y _ => (hγ y).2.1) hU.2.2.1).2 fun t ht => fiber_card_eq_cover_degree hL.analytic_family_specialization_1 U hU ht
  have h_loc_18011 := hL.cover 1 Y _ C _ _ hC hπ₁
  set C₁ := C.pull (fiber_product_fst γ (U.Ω.domRestrict U.p)) with h_arg_8239
  have hC₁ : C₁.radial_contraction_condition := h_loc_18011.1
  let ι₁ : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} → X := fun z => z.1.2.1
  have hι₁ : Continuous ι₁ := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have h_loc_17536 : ∀ z, U.p (ι₁ z) = γ z.1.1 := fun z => z.2.symm
  have h_loc_4927 : ∀ l, C₁.is_differentiable_function fun z => U.p (ι₁ z) l := fun l => by
    have := h_loc_18011.2.2.2.1 _ (h_le_3720 l)
    convert this using 2 with z
    exact congrFun (h_loc_17536 z) l
  have exi_115 : ∀ᶠ j in atTop, ∀ w₁ ∈ C₁.exists_nearby_value_with_bounded_finset s₀,
      ∀ z ∈ ((C₁.comp w₁).pull (fiber_product_fst ι₁ (A.proj j))).Ω,
        N * C.finrank_adjoin_le_card_of_galois_labels < (((C₁.comp w₁).pull (fiber_product_fst ι₁ (A.proj j))).comp z).finrank_adjoin_le_card_of_galois_labels := by
    refine (Filter.eventually_all_finite (hC₁.2.2.2 s₀)).2 fun w₁ hw₁ => ?_
    have hK : (C₁.comp w₁).radial_contraction_and_connected := (hL.analytic_family_specialization_1 1 _ C₁ hC₁).2.2.2.2.2.2.2 w₁ hw₁.1
    refine h_arg_7106 n (N * C.finrank_adjoin_le_card_of_galois_labels) X _ A U (C₁.comp w₁) ι₁ h_le_7064 hK hι₁ (fun z _ => z.1.2.2)
      (fun l => differentiable_on_chart (connectedComponentIn_subset _ _) (h_loc_4927 l)) ?_
    rintro ⟨ξ, hξ⟩
    have hsurj := subset_image_of_nonempty hK.1.2.2.1 hK.1.2.1 hbase.isPreconnected hK.2.nonempty
    obtain ⟨a, ha, b, hb, hab⟩ := (infinite_nonvanishing_locus hC.1).nontrivial
    obtain ⟨norm_sub_real_le_one_add_im, hza, rfl⟩ := hsurj ha
    obtain ⟨analytic_action_of_algebraic_data, hzb, rfl⟩ := hsurj hb
    apply hab
    funext k
    fin_cases k
    have e₁ := (hγ norm_sub_real_le_one_add_im.1.1).1
    have e₂ := (hγ analytic_action_of_algebraic_data.1.1).1
    rw [← h_loc_17536, hξ norm_sub_real_le_one_add_im hza] at e₁
    rw [← h_loc_17536, hξ analytic_action_of_algebraic_data hzb] at e₂
    exact e₁.symm.trans e₂
  filter_upwards [exi_115] with j hj
  intro r g hg hN
  by_contra hcon
  push Not at hcon
  have h_loc_13400 := (backward_orbit_weight X A j).2.1 n U
  have hπ₂ : C₁.Isc_100 (fiber_product_fst ι₁ (A.proj j)) (A.N j).index :=
    (h_loc_6384 1 _ _ (A.IterateUpperBound j) X C₁ ι₁ (A.proj j) U.Ω hι₁ (fun z _ => z.1.2.2) h_loc_13400.1).2 h_loc_13400.2
  have h_loc_5123 := hL.cover 1 _ _ C₁ _ _ hC₁ hπ₂
  set C₂ := C₁.pull (fiber_product_fst ι₁ (A.proj j)) with h_arg_14468
  have hC₂ : C₂.radial_contraction_condition := h_loc_5123.1
  have h_loc_3583 : (U.pull (A.proj j)).radial_contraction_condition := (hL.cover n X _ U _ _ hU h_loc_13400).1
  let G : Fin r → {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × A.IterateUpperBound j // ι₁ w.1 = A.proj j w.2} → ℂ :=
    fun i w => g i w.1.2
  have h_measurable_43 : ∀ i, C₂.is_differentiable_function (G i) := by
    intro i
    have h_exists_154 := (h_loc_16116 n (A.IterateUpperBound j) (U.pull (A.proj j)) h_loc_3583).2 1 _ C₂ (fun w => w.1.2) hC₂
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun w _ => by
        show A.proj j w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2)
      (fun l => by
        have := h_loc_5123.2.2.2.1 _ (h_loc_4927 l)
        convert this using 2 with w
        show U.p (A.proj j w.1.2) l = U.p (ι₁ w.1.1) l
        rw [w.2])
    exact h_exists_154.2.1 (g i) (hg i)
  by_cases szp_100 : ∃ w ∈ C₂.Ω, ∀ i, ∀ x ∈ connectedComponentIn C₂.Ω w, G i x = 0
  · obtain ⟨w, hw, hw0⟩ := szp_100
    obtain ⟨w₁, hw₁, hcomp⟩ :=
      connected_regular_locus_lifting hL.analytic_family_specialization_1 C₁ hC₁ hbase.isPreconnected hs₀ hw
    have hwK : w ∈ ((C₁.comp w₁).pull (fiber_product_fst ι₁ (A.proj j))).Ω := by
      show fiber_product_fst ι₁ (A.proj j) w ∈ connectedComponentIn C₁.Ω w₁
      rw [← hcomp]
      exact mem_connectedComponentIn hw
    have hlt := hj w₁ hw₁ w hwK
    refine absurd (fiber_bound_of_zero_locus_bound C U (A.proj j) γ g hC.2.2.2 (zero_locus_card_le_cover_degree hL.analytic_family_specialization_1 C hC)
      h_loc_3583.2.2.2 hN _ (fun _ => rfl) fun x hx => ?_) (not_le.2 hlt)
    have hx' : x ∈ connectedComponentIn C₂.Ω w :=
      connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)) hx
    exact ⟨connectedComponentIn_subset C₂.Ω w hx', fun i => hw0 i x hx'⟩
  · push Not at szp_100
    have h_loc_13536 := independence_on_nonvanishing_locus hL.analytic_family_specialization_1 C₂ hC₂ hbase.isPreconnected ⟨s₀, hs₀⟩ G
      (fun i => (h_measurable_43 i).1) szp_100
    have hsub : {s : Space_1 1 | MvPolynomial.eval s C.Δ ≠ 0} ⊆ C₂.p '' {x ∈ C₂.Ω | ∀ i, G i x = 0} := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ :=
        subset_image_of_nonempty hC.2.2.1 hC.2.1 hbase.isPreconnected h_loc_14091.2.nonempty hs
      obtain ⟨z, hz, h_loc_8439⟩ := hcon (γ y) (hγ y).2.1 (hγ y).2.2
      have h_loc_11508 : A.proj j z ∈ U.Ω := hz.1
      have h_lt_49 : γ y = U.Ω.domRestrict U.p ⟨A.proj j z, h_loc_11508⟩ := (hz.2 : U.p (A.proj j z) = γ y).symm
      exact ⟨⟨(⟨(y, ⟨A.proj j z, h_loc_11508⟩), h_lt_49⟩, z), rfl⟩, ⟨hy, h_loc_8439⟩, rfl⟩
    have hpos : 0 < volume {s : Space_1 1 | MvPolynomial.eval s C.Δ ≠ 0} :=
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measure_pos volume hbase.nonempty
    exact absurd (measure_mono_null hsub h_loc_13536) hpos.ne'

end w_arith.PolynomialLinearAlgebra_1.Core
